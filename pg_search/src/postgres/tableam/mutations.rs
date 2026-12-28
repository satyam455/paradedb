// Copyright (c) 2023-2026 ParadeDB, Inc.
//
// This file is part of ParadeDB - Postgres for Search and Analytics
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU Affero General Public License for more details.
//
// You should have received a copy of the GNU Affero General Public License
// along with this program. If not, see <http://www.gnu.org/licenses/>.

use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(any(test, feature = "pg_test"))]
use super::tests::DISCOVERIES;
use super::{HOOKS, VisibilityHooks, heap};
use crate::postgres::catalog::OidExt;
use crate::postgres::heap::HeapBufferPin;
use crate::postgres::rel::PgSearchRelation;
use crate::postgres::storage::buffer::BorrowedBuffer;
use pgrx::cmacros::c::Pointer;
use pgrx::itemptr::item_pointer_get_both;
use pgrx::pg_sys::submodules::{ffi::pg_guard_ffi_boundary, panic::pgrx_extern_c_guard};
use pgrx::pg_sys::{
    self, BufferAccessStrategy, CommandId, Datum, HeapTupleHeader, ItemPointer, ItemPointerData,
    LockTupleMode, OffsetNumber, Oid, Page, Relation, Snapshot, TM_FailureData, TM_Result,
    TableAmRoutine, TupleTableSlot, VacuumParams,
};
use pgrx::{PgList, check_for_interrupts, error, pg_guard};

#[cfg(feature = "pg19")]
type VacuumOptions = *const VacuumParams;
#[cfg(not(feature = "pg19"))]
type VacuumOptions = *mut VacuumParams;
#[cfg(feature = "pg15")]
type UpdateIndexes = bool;
#[cfg(feature = "pg15")]
const UPDATE_ALL: UpdateIndexes = true;
#[cfg(not(feature = "pg15"))]
use pg_sys::TU_UpdateIndexes::{TU_All as UPDATE_ALL, Type as UpdateIndexes};

static RELCACHE_EPOCH: AtomicU64 = AtomicU64::new(0);

// Changing indisready can invalidate just the index, leaving the table's cache intact.
pub(super) unsafe extern "C-unwind" fn invalidate(_arg: Datum, _relid: Oid) {
    RELCACHE_EPOCH.fetch_add(1, Ordering::Relaxed);
}

#[derive(Clone, Copy)]
struct Cache {
    epoch: u64,
    index: Oid,
}

#[pg_guard]
#[unsafe(no_mangle)]
unsafe extern "C-unwind" fn paradedb_dispatch(rel: Relation) -> *const TableAmRoutine {
    static TRACKED: OnceLock<TableAmRoutine> = OnceLock::new();
    let class = (*rel).rd_rel;
    let cached = (*rel).rd_amcache.cast::<Cache>();
    if (*class).relhasindex
        && (*class).relpersistence as u8 == pg_sys::RELPERSISTENCE_PERMANENT
        && (cached.is_null()
            || (*cached).index != pg_sys::InvalidOid
            || (*cached).epoch != RELCACHE_EPOCH.load(Ordering::Relaxed))
    {
        TRACKED.get_or_init(|| TableAmRoutine {
            tuple_delete: Some(tuple_delete),
            tuple_update: Some(tuple_update),
            relation_vacuum: Some(relation_vacuum),
            ..*heap()
        })
    } else {
        heap()
    }
}

struct Participants {
    hooks: &'static VisibilityHooks,
    indexes: Vec<PgSearchRelation>,
}

impl Participants {
    unsafe fn open(rel: Relation) -> Option<Self> {
        let hooks = HOOKS?;
        loop {
            let epoch = RELCACHE_EPOCH.load(Ordering::Relaxed);
            let cache = (*rel).rd_amcache.cast::<Cache>();
            if !cache.is_null() && (*cache).epoch == epoch {
                let oid = (*cache).index;
                if oid == pg_sys::InvalidOid {
                    return None;
                }
                if let Some(index) = PgSearchRelation::try_open(oid, pg_sys::RowExclusiveLock as _)
                    && epoch == RELCACHE_EPOCH.load(Ordering::Relaxed)
                {
                    return Some(Self {
                        hooks,
                        indexes: vec![index],
                    });
                }
            }

            #[cfg(any(test, feature = "pg_test"))]
            DISCOVERIES.with(|count| count.set(count.get() + 1));
            let mut indexes = Vec::new();
            let oids = PgList::<Oid>::from_pg(pg_sys::RelationGetIndexList(rel));
            for oid in oids.iter_oid() {
                let am = pg_sys::GetSysCacheOid(
                    pg_sys::SysCacheIdentifier::RELOID as _,
                    pg_sys::Anum_pg_class_relam as _,
                    Datum::from(oid),
                    Datum::null(),
                    Datum::null(),
                    Datum::null(),
                );
                if !am.is_paradedb_am() {
                    continue;
                }
                if let Some(index) = PgSearchRelation::try_open(oid, pg_sys::RowExclusiveLock as _)
                    && hooks.tracks(&index)
                {
                    indexes.push(index);
                }
            }
            pg_sys::list_free(oids.into_pg());
            if epoch != RELCACHE_EPOCH.load(Ordering::Relaxed) {
                check_for_interrupts();
                continue;
            }

            // Only cache a single OID. During concurrent replacement track both indexes.
            if indexes.len() <= 1 {
                if (*rel).rd_amcache.is_null() {
                    (*rel).rd_amcache =
                        pg_sys::MemoryContextAlloc(pg_sys::CacheMemoryContext, size_of::<Cache>());
                }
                (*rel).rd_amcache.cast::<Cache>().write(Cache {
                    epoch,
                    index: indexes
                        .first()
                        .map_or(pg_sys::InvalidOid, PgSearchRelation::oid),
                });
            }
            return (!indexes.is_empty()).then_some(Self { hooks, indexes });
        }
    }

    unsafe fn retire(&self, root: ItemPointerData, cid: CommandId) {
        if root.ip_posid == pg_sys::InvalidOffsetNumber {
            error!("could not resolve HOT root for index visibility");
        }
        let xid = pg_sys::GetCurrentFullTransactionId();
        for index in &self.indexes {
            (self.hooks.retired)(index, root, xid, cid);
        }
    }
}

unsafe fn root_offset(page: Page, off: OffsetNumber) -> OffsetNumber {
    let max = pgrx::PageGetMaxOffsetNumber!(Pointer::from(page)).get_as();
    if !(pg_sys::FirstOffsetNumber..=max).contains(&off) {
        return pg_sys::InvalidOffsetNumber;
    }
    let item = pgrx::PageGetItemId!(Pointer::from(page), off).get();
    if (*item).lp_flags() != pg_sys::LP_NORMAL {
        return pg_sys::InvalidOffsetNumber;
    }
    let tuple: HeapTupleHeader = pgrx::PageGetItem!(Pointer::from(page), item).get().cast();
    if !pgrx::HeapTupleHeaderIsHeapOnly!(tuple) {
        return off;
    }
    let mut roots = [pg_sys::InvalidOffsetNumber; pg_sys::MaxHeapTuplesPerPage as usize];
    pg_sys::heap_get_root_tuples(page, roots.as_mut_ptr());
    roots[usize::from(off - 1)]
}

// After HOT updates, the heap row may be at (0,3) while the index still
// points to (0,1). A delete or non-HOT update must retire the document
// at (0,1), the root of the HOT chain.
//
// We release the shared lock after finding the root so the heap can write
// to the page. We keep the page pinned through the write and callback so
// pruning can't invalidate the mapping before we use it.
//
// The pin disappears on a crash. PostgreSQL replays the writes from WAL,
// and the transaction's commit status tells us whether the delete took effect.
unsafe fn pin_root(
    rel: Relation,
    tid: ItemPointer,
) -> Option<(Participants, HeapBufferPin, ItemPointerData)> {
    let indexes = Participants::open(rel)?;
    let (block, off) = item_pointer_get_both(*tid);
    let pin = HeapBufferPin::read(&PgSearchRelation::from_pg(rel), block);
    let _lock = BorrowedBuffer::from_pg(pin.buffer());
    let mut root = *tid;
    root.ip_posid = root_offset(pgrx::BufferGetPage!(pin.buffer()).get(), off);
    Some((indexes, pin, root))
}

// Use pg_guard's entry guard explicitly for the version-dependent argument lists.
unsafe extern "C-unwind" fn tuple_delete(
    rel: Relation,
    tid: ItemPointer,
    cid: CommandId,
    #[cfg(feature = "pg19")] options: u32,
    snapshot: Snapshot,
    crosscheck: Snapshot,
    wait: bool,
    failure: *mut TM_FailureData,
    #[cfg(not(feature = "pg19"))] changing_partition: bool,
) -> TM_Result::Type {
    pgrx_extern_c_guard(|| {
        let target = pin_root(rel, tid);
        let delete = heap().tuple_delete.unwrap();
        let result = pg_guard_ffi_boundary(|| {
            delete(
                rel,
                tid,
                cid,
                #[cfg(feature = "pg19")]
                options,
                snapshot,
                crosscheck,
                wait,
                failure,
                #[cfg(not(feature = "pg19"))]
                changing_partition,
            )
        });
        if result == TM_Result::TM_Ok
            && let Some((indexes, _pin, root)) = target
        {
            indexes.retire(root, cid);
        }
        result
    })
}

unsafe extern "C-unwind" fn tuple_update(
    rel: Relation,
    tid: ItemPointer,
    slot: *mut TupleTableSlot,
    cid: CommandId,
    #[cfg(feature = "pg19")] options: u32,
    snapshot: Snapshot,
    crosscheck: Snapshot,
    wait: bool,
    failure: *mut TM_FailureData,
    lockmode: *mut LockTupleMode::Type,
    update_indexes: *mut UpdateIndexes,
) -> TM_Result::Type {
    pgrx_extern_c_guard(|| {
        let target = pin_root(rel, tid);
        let update = heap().tuple_update.unwrap();
        let result = pg_guard_ffi_boundary(|| {
            update(
                rel,
                tid,
                slot,
                cid,
                #[cfg(feature = "pg19")]
                options,
                snapshot,
                crosscheck,
                wait,
                failure,
                lockmode,
                update_indexes,
            )
        });
        if result == TM_Result::TM_Ok
            && *update_indexes == UPDATE_ALL
            && let Some((indexes, _pin, root)) = target
        {
            indexes.retire(root, cid);
        }
        result
    })
}

#[pg_guard]
unsafe extern "C-unwind" fn relation_vacuum(
    rel: Relation,
    params: VacuumOptions,
    strategy: BufferAccessStrategy,
) {
    if let Some(active) = Participants::open(rel) {
        for index in &active.indexes {
            (active.hooks.before_vacuum)(index);
        }
    }
    let vacuum = heap().relation_vacuum.unwrap();
    pg_guard_ffi_boundary(|| vacuum(rel, params, strategy));
}
