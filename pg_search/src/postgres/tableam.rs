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

use std::ffi::c_void;
use std::ptr;
use std::sync::OnceLock;

use self::visibility::VisibleRoots;
use crate::postgres::catalog::OidExt;
use crate::postgres::rel::PgSearchRelation;
use pgrx::pg_sys::{
    self, BlockNumber, CommandId, Datum, FullTransactionId, IndexBuildCallback, IndexInfo,
    ItemPointer, ItemPointerData, MemoryContext, Relation, Snapshot, TableAmRoutine, TableScanDesc,
    ValidateIndexState,
};
use pgrx::{PgBox, PgMemoryContexts, pg_extern, pg_guard};

mod mutations;
mod visibility;

#[cfg(any(test, feature = "pg_test"))]
const HOOKS: Option<&VisibilityHooks> = Some(&tests::HOOKS);
#[cfg(not(any(test, feature = "pg_test")))]
const HOOKS: Option<&VisibilityHooks> = Some(&visibility::HOOKS);

// The table AM tells each participating index when an indexed row is retired.
// New rows already reach the index through aminsert.
struct VisibilityHooks {
    participates: fn(&PgSearchRelation) -> bool,
    retired: fn(&PgSearchRelation, ItemPointerData, FullTransactionId, CommandId),
    before_vacuum: fn(&PgSearchRelation),
    validate: fn(&mut ValidationScan, ItemPointerData, bool),
    validation_complete: unsafe fn(&ValidationScan),
}

impl VisibilityHooks {
    unsafe fn tracks(&self, index: &PgSearchRelation) -> bool {
        let class = index.rd_rel;
        !index.rd_index.is_null()
            && index.is_live()
            && index.is_ready()
            && (*class).relpersistence as u8 == pg_sys::RELPERSISTENCE_PERMANENT
            && (*class).relam.is_paradedb_am()
            && (self.participates)(index)
    }
}

struct ValidationScan {
    index: PgSearchRelation,
    snapshot: Snapshot,
    roots: VisibleRoots,
}

#[pg_guard]
#[unsafe(no_mangle)]
unsafe extern "C-unwind" fn paradedb_begin_validation(
    index: Relation,
    snapshot: Snapshot,
    context: MemoryContext,
) -> *mut ValidationScan {
    let Some(hooks) = HOOKS else {
        return ptr::null_mut();
    };
    let scan = ValidationScan {
        index: PgSearchRelation::from_pg(index),
        snapshot,
        roots: VisibleRoots::new(),
    };
    if !hooks.tracks(&scan.index) {
        return ptr::null_mut();
    }

    // The executor frees this scan's state on completion or error.
    PgMemoryContexts::For(context).leak_and_drop_on_delete(scan)
}

#[pg_guard]
#[unsafe(no_mangle)]
unsafe extern "C-unwind" fn paradedb_validate_root(
    scan: *mut ValidationScan,
    root: ItemPointer,
    missing: bool,
) {
    if let Some(hooks) = HOOKS {
        (hooks.validate)(&mut *scan, *root, missing);
    }
}

#[pg_guard]
#[unsafe(no_mangle)]
unsafe extern "C-unwind" fn paradedb_validation_complete(scan: *const ValidationScan) {
    if let Some(hooks) = HOOKS {
        debug_assert!(!(*scan).snapshot.is_null());
        (hooks.validation_complete)(&*scan);
    }
}

unsafe extern "C-unwind" {
    #[link_name = "paradedb_mutation_dispatch"]
    static DISPATCH: TableAmRoutine;

    fn paradedb_index_build_range_scan(
        table: Relation,
        index: Relation,
        index_info: *mut IndexInfo,
        allow_sync: bool,
        any_visible: bool,
        progress: bool,
        start_block: BlockNumber,
        num_blocks: BlockNumber,
        callback: IndexBuildCallback,
        callback_state: *mut c_void,
        scan: TableScanDesc,
    ) -> f64;

    fn paradedb_index_validate_scan(
        table: Relation,
        index: Relation,
        index_info: *mut IndexInfo,
        snapshot: Snapshot,
        state: *mut ValidateIndexState,
    );
}

fn heap() -> &'static TableAmRoutine {
    static HEAP: OnceLock<TableAmRoutine> = OnceLock::new();
    HEAP.get_or_init(|| unsafe { *pg_sys::GetHeapamTableAmRoutine() })
}

#[pg_extern(
    schema = "pdb",
    sql = "
CREATE FUNCTION pdb.paradedb_heap_handler(internal) RETURNS table_am_handler
LANGUAGE c STRICT AS 'MODULE_PATHNAME', '@FUNCTION_NAME@';
CREATE ACCESS METHOD paradedb_heap TYPE TABLE HANDLER pdb.paradedb_heap_handler;
"
)]
fn paradedb_heap_handler(_fcinfo: pg_sys::FunctionCallInfo) -> PgBox<TableAmRoutine> {
    static ROUTINE: OnceLock<TableAmRoutine> = OnceLock::new();
    let routine = ROUTINE.get_or_init(|| unsafe {
        let mut am = *heap();
        am.relation_toast_am = Some(relation_toast_am);
        am.index_build_range_scan = Some(paradedb_index_build_range_scan);
        am.index_validate_scan = Some(paradedb_index_validate_scan);
        if HOOKS.is_some() {
            am.tuple_delete = DISPATCH.tuple_delete;
            am.tuple_update = DISPATCH.tuple_update;
            am.relation_vacuum = DISPATCH.relation_vacuum;
            pg_sys::CacheRegisterRelcacheCallback(Some(mutations::invalidate), Datum::null());
        }
        am
    });
    unsafe { PgBox::from_pg(ptr::from_ref(routine).cast_mut()) }
}

unsafe extern "C-unwind" fn relation_toast_am(_rel: Relation) -> pg_sys::Oid {
    pg_sys::HEAP_TABLE_AM_OID
}

#[cfg(any(test, feature = "pg_test"))]
#[pgrx::pg_schema]
mod tests {
    use super::mutations::paradedb_dispatch;
    use super::{ValidationScan, VisibilityHooks, heap, visibility};
    use crate::postgres::catalog::OidExt;
    use crate::postgres::rel::PgSearchRelation;
    use pgrx::itemptr::item_pointer_get_both;
    use pgrx::pg_sys::{self, CommandId, FullTransactionId, ItemPointerData, Oid};
    use pgrx::{Spi, pg_extern, pg_test};
    use std::cell::{Cell, RefCell};
    use std::ptr;

    pub(super) static HOOKS: VisibilityHooks = VisibilityHooks {
        participates: visibility::HOOKS.participates,
        retired,
        before_vacuum,
        validate,
        validation_complete,
    };

    thread_local! {
        static TARGET: Cell<Oid> = const { Cell::new(pg_sys::InvalidOid) };
        static EVENTS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    }

    #[pg_extern(schema = "pdb")]
    fn test_heap_events(target: Oid) -> Vec<String> {
        TARGET.set(target);
        EVENTS.take()
    }

    fn observing(index: &PgSearchRelation) -> bool {
        index.rel_oid() == Some(TARGET.get())
    }

    fn retired(
        index: &PgSearchRelation,
        tid: ItemPointerData,
        xid: FullTransactionId,
        cid: CommandId,
    ) {
        (visibility::HOOKS.retired)(index, tid, xid, cid);
        if observing(index) {
            assert_eq!(xid.value, unsafe {
                pg_sys::GetCurrentFullTransactionId().value
            });
            assert_ne!(cid, pg_sys::InvalidCommandId);
            let name = index.name();
            let (block, offset) = item_pointer_get_both(tid);
            EVENTS
                .with_borrow_mut(|events| events.push(format!("{name} retire ({block},{offset})")));
        }
    }

    fn before_vacuum(index: &PgSearchRelation) {
        (visibility::HOOKS.before_vacuum)(index);
        if observing(index) {
            EVENTS.with_borrow_mut(|events| events.push("before vacuum".into()));
        }
    }

    fn validate(scan: &mut ValidationScan, root: ItemPointerData, missing: bool) {
        (visibility::HOOKS.validate)(scan, root, missing);
        if !observing(&scan.index) {
            return;
        }
        let (block, offset) = item_pointer_get_both(root);
        let status = if missing { "missing" } else { "present" };
        EVENTS.with_borrow_mut(|events| events.push(format!("{status} ({block},{offset})")));
    }

    unsafe fn validation_complete(scan: &ValidationScan) {
        (visibility::HOOKS.validation_complete)(scan);
        if observing(&scan.index) {
            EVENTS.with_borrow_mut(|events| events.push("validated".into()));
        }
    }

    #[pg_test]
    fn heap_access_method_oid() {
        let oid = Spi::get_one::<pg_sys::Oid>(
            "SELECT oid FROM pg_am WHERE amhandler = 'pdb.paradedb_heap_handler'::regproc",
        )
        .unwrap()
        .unwrap();
        assert!(oid.is_paradedb_heap());
        assert!(!pg_sys::HEAP_TABLE_AM_OID.is_paradedb_heap());
        assert!(!pg_sys::InvalidOid.is_paradedb_heap());
    }

    #[pg_test]
    fn heap_skips_untracked_writes() {
        let uses_heap = |oid| {
            let table = PgSearchRelation::open(oid);
            unsafe { ptr::eq(paradedb_dispatch(table.as_ptr()), heap()) }
        };
        Spi::run(
            "CREATE TABLE untracked (id int) USING paradedb_heap;
             INSERT INTO untracked VALUES (1), (2);
             UPDATE untracked SET id = id + 1;
             DELETE FROM untracked;
             CREATE TEMP TABLE local_only (id int PRIMARY KEY) USING paradedb_heap;
             INSERT INTO local_only VALUES (1);
             DELETE FROM local_only;",
        )
        .unwrap();
        let (table, temp) = Spi::get_two::<Oid, Oid>(
            "SELECT 'untracked'::regclass::oid, 'local_only'::regclass::oid",
        )
        .unwrap();
        let table = table.unwrap();
        assert!(uses_heap(table));
        assert!(uses_heap(temp.unwrap()));

        Spi::run("ALTER TABLE untracked ADD PRIMARY KEY (id)").unwrap();
        assert!(!uses_heap(table));
        Spi::run(
            "INSERT INTO untracked VALUES (1), (2) ON CONFLICT DO NOTHING;
             UPDATE untracked SET id = id + 2;
             DELETE FROM untracked;",
        )
        .unwrap();
        assert!(uses_heap(table));
    }

    #[pg_test]
    fn heap_skips_unrelated_index_locks() {
        Spi::run(
            "CREATE TABLE mixed (id int PRIMARY KEY, body text) USING paradedb_heap;
             CREATE INDEX mixed_search ON mixed USING paradedb (id, body);",
        )
        .unwrap();
        let (table, primary) =
            Spi::get_two::<Oid, Oid>("SELECT 'mixed'::regclass::oid, 'mixed_pkey'::regclass::oid")
                .unwrap();
        let table = PgSearchRelation::open(table.unwrap());
        let mode = pg_sys::RowExclusiveLock as _;
        let mut indexes = table.paradedb_indices(mode);
        let index = indexes.next().unwrap();
        assert_eq!(index.name(), "mixed_search");
        assert!(indexes.next().is_none());
        unsafe {
            assert!(pg_sys::CheckRelationOidLockedByMe(index.oid(), mode, false));
            assert!(!pg_sys::CheckRelationOidLockedByMe(
                primary.unwrap(),
                mode,
                false
            ));
        }
    }

    #[pg_test]
    fn heap_index_readiness() {
        Spi::run(
            "CREATE TABLE readiness (id int PRIMARY KEY, body text) USING paradedb_heap;
             CREATE INDEX ready_idx ON readiness USING paradedb (id, body);
             INSERT INTO readiness VALUES (1, 'building'), (2, 'validating'), (3, 'dropping');
             SELECT pdb.test_heap_events('readiness'::regclass);
             UPDATE pg_index SET indisvalid = false, indisready = false
               WHERE indexrelid = 'ready_idx'::regclass;
             DELETE FROM readiness WHERE id = 1;
             UPDATE pg_index SET indisready = true WHERE indexrelid = 'ready_idx'::regclass;
             DELETE FROM readiness WHERE id = 2;
             UPDATE pg_index SET indisready = false, indislive = false
               WHERE indexrelid = 'ready_idx'::regclass;
             DELETE FROM readiness;",
        )
        .unwrap();
        assert_eq!(EVENTS.take(), ["ready_idx retire (0,2)"]);
    }

    #[pg_test]
    fn heap_mutation_events() {
        Spi::run(
            "CREATE TABLE changes (id int PRIMARY KEY, body text, extra int) USING paradedb_heap;
             SELECT pdb.test_heap_events('changes'::regclass);
             INSERT INTO changes VALUES (1, 'first');
             CREATE INDEX search_changes ON changes USING paradedb (id, body);
             UPDATE changes SET extra = 1;
             UPDATE changes SET body = 'second';
             UPDATE changes SET extra = 2;
             DELETE FROM changes;
             INSERT INTO changes VALUES (2, 'next') ON CONFLICT DO NOTHING;
             DROP INDEX search_changes;
             DELETE FROM changes;",
        )
        .unwrap();
        assert_eq!(
            EVENTS.take(),
            ["search_changes retire (0,1)", "search_changes retire (0,3)",]
        );
    }
}
