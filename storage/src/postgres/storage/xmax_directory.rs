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
#![allow(clippy::missing_safety_doc, unsafe_op_in_unsafe_fn)]

use crate::api::{HashMap, HashSet};
use crate::index::directory::utils::SegmentUpdate;
use crate::index::mvcc::{IndexKind, MVCCDirectory, MvccSatisfies};
use crate::index::writer::index::PendingSegment;
use crate::postgres::heap::HeapFetchState;
use crate::postgres::rel::{AmCache, PgSearchRelation};
use crate::postgres::storage::LinkedItemList;
use crate::postgres::storage::block::{
    CTID_MAP_EXT, LinkedList, PgItem, SegmentMetaEntry, SegmentMetaEntryContent,
    bm25_max_free_space,
};
use crate::postgres::storage::metadata::{CleanupAdmission, METAPAGE, MetaPage};
use crate::postgres::utils::u64_to_item_pointer;
use anyhow::{Result, bail, ensure};
use bytemuck::{Pod, Zeroable, pod_read_unaligned};
use itertools::kmerge as merge_sorted;
use pgrx::pg_sys::{
    self, BlockNumber, CommandId, Datum, FullTransactionId, Snapshot, TransactionId,
};
use pgrx::{
    PgMemoryContexts, check_for_interrupts, direct_function_call_as_datum, varlena_to_byte_slice,
};
use std::cell::{OnceCell, RefCell};
use std::io::Write;
use std::num::NonZeroUsize;
use std::ops::Range;
use std::sync::Arc;
use std::{iter, ptr, slice};
use tantivy::columnar::column_index::{
    OptionalIndex, open_optional_index, serialize_optional_index,
};
use tantivy::columnar::column_values::VecColumn;
use tantivy::columnar::{
    Cardinality, CodecType, Column, ColumnIndex, ColumnarReader, DynamicColumn,
};
#[cfg(test)]
use tantivy::columnar::{ColumnType, ColumnarWriter};
use tantivy::directory::{FileSlice, OwnedBytes, RamDirectory, TerminatingWrite};
use tantivy::fastfield::{AliveBitSet, write_alive_bitset};
use tantivy::index::{SegmentComponent, SegmentId, SegmentMeta};
use tantivy::indexer::merger::IndexMerger;
use tantivy::merge_policy::{LogMergePolicy, MergePolicy};
use tantivy::schema::{FAST, Schema};
use tantivy::{
    BitSet, Directory, Index, IndexMeta, IndexSettings, IndexSortByField, Order, Segment,
    SegmentReader, doc,
};

const PENDING_PER_PAGE: usize = bm25_max_free_space() / size_of::<MutableXmaxEntry>();
// An append can overshoot the freeze threshold by one batch.
const MUTABLE_ROWS: usize = SEGMENT_ROWS - PENDING_PER_PAGE;

/// A deletion waiting to be flushed. We keep the command ID so later statements in the same
/// transaction can see the delete.
#[derive(Clone, Copy, Debug, Pod, Zeroable)]
#[repr(C, packed)]
struct MutableXmaxEntry {
    ctid: u64,
    xmax: u64,         // zero for an already certified build/merge deletion
    snapshot_xid: u64, // top-level for DML, physical for a certified deletion
    cmax: CommandId,
}

impl From<MutableXmaxEntry> for PgItem {
    /// Copy the deletion into PostgreSQL memory so it can be added to a page.
    fn from(mut event: MutableXmaxEntry) -> Self {
        let size = size_of::<MutableXmaxEntry>();
        let ptr = unsafe { PgMemoryContexts::CurrentMemoryContext.copy_ptr_into(&mut event, size) };
        Self(ptr.cast(), size)
    }
}

impl From<PgItem> for MutableXmaxEntry {
    /// Read a deletion from a page where the bytes may be unaligned.
    fn from(PgItem(ptr, size): PgItem) -> Self {
        assert_eq!(size, size_of::<Self>());
        pod_read_unaligned(unsafe { slice::from_raw_parts(ptr.cast(), size) })
    }
}

impl MutableXmaxEntry {
    /// Check the deleting transaction and, if needed, its parent. Reuse the result for other rows
    /// deleted by the same transaction.
    fn resolve(self, outcomes: &mut HashMap<u64, Outcome>) -> Outcome {
        if self.xmax == 0 {
            return Outcome::Committed;
        }
        let mut lookup = |xid| {
            *outcomes
                .entry(xid)
                .or_insert_with(|| unsafe { Outcome::lookup(xid) })
        };
        match lookup(self.xmax) {
            Outcome::Committed if self.snapshot_xid != self.xmax => lookup(self.snapshot_xid),
            status => status,
        }
    }
}

/// We keep the deleting transaction ID because older snapshots may still see the row.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Pod, Zeroable)]
#[repr(C)]
struct Committed {
    ctid: u64,
    snapshot_xid: u64,
}

/// Each search index keeps its own record of which rows were deleted and when. Looking up a row
/// by its CTID lets us apply deletes without rewriting search segments.
pub struct XmaxDirectory<'a> {
    index: &'a PgSearchRelation,
    root: BlockNumber,
}

/// Why we are flushing deletes and how much work to do.
pub enum XmaxMaintenance<'a> {
    /// Flush at most one sealed segment during a write.
    Foreground,
    /// Flush segments whose row counts have stayed the same since the last check.
    Idle(&'a HashMap<SegmentId, usize>),
    /// Process all pending segments, leaving unresolved deletes for later.
    Flush,
    /// Remove dead CTIDs once search segments hide them permanently and old readers finish.
    Vacuum(&'a dyn Fn(u64) -> bool),
}

impl<'a> XmaxDirectory<'a> {
    /// Store the row location (CTID) and deleting transaction (xmax) in CTID order.
    pub(crate) fn metadata() -> IndexMeta {
        let mut schema = Schema::builder();
        schema.add_u64_field(DeleteSegment::CTID, FAST);
        schema.add_u64_field(DeleteSegment::XMAX, FAST);
        let settings = IndexSettings {
            sort_by_field: Some(IndexSortByField {
                field: DeleteSegment::CTID.into(),
                order: Order::Asc,
            }),
            docstore_compress_dedicated_thread: false,
            codec_types: DeleteSegment::CODECS.to_vec(),
            ..IndexSettings::default()
        };
        IndexMeta {
            schema: schema.build(),
            index_settings: settings,
            persisted_custom_extensions: vec![CTID_MAP_EXT.to_owned()],
            segments: Vec::new(),
            opstamp: 0,
            payload: None,
        }
    }

    /// Set up the deletion directory for a new index before writes begin.
    pub fn create(index: &'a PgSearchRelation) -> Self {
        let segments = LinkedItemList::<SegmentMetaEntry>::create_with_fsm(index);
        let root = segments.get_header_blockno();
        MetaPage::open(index).set_visibility_root(root);
        unsafe { (*AmCache::get(index.as_ptr())).visibility_root = root };
        Self { index, root }
    }

    /// Open the directory if this index tracks its own deletions.
    pub fn open(index: &'a PgSearchRelation) -> Option<Self> {
        let mut root = unsafe { (*AmCache::get(index.as_ptr())).visibility_root };
        if root == 0 {
            root = MetaPage::open(index)
                .visibility_root()
                .unwrap_or(pg_sys::InvalidBlockNumber);
            unsafe { (*AmCache::get(index.as_ptr())).visibility_root = root };
        }
        (root != pg_sys::InvalidBlockNumber).then_some(Self { index, root })
    }

    /// Lock the list of segments for reading so their pages cannot be reused while we copy them.
    fn reader(&self) -> XmaxReader<'a> {
        let guard = MetaPage::open(self.index)
            .page_lock(self.root, pg_sys::AccessShareLock as _, false)
            .expect("blocking xmax catalog lock");
        let mut mutable = Vec::new();
        let mut immutable = Vec::new();
        let mut catalog = LinkedItemList::<SegmentMetaEntry>::open(self.index, self.root);
        unsafe {
            catalog.for_each(|_, entry| {
                if entry.is_mutable() {
                    mutable.push(entry);
                } else {
                    immutable.push(entry);
                }
            });
        }
        XmaxReader {
            index: self.index,
            mutable,
            immutable,
            committed: OnceCell::new(),
            _guard: guard,
        }
    }

    /// Record a delete while its transaction is still open.
    pub fn retire(&self, ctid: u64, xid: FullTransactionId, cid: CommandId) {
        let snapshot_xid = unsafe { pg_sys::GetTopFullTransactionId().value };
        self.append(iter::once(MutableXmaxEntry {
            ctid,
            xmax: xid.value,
            snapshot_xid,
            cmax: cid,
        }));
    }

    /// Record deletes that an index build or merge has already verified.
    pub fn retire_committed(&self, deletes: &[(u64, u64)]) {
        self.append(
            deletes
                .iter()
                .map(|&(ctid, snapshot_xid)| MutableXmaxEntry {
                    ctid,
                    xmax: 0,
                    snapshot_xid,
                    cmax: 0,
                }),
        );
    }

    /// Append deletes one page at a time and try to flush when a segment fills up.
    fn append(&self, mut entries: impl ExactSizeIterator<Item = MutableXmaxEntry>) {
        if entries.len() == 0 {
            return;
        }
        let mut metas = LinkedItemList::open(self.index, self.root);
        while entries.len() > 0 {
            let batch: Vec<_> = entries.by_ref().take(PENDING_PER_PAGE).collect();
            let appended = unsafe { metas.append_mutable(self.index, &batch, MUTABLE_ROWS) };
            if appended.frozen
                && !unsafe { pg_sys::IsInParallelMode() || pg_sys::ParallelWorkerNumber >= 0 }
            {
                self.maintain(XmaxMaintenance::Foreground);
            }
        }
    }

    /// Collect the CTIDs that VACUUM confirms are dead. If the list would exceed
    /// maintenance_work_mem, return None so VACUUM can check documents individually.
    pub fn dead_ctids(&self, is_dead: impl Fn(u64) -> bool) -> Option<Vec<u64>> {
        const BYTES_PER_KB: usize = 1024;
        let budget =
            (unsafe { pg_sys::maintenance_work_mem } as usize).saturating_mul(BYTES_PER_KB);
        let limit = budget / size_of::<u64>();
        let dir = self.reader();
        let pending = dir.pending().map(|entry| entry.ctid);
        let committed = dir.committed_rows().map(|entry| entry.ctid);
        let mut dead = Vec::new();
        for ctid in pending.chain(committed).filter(|&ctid| is_dead(ctid)) {
            if dead.len() == limit {
                return None;
            }
            if dead.len() == dead.capacity() {
                let capacity = (dead.len() + 1).next_power_of_two().min(limit);
                dead.reserve_exact(capacity - dead.len());
            }
            dead.push(ctid);
        }
        drop(dir);
        dead.sort_unstable();
        dead.dedup();
        Some(dead)
    }

    /// Flush the selected segments one writer at a time. Writes and idle checks skip this work if
    /// another writer is busy.
    pub fn maintain(&self, mode: XmaxMaintenance<'_>) {
        let meta = MetaPage::open(self.index);
        let opportunistic = matches!(mode, XmaxMaintenance::Foreground | XmaxMaintenance::Idle(_));
        let Some(_writer) = meta.page_lock(METAPAGE, pg_sys::ExclusiveLock as _, opportunistic)
        else {
            return;
        };
        let mut metas = LinkedItemList::<SegmentMetaEntry>::open(self.index, self.root);
        let frozen = unsafe {
            metas.freeze_mutable_segments_matching(|entry| match &mode {
                XmaxMaintenance::Foreground => {
                    matches!(entry.content, SegmentMetaEntryContent::Mutable(m) if m.frozen)
                }
                XmaxMaintenance::Idle(idle) => {
                    idle.get(&entry.segment_id()) == Some(&entry.num_docs())
                }
                XmaxMaintenance::Flush | XmaxMaintenance::Vacuum(_) => true,
            })
        };
        // Bound the work charged to a single write.
        for entry in frozen {
            check_for_interrupts();
            self.flush_segment(&entry, &mode);
            if matches!(mode, XmaxMaintenance::Foreground) {
                break;
            }
        }
        if let XmaxMaintenance::Vacuum(dead) = mode {
            self.prune(dead);
        }
    }

    /// Move committed deletes into Tantivy, drop aborted ones and keep unresolved ones pending.
    fn flush_segment(&self, entry: &SegmentMetaEntry, mode: &XmaxMaintenance<'_>) {
        let mut outcomes = HashMap::default();
        let mut pending = entry
            .mutable_entries::<MutableXmaxEntry>(self.index)
            .expect("reading frozen xmax segment");
        let mut committed = Vec::new();
        pending.retain(|event| {
            if let XmaxMaintenance::Vacuum(dead) = mode
                && dead(event.ctid)
            {
                return false;
            }
            match event.resolve(&mut outcomes) {
                Outcome::InProgress | Outcome::Unknown => true,
                Outcome::Aborted => false,
                Outcome::Committed => {
                    committed.push(Committed {
                        ctid: event.ctid,
                        snapshot_xid: event.snapshot_xid,
                    });
                    false
                }
            }
        });
        if pending.len() == entry.max_doc() as usize {
            return;
        }

        let directory = MVCCDirectory::open(self.index, IndexKind::Xmax, MvccSatisfies::Snapshot);
        let mut update = SegmentUpdate::default();
        update.previous_ids.insert(entry.segment_id());
        let segment = if committed.is_empty() {
            None
        } else {
            let xmax = XmaxIndex::try_from(directory.clone()).expect("opening xmax index");
            Some(
                xmax.insert(&committed, &mut update.previous_ids)
                    .expect("writing xmax segment"),
            )
        };
        update.segments = segment.as_slice();
        if !pending.is_empty() {
            update
                .mutable
                .push(unsafe { SegmentMetaEntry::from_items(self.index, &pending, true) });
        }
        directory
            .publish(update, None)
            .expect("publishing xmax segment");
    }

    /// Remove dead CTIDs from committed segments so old deletes cannot hide new rows that reuse
    /// those locations.
    fn prune(&self, dead: &dyn Fn(u64) -> bool) {
        let directory = MVCCDirectory::open(self.index, IndexKind::Xmax, MvccSatisfies::Snapshot);
        let xmax = XmaxIndex::try_from(directory.clone()).expect("opening xmax index");
        let mut update = SegmentUpdate::default();
        let mut segments = Vec::new();
        for entry in directory.all_entries().values() {
            check_for_interrupts();
            let output = xmax.prune(entry, dead).expect("vacuuming xmax segment");
            if output
                .as_ref()
                .is_some_and(|new| new.id() == entry.segment_id())
            {
                continue;
            }
            update.previous_ids.insert(entry.segment_id());
            segments.extend(output);
        }
        if !update.previous_ids.is_empty() {
            update.segments = &segments;
            directory
                .publish(update, None)
                .expect("publishing vacuumed xmax segments");
        }
    }
}

/// A view of pending and committed deletes that holds the catalog lock until we finish reading.
struct XmaxReader<'a> {
    index: &'a PgSearchRelation,
    mutable: Vec<SegmentMetaEntry>,
    immutable: Vec<SegmentMetaEntry>,
    committed: OnceCell<XmaxIndex>,
    _guard: CleanupAdmission,
}

impl XmaxReader<'_> {
    /// Read only the pending entries published when we opened this reader.
    fn pending(&self) -> impl Iterator<Item = MutableXmaxEntry> + '_ {
        self.mutable.iter().flat_map(|e| {
            e.mutable_entries(self.index)
                .expect("reading mutable xmax segment")
        })
    }

    /// Open the Tantivy index on first use and read one committed segment.
    fn load(&self, entry: &SegmentMetaEntry) -> DeleteSegment {
        self.committed
            .get_or_init(|| {
                XmaxIndex::try_from(MVCCDirectory::open(
                    self.index,
                    IndexKind::Xmax,
                    MvccSatisfies::Snapshot,
                ))
                .expect("opening xmax index")
            })
            .read(entry)
            .expect("reading xmax segment")
    }

    /// Read all committed deletes for VACUUM, regardless of which ones a query can see.
    fn committed_rows(&self) -> impl Iterator<Item = Committed> + '_ {
        self.immutable
            .iter()
            .flat_map(|entry| self.load(entry).into_rows())
    }

    /// Reuse cached deletes and fall back to the heap if the query would exceed work_mem.
    fn cached_runs(
        &self,
        pending: impl FnOnce(usize) -> (Vec<Committed>, bool),
    ) -> Option<Vec<Run>> {
        const BYTES_PER_KB: usize = 1024;
        const PENDING_BYTES: usize = size_of::<Committed>() + 2 * size_of::<(u64, Outcome)>();
        // Budget both cold loads and cached runs. A pending delete may need
        // outcomes for its own transaction and its parent.
        let budget = unsafe { pg_sys::work_mem as usize } * BYTES_PER_KB;
        let pending_versions: Vec<_> = self
            .mutable
            .iter()
            .map(|e| (e.segment_id(), e.max_doc()))
            .collect();
        let slots = pending_versions
            .iter()
            .map(|(_, n)| *n as usize)
            .sum::<usize>();
        let bytes = self
            .immutable
            .iter()
            .map(XmaxIndex::cache_bytes)
            .sum::<usize>();
        if bytes + slots * PENDING_BYTES > budget {
            RUNS.take();
            return None;
        }

        let mut cache = RunCache {
            previous: RUNS.take(),
            retained: Vec::new(),
        };
        let mut runs = Vec::new();
        if slots != 0 {
            let resolved = cache.get(RunKey::Pending(pending_versions), || {
                let (entries, reusable) = pending(slots);
                (DeleteRun::from(entries.as_slice()), reusable)
            });
            if !resolved.is_empty() {
                runs.push(resolved);
            }
        }
        for entry in &self.immutable {
            runs.push(cache.get(RunKey::Immutable(entry.segment_id()), || {
                (DeleteRun::from(vec![self.load(entry)]), true)
            }));
        }
        RUNS.set(cache.retained);
        Some(runs)
    }

    // Only a batch of final outcomes can be reused. Store the deleting XIDs
    // so even a query with an earlier snapshot can use the same batch.
    unsafe fn resolve_pending(
        &self,
        query: &QuerySnapshot,
        snapshot: Snapshot,
        slots: usize,
    ) -> (Vec<Committed>, bool) {
        let mut deleted = Vec::with_capacity(slots);
        let mut statuses = HashMap::default();
        let mut heap = None;
        let current = pg_sys::GetTopFullTransactionIdIfAny().value;
        let mut reusable = true;
        for event in self.pending() {
            let MutableXmaxEntry {
                ctid,
                xmax,
                snapshot_xid,
                cmax,
            } = event;
            let visible_xid = if xmax == 0 {
                snapshot_xid
            } else if current != 0 && snapshot_xid == current {
                reusable = false;
                if cmax >= (*snapshot).curcid
                    || !pg_sys::TransactionIdIsCurrentTransactionId(TransactionId::from(
                        xmax as u32,
                    ))
                {
                    continue;
                }
                0
            } else {
                match event.resolve(&mut statuses) {
                    Outcome::Committed => snapshot_xid,
                    Outcome::Aborted => continue,
                    Outcome::InProgress => {
                        reusable = false;
                        continue;
                    }
                    Outcome::Unknown => {
                        reusable = false;
                        if !query.sees(snapshot_xid) {
                            continue;
                        }
                        let fetch = heap.get_or_insert_with(|| {
                            HeapFetchState::new(&self.index.heap_relation().expect("missing heap"))
                        });
                        let mut tid = pg_sys::ItemPointerData::default();
                        u64_to_item_pointer(ctid, &mut tid);
                        if fetch.fetch_tuple(&mut tid, snapshot, &mut false, &mut false) {
                            continue;
                        }
                        0
                    }
                }
            };
            deleted.push(Committed {
                ctid,
                snapshot_xid: visible_xid,
            });
        }
        deleted.sort_unstable();
        deleted.dedup_by_key(|entry| entry.ctid);
        (deleted, reusable)
    }
}

/// The segment ID lets this PostgreSQL process reuse an immutable set of deletes across queries.
#[derive(Eq, PartialEq)]
enum RunKey {
    Immutable(SegmentId),
    Pending(Vec<(SegmentId, u32)>),
}

// Cached runs own their bytes. Only immutable segments and final transaction
// outcomes survive a query. A mutable segment's ID and bound name a fixed prefix.
thread_local! {
    static RUNS: RefCell<Vec<(RunKey, Run)>> = const { RefCell::new(Vec::new()) };
}

struct RunCache {
    previous: Vec<(RunKey, Run)>,
    retained: Vec<(RunKey, Run)>,
}

impl RunCache {
    fn get(&mut self, key: RunKey, load: impl FnOnce() -> (DeleteRun, bool)) -> Run {
        let (run, reusable) = match self.previous.iter().position(|(k, _)| k == &key) {
            Some(pos) => (self.previous.swap_remove(pos).1, true),
            None => {
                let (entries, reusable) = load();
                (Arc::new(entries), reusable)
            }
        };
        if reusable {
            self.retained.push((key, run.clone()));
        }
        run
    }
}

impl MetaPage {
    /// Wait for readers to finish copying segment data before replacing segments.
    pub(crate) fn lock_xmax_catalog(
        &self,
        catalog: &LinkedItemList<SegmentMetaEntry>,
    ) -> CleanupAdmission {
        self.page_lock(
            catalog.get_header_blockno(),
            pg_sys::AccessExclusiveLock as _,
            false,
        )
        .unwrap()
    }
}

/// A second Tantivy index in the same PostgreSQL relation, sorted by the deleted row's CTID.
struct XmaxIndex {
    index: Index,
}

impl TryFrom<MVCCDirectory> for XmaxIndex {
    type Error = tantivy::TantivyError;
    /// Open Tantivy on the deletion files stored in PostgreSQL.
    fn try_from(directory: MVCCDirectory) -> Result<Self, Self::Error> {
        Ok(Self {
            index: Index::open(directory)?,
        })
    }
}
impl XmaxIndex {
    /// Build and merge segments in memory so only the final files go to disk.
    fn staging(&self) -> Result<Index> {
        Ok(Index::create(
            RamDirectory::create(),
            self.index.schema(),
            self.index.settings().clone(),
        )?)
    }

    /// Use the segment ID and row count from PostgreSQL to open the segment in Tantivy.
    fn segment(&self, entry: &SegmentMetaEntry) -> Segment {
        self.index.segment(
            self.index
                .new_segment_meta(entry.segment_id(), entry.max_doc()),
        )
    }

    /// Copy the compressed columns and block summary so readers can release the PostgreSQL pages.
    fn read(&self, entry: &SegmentMetaEntry) -> Result<DeleteSegment> {
        let segment = self.segment(entry);
        let mut bytes = segment
            .open_read(SegmentComponent::FastFields)?
            .read_bytes()?
            .to_vec();
        if matches!(entry.content, SegmentMetaEntryContent::Immutable(files) if files.ctid_map.is_some())
        {
            let summary = segment.open_read(SegmentComponent::Custom(CTID_MAP_EXT.into()))?;
            bytes.extend_from_slice(&summary.read_bytes()?);
        }
        DeleteSegment::open(OwnedBytes::new(bytes))
    }

    /// Estimate how much memory this segment will take in the cache.
    fn cache_bytes(entry: &SegmentMetaEntry) -> usize {
        let SegmentMetaEntryContent::Immutable(files) = entry.content else {
            unreachable!()
        };
        let bytes = files.file_entries().map(|(file, _)| file.total_bytes).sum();
        DeleteRun::cache_bytes(entry.max_doc() as usize, bytes)
    }

    /// Write the columns and block summary to PostgreSQL before publishing the segment.
    fn persist(&self, staged: &Segment) -> Result<SegmentMeta> {
        let target = self.index.new_segment_with_id(staged.id());
        let write = |component: SegmentComponent, bytes: &[u8]| -> Result<()> {
            let mut file = target.open_write(component)?;
            file.write_all(bytes)?;
            file.terminate()?;
            Ok(())
        };
        let fields = staged
            .open_read(SegmentComponent::FastFields)?
            .read_bytes()?;
        let reader = SegmentReader::open(staged)?;
        let ctids = reader.fast_fields().u64(DeleteSegment::CTID)?;
        ensure!(
            ctids.num_docs() == reader.max_doc(),
            "incomplete CTID column"
        );
        let mut summary = Vec::new();
        DeleteSegment::append_summary(ctids.values.iter(), &mut summary)?;
        ensure!(
            fields.len() + summary.len() <= MAX_SEGMENT_BYTES,
            "oversized xmax segment"
        );
        write(SegmentComponent::FastFields, &fields)?;
        if !summary.is_empty() {
            write(SegmentComponent::Custom(CTID_MAP_EXT.into()), &summary)?;
        }
        Ok(staged.meta().clone())
    }

    /// Add a batch of deletes and merge it with any segments the merge policy selects. Track
    /// which old segments the result replaces.
    fn insert(&self, rows: &[Committed], retired: &mut HashSet<SegmentId>) -> Result<SegmentMeta> {
        const MIN_INPUTS: usize = 2;
        let mut policy = LogMergePolicy::default();
        policy.set_min_num_segments(MIN_INPUTS);
        policy.set_min_layer_size(1);
        policy.set_max_docs_before_merge(DeleteSegment::MAX_ROWS / MIN_INPUTS);
        let staging = self.staging()?;
        let mut output = Self::build(&staging, rows)?;
        let mut metas = self.index.searchable_segment_metas()?;
        loop {
            metas.push(output.meta().clone());
            let candidates = policy.compute_merge_candidates(Some(self.index.directory()), &metas);
            metas.pop();
            let Some(group) = candidates.into_iter().find(|c| c.0.contains(&output.id())) else {
                break;
            };
            let mut remaining = DeleteSegment::MAX_ROWS - output.meta().num_docs() as usize;
            let mut inputs = vec![output];
            metas.retain(|meta| {
                if !group.0.contains(&meta.id()) || meta.num_docs() as usize > remaining {
                    return true;
                }
                remaining -= meta.num_docs() as usize;
                inputs.push(self.index.segment(meta.clone()));
                retired.insert(meta.id());
                false
            });
            ensure!(inputs.len() > 1, "empty xmax merge candidate");
            output = Self::merge(&staging, &inputs, vec![None; inputs.len()])?;
        }
        let output = Self::retain(&staging, output, |_| false)?.expect("nonempty deletion batch");
        self.persist(&output)
    }

    /// Remove dead CTIDs from one segment. Return None if no entries remain.
    fn prune(
        &self,
        entry: &SegmentMetaEntry,
        dead: &dyn Fn(u64) -> bool,
    ) -> Result<Option<SegmentMeta>> {
        let staging = self.staging()?;
        match Self::retain(&staging, self.segment(entry), dead)? {
            Some(segment) if segment.id() == entry.segment_id() => Ok(Some(segment.meta().clone())),
            Some(segment) => self.persist(&segment).map(Some),
            None => Ok(None),
        }
    }

    /// Write one Tantivy document per committed delete.
    fn build(index: &Index, rows: &[Committed]) -> Result<Segment> {
        let schema = index.schema();
        let ctid = schema.get_field(DeleteSegment::CTID)?;
        let xmax = schema.get_field(DeleteSegment::XMAX)?;
        let budget = NonZeroUsize::new(SEGMENT_ROWS * size_of::<Committed>()).unwrap();
        let mut pending = PendingSegment::new(index, budget)?;
        for row in rows {
            pending.add_document(doc!(ctid => row.ctid, xmax => row.snapshot_xid))?;
        }
        pending.finalize()
    }

    /// Merge segments, copying only the rows selected by each input's mask.
    fn merge(
        index: &Index,
        inputs: &[Segment],
        alive: Vec<Option<AliveBitSet>>,
    ) -> Result<Segment> {
        check_for_interrupts();
        let output = index.new_segment();
        let directory = index.directory().clone();
        let merger = IndexMerger::open_with_custom_alive_set(
            index.schema(),
            index.settings().clone(),
            inputs,
            alive,
            Box::new(move || directory.wants_cancel()),
            true,
        )?;
        let count = merger.write(&output)?;
        Ok(output.with_max_doc(count))
    }

    /// Drop dead CTIDs and keep the earliest delete for each remaining CTID.
    fn retain(
        staging: &Index,
        segment: Segment,
        mut dead: impl FnMut(u64) -> bool,
    ) -> Result<Option<Segment>> {
        let reader = SegmentReader::open(&segment)?;
        let ctids = reader.fast_fields().u64(DeleteSegment::CTID)?;
        let xids = reader.fast_fields().u64(DeleteSegment::XMAX)?;
        let mut alive = None;
        let mut previous = None;
        for (doc, ctid) in ctids.values.iter().enumerate() {
            let doc = doc as u32;
            let remove = if dead(ctid) {
                doc
            } else if let Some((key, prior)) = previous
                && key == ctid
            {
                if xids.values.get_val(doc) < xids.values.get_val(prior) {
                    previous = Some((ctid, doc));
                    prior
                } else {
                    doc
                }
            } else {
                previous = Some((ctid, doc));
                continue;
            };
            alive
                .get_or_insert_with(|| BitSet::with_max_value_and_full(reader.max_doc()))
                .remove(remove);
        }
        let Some(alive) = alive else {
            return Ok(Some(segment));
        };
        if alive.len() == 0 {
            return Ok(None);
        }
        let mut mask = Vec::new();
        write_alive_bitset(&alive, &mut mask)?;
        let alive = AliveBitSet::open(OwnedBytes::new(mask));
        Ok(Some(Self::merge(
            staging,
            slice::from_ref(&segment),
            vec![Some(alive)],
        )?))
    }
}

// Keep pending batches small. Bound the document remapping table for sorted merges separately.
const BATCH_BYTES: usize = 256 * 1024;
const SEGMENT_ROWS: usize = BATCH_BYTES / size_of::<Committed>();
const MERGE_BYTES: usize = 4 * 1024 * 1024;
const MAX_SEGMENT_BYTES: usize = MERGE_BYTES * 2;

// One uncompressed key per 32 CTIDs limits point lookups to five compressed probes.
const SAMPLE_STRIDE: usize = 32;
const READER_BYTES: usize = 1024;

type Run = Arc<DeleteRun>;
/// One segment of compressed CTIDs and deleting transaction IDs. Samples speed up lookups, and an
/// optional summary lists the heap blocks that contain deletes.
#[derive(Debug)]
struct DeleteSegment {
    blocks: Option<OptionalIndex>,
    samples: Box<[u64]>,
    last: u64,
    ctids: Column<u64>,
    xmax: Column<u64>,
}

impl DeleteSegment {
    const MAX_ROWS: usize = MERGE_BYTES / size_of::<Committed>();
    const CTID: &str = "ctid";
    const XMAX: &str = "xmax";
    // Worker threads share readers. BlockwiseLinearV2 has a thread-locality requirement.
    const CODECS: &[CodecType] = &[CodecType::Bitpacked, CodecType::Linear];

    /// Write a segment to bytes so tests can read it back.
    #[cfg(test)]
    fn write(
        rows: impl ExactSizeIterator<Item = Committed> + Clone,
        output: &mut Vec<u8>,
    ) -> Result<()> {
        let count = rows.len();
        ensure!(
            (1..=SEGMENT_ROWS).contains(&count),
            "invalid delete batch size"
        );
        let mut writer = ColumnarWriter::default();
        writer.record_column_type(Self::CTID, ColumnType::U64, false);
        writer.record_column_type(Self::XMAX, ColumnType::U64, false);
        for (doc, row) in rows.clone().enumerate() {
            writer.record_numerical(doc as u32, Self::CTID, row.ctid);
            writer.record_numerical(doc as u32, Self::XMAX, row.snapshot_xid);
        }
        writer.serialize(count as u32, None, Self::CODECS, &mut *output)?;
        Self::append_summary(rows.map(|row| row.ctid), output)
    }

    /// Read the segment and check that each row has one CTID and one deleting transaction ID.
    fn open(bytes: OwnedBytes) -> Result<Self> {
        ensure!(bytes.len() <= MAX_SEGMENT_BYTES, "oversized delete segment");
        let (columns, blocks) = Self::split_summary(bytes)?;
        let reader = ColumnarReader::open(FileSlice::new(Arc::new(columns)))?;
        ensure!(
            (1..=Self::MAX_ROWS as u32).contains(&reader.num_docs()),
            "invalid delete segment size"
        );
        let column = |name: &str| -> Result<Column<u64>> {
            if let [handle] = reader.read_columns(name)?.as_slice()
                && let [cardinality, codec, ..] = handle.file_slice().read_bytes()?.as_slice()
                && *cardinality == Cardinality::Full as u8
                && Self::CODECS.iter().any(|c| c.to_code() == *codec)
                && let DynamicColumn::U64(col) = handle.open()?
                && col.get_cardinality() == Cardinality::Full
                && col.num_docs() == reader.num_docs()
            {
                return Ok(col);
            }
            bail!("invalid delete segment column {name}")
        };
        Ok(Self::new(column(Self::CTID)?, column(Self::XMAX)?, blocks))
    }

    /// Sample evenly spaced CTIDs so a lookup only needs to search a small part of the column.
    fn new(ctids: Column<u64>, xmax: Column<u64>, blocks: Option<OptionalIndex>) -> Self {
        Self {
            blocks,
            samples: (0..ctids.num_docs())
                .step_by(SAMPLE_STRIDE)
                .map(|doc| ctids.values.get_val(doc))
                .collect(),
            last: ctids.values.get_val(ctids.num_docs() - 1),
            ctids,
            xmax,
        }
    }

    /// Find the first row at or after this CTID, or return the row count if there is none.
    fn lower_bound(&self, ctid: u64) -> u32 {
        let end = self.samples.partition_point(|&v| v < ctid) * SAMPLE_STRIDE;
        let mut lo = end.saturating_sub(SAMPLE_STRIDE) as u32;
        let mut hi = (end as u32).min(self.ctids.num_docs());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.ctids.values.get_val(mid) < ctid {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// Read the CTID and deleting transaction ID at the same position in both columns.
    fn row(&self, doc: u32) -> Committed {
        Committed {
            ctid: self.ctids.values.get_val(doc),
            snapshot_xid: self.xmax.values.get_val(doc),
        }
    }

    /// Read all deletes in CTID order.
    fn into_rows(self) -> impl Iterator<Item = Committed> {
        (0..self.ctids.num_docs()).map(move |doc| self.row(doc))
    }
}

/// A list of deletes sorted by CTID, split across one or more segments.
#[derive(Debug, Default)]
struct DeleteRun {
    segments: Vec<DeleteSegment>,
}

impl From<&[Committed]> for DeleteRun {
    /// Use the same lookup format for sorted pending deletes as for committed deletes.
    fn from(rows: &[Committed]) -> Self {
        let column = |values: Vec<u64>| Column {
            index: ColumnIndex::Full,
            values: Arc::new(VecColumn::from(values)),
        };
        let segments: Vec<_> = rows
            .chunks(SEGMENT_ROWS)
            .map(|batch| {
                let (ctids, xmax) = batch.iter().map(|r| (r.ctid, r.snapshot_xid)).unzip();
                let mut bytes = Vec::new();
                DeleteSegment::encode_summary(batch.iter().map(|r| r.ctid), &mut bytes)
                    .expect("encoding pending block summary");
                let blocks = DeleteSegment::open_summary(OwnedBytes::new(bytes))
                    .expect("opening pending block summary");
                DeleteSegment::new(column(ctids), column(xmax), blocks)
            })
            .collect();
        Self::from(segments)
    }
}

impl DeleteRun {
    fn is_empty(&self) -> bool {
        self.segments.is_empty()
    }

    /// Include the samples and per-segment reader costs in the cache estimate.
    fn cache_bytes(rows: usize, encoded: usize) -> usize {
        encoded
            + rows.div_ceil(SAMPLE_STRIDE) * size_of::<u64>()
            + rows.div_ceil(SEGMENT_ROWS)
                * (size_of::<DeleteSegment>() + READER_BYTES + METADATA_BYTES)
    }

    /// Skip segments that end before this CTID.
    fn segments_from(&self, ctid: u64) -> &[DeleteSegment] {
        let start = self.segments.partition_point(|s| s.last < ctid);
        &self.segments[start..]
    }

    /// List affected blocks in this range, or return None if a summary is missing.
    fn blocks(&self, span: Range<u32>) -> Option<impl Iterator<Item = u32> + '_> {
        let segments = self.segments_from(u64::from(span.start) << u16::BITS);
        let end = segments.partition_point(|s| s.samples[0] >> u16::BITS < u64::from(span.end));
        let segments = &segments[..end];
        if segments.iter().any(|s| s.blocks.is_none()) {
            return None;
        }
        Some(
            segments
                .iter()
                .flat_map(|s| {
                    let first = (s.samples[0] >> u16::BITS) as u32;
                    s.blocks
                        .iter()
                        .flat_map(|index| index.iter_non_null_docs())
                        .map(move |offset| first + offset)
                })
                .skip_while(move |&block| block < span.start)
                .take_while(move |&block| block < span.end),
        )
    }

    /// Find the deleting transaction for a CTID. The caller checks whether the query can see it.
    fn lookup(&self, ctid: u64) -> Option<u64> {
        let segment = self.segments_from(ctid).first()?;
        if ctid < segment.samples[0] {
            return None;
        }
        let doc = segment.lower_bound(ctid);
        (segment.ctids.values.get_val(doc) == ctid).then(|| segment.xmax.values.get_val(doc))
    }

    /// Read deletes between two CTIDs, including both ends.
    fn range(&self, first: u64, last: u64) -> impl Iterator<Item = Committed> + '_ {
        self.segments_from(first)
            .iter()
            .take_while(move |s| s.samples[0] <= last)
            .flat_map(move |s| {
                let start = if first <= s.samples[0] {
                    0
                } else {
                    s.lower_bound(first)
                };
                (start..s.ctids.num_docs()).map(|doc| s.row(doc))
            })
            .take_while(move |row| row.ctid <= last)
    }
}

impl From<Vec<DeleteSegment>> for DeleteRun {
    /// Group segments that are already in CTID order into one run.
    fn from(segments: Vec<DeleteSegment>) -> Self {
        Self { segments }
    }
}

// OptionalIndex expands a small metadata entry per 2^16 logical rows on open.
const GROUP_ROWS: u32 = 1 << u16::BITS;
const MAX_GROUPS: u32 = 64;
const METADATA_BYTES: usize = MAX_GROUPS as usize * size_of::<[u32; 4]>();
const SUMMARY_MAGIC: &[u8; 4] = b"XBL1";

impl DeleteSegment {
    /// Store each affected heap block once as an offset from the first block. Skip the summary if
    /// the blocks are too far apart.
    fn encode_summary(ctids: impl Iterator<Item = u64>, out: &mut Vec<u8>) -> Result<()> {
        let mut blocks = ctids.map(|tid| tid >> u16::BITS);
        let Some(first) = blocks.next() else {
            return Ok(());
        };
        let mut offsets = vec![0];
        for block in blocks {
            let Some(offset) = block.checked_sub(first) else {
                return Ok(());
            };
            if offset >= u64::from(MAX_GROUPS * GROUP_ROWS) {
                return Ok(());
            }
            let offset = offset as u32;
            if offsets.last() != Some(&offset) {
                offsets.push(offset);
            }
        }
        serialize_optional_index(&offsets.as_slice(), offsets.last().unwrap() + 1, out)?;
        Ok(())
    }

    /// Tag the summary so readers can tell when a segment has one.
    fn append_summary(ctids: impl Iterator<Item = u64>, out: &mut Vec<u8>) -> Result<()> {
        let start = out.len();
        Self::encode_summary(ctids, out)?;
        let len = u32::try_from(out.len() - start)?;
        if len != 0 {
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(SUMMARY_MAGIC);
        }
        Ok(())
    }

    /// Separate the columns from the optional block summary. Older segments have only columns.
    fn split_summary(bytes: OwnedBytes) -> Result<(OwnedBytes, Option<OptionalIndex>)> {
        if !bytes.ends_with(SUMMARY_MAGIC) {
            return Ok((bytes, None));
        }
        const TRAILER: usize = size_of::<u32>() + SUMMARY_MAGIC.len();
        ensure!(bytes.len() >= TRAILER, "missing block summary length");
        let (body, mut trailer) = bytes.rsplit(TRAILER);
        let len = trailer.read_u32() as usize;
        ensure!(len > 0 && len < body.len(), "invalid block summary length");
        let (columns, summary) = body.rsplit(len);
        Ok((columns, Self::open_summary(summary)?))
    }

    /// Read the block bitmap and reject it if it covers too many blocks.
    fn open_summary(bytes: OwnedBytes) -> Result<Option<OptionalIndex>> {
        if bytes.is_empty() {
            return Ok(None);
        }
        let index = open_optional_index(FileSlice::new(Arc::new(bytes)))?;
        ensure!(
            index.num_docs() <= MAX_GROUPS * GROUP_ROWS,
            "oversized block summary"
        );
        Ok(Some(index))
    }
}

/// What PostgreSQL knows about the transaction that deleted a row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outcome {
    Committed,
    Aborted,
    InProgress,
    /// PostgreSQL can no longer tell us the outcome, so we cannot assume the delete committed.
    Unknown,
}

impl Outcome {
    /// Ask PostgreSQL for the outcome using the full transaction ID. This handles ID wraparound
    /// and checks whether PostgreSQL still has the transaction history.
    unsafe fn lookup(xid: u64) -> Self {
        let Some(value) =
            direct_function_call_as_datum(pg_sys::pg_xact_status, &[Some(Datum::from(xid))])
        else {
            return Outcome::Unknown;
        };
        let text = value.cast_mut_ptr::<pg_sys::varlena>();
        let result = match varlena_to_byte_slice(text) {
            b"committed" => Outcome::Committed,
            b"aborted" => Outcome::Aborted,
            b"in progress" => Outcome::InProgress,
            _ => Outcome::Unknown,
        };
        pg_sys::pfree(text.cast());
        result
    }
}

/// Recover the full ID of a recent transaction, accounting for 32-bit IDs wrapping around.
fn full_xid(xid: TransactionId, next: u64) -> u64 {
    next.wrapping_sub((next as u32).wrapping_sub(xid.into_inner()) as u64)
}

/// The caller must first confirm the transaction committed. Return zero if all snapshots can see
/// it. Otherwise keep the original transaction ID since PostgreSQL may have forgotten its parent.
pub unsafe fn committed_xid(xid: TransactionId) -> Option<u64> {
    if xid == pg_sys::InvalidTransactionId {
        return None;
    }
    if xid == pg_sys::FrozenTransactionId || xid == pg_sys::BootstrapTransactionId {
        return Some(0);
    }
    if pg_sys::GlobalVisCheckRemovableXid(ptr::null_mut(), xid) {
        return Some(0);
    }
    Some(full_xid(xid, pg_sys::ReadNextFullTransactionId().value))
}

/// The query's transaction ID bounds and the transactions active when it took its snapshot.
#[derive(Debug)]
struct QuerySnapshot {
    xmin: u64,
    xmax: u64,
    active: HashSet<u64>,
}

impl QuerySnapshot {
    /// Copy the snapshot data we need. Return None if the query must use heap visibility checks.
    unsafe fn capture(snapshot: Snapshot) -> Option<Self> {
        let snapshot = snapshot.as_ref()?;
        if snapshot.snapshot_type != pg_sys::SnapshotType::SNAPSHOT_MVCC
            || snapshot.takenDuringRecovery
            || snapshot.suboverflowed
            || pg_sys::XactIsoLevel == pg_sys::XACT_SERIALIZABLE as i32
        {
            return None;
        }
        let next = pg_sys::ReadNextFullTransactionId().value;
        // XidInMVCCSnapshot checks both arrays for a non-overflowed primary snapshot.
        let mut active = HashSet::default();
        for (xids, len) in [
            (snapshot.xip, snapshot.xcnt as usize),
            (snapshot.subxip, snapshot.subxcnt as usize),
        ] {
            if len > 0 {
                let entries = slice::from_raw_parts(xids, len);
                active.extend(entries.iter().map(|&xid| full_xid(xid, next)));
            }
        }
        Some(Self {
            xmin: full_xid(snapshot.xmin, next),
            xmax: full_xid(snapshot.xmax, next),
            active,
        })
    }

    /// Check whether a known committed transaction was visible when this snapshot was taken.
    fn sees(&self, xid: u64) -> bool {
        xid < self.xmin || (xid < self.xmax && !self.active.contains(&xid))
    }
}

/// Everything a query needs to check document visibility without calling PostgreSQL again.
#[derive(Debug)]
pub struct Visibility {
    snapshot: QuerySnapshot,
    runs: Vec<Run>,
}

impl Visibility {
    /// Combine committed segments with pending deletes visible to this query. The caller must
    /// hold the cleanup lock from segment selection until this finishes.
    pub unsafe fn load(index: &PgSearchRelation, snapshot: Snapshot) -> Option<Self> {
        let flags = index.rd_index.as_ref()?;
        if !(flags.indisvalid && flags.indisready && flags.indislive) {
            return None;
        }
        if index.snapshot_precedes_build(snapshot) {
            index.report_snapshot_too_old();
        }
        let query = QuerySnapshot::capture(snapshot)?;
        let directory = XmaxDirectory::open(index)?.reader();
        let runs =
            directory.cached_runs(|slots| directory.resolve_pending(&query, snapshot, slots))?;
        Some(Self {
            snapshot: query,
            runs,
        })
    }

    /// Check whether there are any deletes to examine, including ones this snapshot cannot see.
    pub fn has_deletes(&self) -> bool {
        !self.runs.is_empty()
    }

    /// Group neighboring heap blocks that may contain deletes. Return None if we lack a summary
    /// for any part of the range.
    pub fn delete_blocks(&self, span: Range<u32>) -> Option<Vec<Range<u32>>> {
        let runs = self
            .runs
            .iter()
            .map(|run| run.blocks(span.clone()))
            .collect::<Option<Vec<_>>>()?;
        let mut ranges: Vec<Range<u32>> = Vec::new();
        for block in merge_sorted(runs) {
            if let Some(last) = ranges.last_mut()
                && block <= last.end
            {
                last.end = block + 1;
            } else {
                ranges.push(block..block + 1);
            }
        }
        Some(ranges)
    }

    /// Check whether any run contains a delete in this CTID range, regardless of the snapshot.
    pub fn may_have_deletes(&self, first: u64, last: u64) -> bool {
        self.runs
            .iter()
            .any(|run| run.range(first, last).next().is_some())
    }

    /// If even the newest insert predates the snapshot's oldest active transaction, skip
    /// individual insert checks.
    pub fn all_inserts_visible_through(&self, max_xmin: u64) -> bool {
        max_xmin < self.snapshot.xmin
    }

    /// Check whether this query can see a committed insert.
    pub fn sees_insert(&self, xmin: u64) -> bool {
        self.snapshot.sees(xmin)
    }

    /// Check whether this query can see a delete for this CTID.
    pub fn is_deleted(&self, ctid: u64) -> bool {
        self.runs
            .iter()
            .any(|run| run.lookup(ctid).is_some_and(|xid| self.snapshot.sees(xid)))
    }

    /// A document is visible if the query sees its insert and no delete.
    pub fn is_visible(&self, ctid: u64, xmin: u64) -> bool {
        self.sees_insert(xmin) && !self.is_deleted(ctid)
    }

    /// List each CTID hidden by a delete once, in order.
    pub fn deleted_ctids(&self) -> impl Iterator<Item = u64> + '_ {
        self.deleted_ctids_in_range(0, u64::MAX)
    }

    /// Merge the sorted runs within this inclusive range and check the earliest delete for each
    /// CTID against the snapshot.
    pub fn deleted_ctids_in_range(&self, first: u64, last: u64) -> impl Iterator<Item = u64> + '_ {
        let runs = self.runs.iter().map(move |run| run.range(first, last));
        let mut last_ctid = None;
        merge_sorted(runs)
            .filter(move |entry| last_ctid.replace(entry.ctid) != Some(entry.ctid))
            .filter(|entry| self.snapshot.sees(entry.snapshot_xid))
            .map(|entry| entry.ctid)
    }
}

#[cfg(test)]
mod column_tests {
    use super::*;
    use std::mem::size_of_val;

    #[test]
    fn block_summary_round_trips_sparse_and_dense_blocks() -> Result<()> {
        let first = u32::MAX - 2 * (1 << u16::BITS);
        let last = first + (1 << u16::BITS);
        let rows: Vec<_> = (first..first + 8192)
            .chain([last, last])
            .enumerate()
            .map(|(i, block)| Committed {
                ctid: (u64::from(block) << u16::BITS) | (1 + (i % 2) as u64),
                snapshot_xid: 7,
            })
            .collect();
        let mut bytes = Vec::new();
        DeleteSegment::write(rows.iter().copied(), &mut bytes)?;
        let bytes = OwnedBytes::new(bytes);
        let (legacy, _) = DeleteSegment::split_summary(bytes.clone())?;
        let stored = DeleteRun::from(vec![DeleteSegment::open(bytes)?]);
        for run in [stored, DeleteRun::from(rows.as_slice())] {
            assert!(run.blocks(first..last).unwrap().eq(first..first + 8192));
            assert!(run.blocks(last..u32::MAX).unwrap().eq([last]));
        }
        let run = DeleteRun::from(vec![DeleteSegment::open(legacy)?]);
        assert!(run.blocks(first..last).is_none());
        assert!(run.blocks(0..first).unwrap().next().is_none());
        assert_eq!(run.lookup(rows[0].ctid), Some(7));
        Ok(())
    }

    #[test]
    fn widely_scattered_deletes_fall_back_to_exact_lookups() -> Result<()> {
        let rows = [1, u64::from(u32::MAX - 1) << u16::BITS].map(|ctid| Committed {
            ctid,
            snapshot_xid: 7,
        });
        let mut bytes = Vec::new();
        DeleteSegment::write(rows.iter().copied(), &mut bytes)?;
        let run = DeleteRun::from(vec![DeleteSegment::open(OwnedBytes::new(bytes))?]);
        assert!(run.blocks(0..u32::MAX).is_none());
        assert_eq!(run.lookup(rows[1].ctid), Some(7));
        Ok(())
    }

    #[test]
    fn compressed_segments_round_trip_and_seek_across_boundaries() -> Result<()> {
        let mut rows: Vec<_> = (0..SEGMENT_ROWS * 2)
            .map(|n| Committed {
                ctid: n as u64 * 3,
                snapshot_xid: (1 << u32::BITS) + (n % 7) as u64,
            })
            .collect();
        rows.push(Committed {
            ctid: u64::MAX,
            snapshot_xid: u64::MAX,
        });
        let original: Run = DeleteRun::from(rows.as_slice()).into();
        assert!(original.range(0, u64::MAX).eq(rows.iter().copied()));
        assert_eq!(
            original.lookup(rows[SEGMENT_ROWS].ctid),
            Some(rows[SEGMENT_ROWS].snapshot_xid)
        );
        let mut segments = Vec::new();
        let mut size = 0;
        for batch in rows.chunks(SEGMENT_ROWS) {
            let mut bytes = Vec::new();
            DeleteSegment::write(batch.iter().copied(), &mut bytes)?;
            size += bytes.len();
            segments.push(DeleteSegment::open(OwnedBytes::new(bytes))?);
        }
        assert!(size < size_of_val(rows.as_slice()));
        let run = DeleteRun::from(segments);
        assert!(run.range(0, u64::MAX).eq(rows.iter().copied()));
        for row in &rows {
            assert_eq!(run.lookup(row.ctid), Some(row.snapshot_xid));
            if row.ctid > 0 {
                assert_eq!(run.lookup(row.ctid - 1), None);
            }
        }
        let first = rows[SEGMENT_ROWS - 1].ctid;
        let last = rows[SEGMENT_ROWS].ctid;
        assert!(
            run.range(first, last)
                .eq(rows[SEGMENT_ROWS - 1..=SEGMENT_ROWS].iter().copied())
        );
        assert!(run.range(first + 1, last - 1).next().is_none());
        assert!(run.range(last, first).next().is_none());
        assert!(run.range(u64::MAX, u64::MAX).eq(rows.last().copied()));
        Ok(())
    }
}

#[cfg(test)]
mod visibility_tests {

    use super::*;

    #[test]
    fn full_xid_wraparound() {
        let epoch = 1u64 << u32::BITS;
        let next = epoch + 12;
        assert_eq!(full_xid(u32::MAX.into(), next), epoch - 1);
        assert_eq!(full_xid(3.into(), next), epoch + 3);
        assert_eq!(full_xid(12.into(), next), next);
    }

    #[test]
    fn delete_blocks_coalesces_runs_and_keeps_snapshot_checks() {
        let delete = |block: u64, snapshot_xid| Committed {
            ctid: (block << u16::BITS) + 1,
            snapshot_xid,
        };
        let view = Visibility {
            snapshot: QuerySnapshot {
                xmin: 13,
                xmax: 18,
                active: [13].into_iter().collect(),
            },
            runs: vec![
                DeleteRun::from(&[delete(1, 12), delete(3, 13), delete(7, 9)][..]).into(),
                DeleteRun::from(&[delete(2, 0), delete(3, 13), delete(6, 18)][..]).into(),
            ],
        };
        assert_eq!(view.delete_blocks(0..8).unwrap(), [1..4, 6..8]);
        assert_eq!(view.delete_blocks(2..7).unwrap(), [2..4, 6..7]);
        assert!(view.delete_blocks(4..6).unwrap().is_empty());
        assert!(!view.is_deleted(delete(3, 13).ctid));
        assert!(view.is_deleted(delete(7, 9).ctid));
    }

    #[test]
    fn point_lookup_and_range_merge_agree() {
        let delete = |ctid, snapshot_xid| Committed { ctid, snapshot_xid };
        let view = Visibility {
            snapshot: QuerySnapshot {
                xmin: 13,
                xmax: 18,
                active: [13, 15].into_iter().collect(),
            },
            runs: vec![
                DeleteRun::from(&[delete(1, 15), delete(3, 16), delete(5, 18)][..]).into(),
                DeleteRun::from(&[delete(2, 0), delete(3, 16), delete(4, 12)][..]).into(),
            ],
        };
        assert!(view.all_inserts_visible_through(12));
        assert!(!view.all_inserts_visible_through(13));
        assert!(view.is_visible(1, 0));
        assert!(!view.is_visible(1, 15));
        assert!(!view.is_visible(1, 18));
        assert!(view.is_visible(5, 17));
        assert_eq!(view.deleted_ctids().collect::<Vec<_>>(), [2, 3, 4]);
        for first in 0..=6 {
            for last in 0..=6 {
                let point = (first..=last).filter(|&id| view.is_deleted(id));
                assert!(view.deleted_ctids_in_range(first, last).eq(point));
            }
        }
    }
}

#[cfg(any(test, feature = "pg_test"))]
#[pgrx::pg_schema]
mod tests {
    use super::{
        MutableXmaxEntry, Outcome, PENDING_PER_PAGE, Visibility, XmaxDirectory, XmaxMaintenance,
        full_xid,
    };
    use crate::api::HashMap;
    use crate::index::mvcc::{IndexKind, MVCCDirectory, MvccSatisfies};
    use crate::postgres::rel::PgSearchRelation;
    use crate::postgres::storage::block::SegmentMetaEntryContent;
    use crate::postgres::storage::metadata::MetaPage;
    use crate::postgres::storage::{LinkedItemList, XLOG_FPI_BATCH_SIZE};
    use pgrx::{Spi, pg_sys, pg_test, spi};
    use std::sync::Arc;
    use tantivy::{Directory, Index};

    #[pg_test]
    unsafe fn directory_rollover_and_reuse() -> spi::Result<()> {
        Spi::run(
            "CREATE TABLE mvcc_queue (id bigint PRIMARY KEY, body text) USING heap;
             CREATE INDEX mvcc_queue_idx ON mvcc_queue USING paradedb (id, body)",
        )?;
        let oid = Spi::get_one::<pg_sys::Oid>("SELECT 'mvcc_queue_idx'::regclass::oid")?.unwrap();
        let index = PgSearchRelation::with_lock(oid, pg_sys::RowExclusiveLock as _);
        assert!(!index.mvcc_aware());
        let directory = XmaxDirectory::create(&index);
        assert!(index.mvcc_aware());
        let snapshot = pg_sys::GetActiveSnapshot();
        let count = (PENDING_PER_PAGE * XLOG_FPI_BATCH_SIZE * 2 + 1) as u64;
        let deletes: Vec<_> = (1..=count).rev().map(|i| ((i << 16) | 1, 0)).collect();
        let (batch, remaining) = deletes.split_at(PENDING_PER_PAGE * XLOG_FPI_BATCH_SIZE);
        directory.retire_committed(batch);
        Spi::run("SET LOCAL work_mem = '64kB'")?;
        assert!(Visibility::load(&index, snapshot).is_none());
        directory.retire_committed(remaining);
        directory.maintain(XmaxMaintenance::Flush);
        assert_eq!(directory.reader().pending().count(), 0);
        let original = Visibility::load(&index, snapshot).expect("compressed deletes fit work_mem");
        Spi::run("RESET work_mem")?;
        assert!(
            original
                .deleted_ctids()
                .eq(deletes.iter().rev().map(|&(ctid, _)| ctid))
        );

        let first = deletes[0].0;
        directory.retire_committed(&[(first, 0)]);
        directory.maintain(XmaxMaintenance::Vacuum(&|ctid| ctid == first));
        let retained = directory.dead_ctids(|_| true).unwrap();
        assert_eq!(retained.len(), count as usize - 1);
        assert!(!retained.contains(&first));
        assert!(original.is_deleted(first));
        assert!(
            Visibility::load(&index, snapshot)
                .unwrap()
                .is_visible(first, 0)
        );

        let mut command = *snapshot;
        let xid = pg_sys::GetCurrentFullTransactionId();
        directory.retire(first, xid, command.curcid);
        directory.maintain(XmaxMaintenance::Flush);
        assert_eq!(directory.reader().pending().count(), 1);
        assert!(
            !Visibility::load(&index, &mut command)
                .unwrap()
                .is_deleted(first)
        );
        command.curcid += 1;
        assert!(
            Visibility::load(&index, &mut command)
                .unwrap()
                .is_deleted(first)
        );
        directory.maintain(XmaxMaintenance::Vacuum(&|_| true));
        assert!(!Visibility::load(&index, snapshot).unwrap().has_deletes());
        Ok(())
    }

    #[pg_test]
    unsafe fn directory_merges_interleaved_deletes() -> spi::Result<()> {
        Spi::run(
            "CREATE TABLE mvcc_merge (id bigint PRIMARY KEY, body text) USING heap;
             INSERT INTO mvcc_merge VALUES (1, 'apple');
             CREATE INDEX mvcc_merge_idx ON mvcc_merge USING paradedb (id, body)",
        )?;
        let oid = Spi::get_one::<pg_sys::Oid>("SELECT 'mvcc_merge_idx'::regclass::oid")?.unwrap();
        let index = PgSearchRelation::with_lock(oid, pg_sys::RowExclusiveLock as _);
        let directory = XmaxDirectory::create(&index);
        let snapshot = pg_sys::GetActiveSnapshot();
        const BATCHES: u64 = 8;
        const ROWS: u64 = 4096;
        for batch in 1..=BATCHES {
            let deletes: Vec<_> = (0..ROWS)
                .rev()
                .map(|row| (row * BATCHES + batch, 0))
                .collect();
            directory.retire_committed(&deletes);
            directory.maintain(XmaxMaintenance::Flush);
        }
        let dir = directory.reader();
        assert_eq!(dir.immutable.len(), 1);
        {
            let xmax = MVCCDirectory::open(&index, IndexKind::Xmax, MvccSatisfies::Snapshot);
            let search = MVCCDirectory::open(&index, IndexKind::Search, MvccSatisfies::Snapshot);
            let deletes = Index::open(xmax.clone()).unwrap();
            let docs = Index::open(search.clone()).unwrap();
            assert!(deletes.schema().get_field("xmax").is_ok());
            assert!(deletes.schema().get_field("body").is_err());
            assert!(docs.schema().get_field("body").is_ok());
            assert!(docs.schema().get_field("xmax").is_err());
            let metas = deletes.searchable_segment_metas().unwrap();
            let indexed = docs.searchable_segment_metas().unwrap();
            assert_eq!(metas.len(), 1);
            assert_eq!(metas[0].max_doc(), (ROWS * BATCHES) as u32);
            assert_eq!(indexed.len(), 1);
            assert_eq!(indexed[0].max_doc(), 1);
            assert_ne!(indexed[0].id(), metas[0].id());
            let files = xmax.list_managed_files().unwrap();
            let search_files = search.list_managed_files().unwrap();
            assert!(!files.is_empty() && !search_files.is_empty());
            assert!(files.is_disjoint(&search_files));
        }
        assert!(
            dir.committed_rows()
                .map(|row| row.ctid)
                .eq(1..=ROWS * BATCHES)
        );
        drop(dir);
        let before = Visibility::load(&index, snapshot).unwrap();
        directory.retire_committed(&[(3, 0), (3, 0), (1, 0)]);
        directory.maintain(XmaxMaintenance::Flush);
        directory.maintain(XmaxMaintenance::Vacuum(&|id| id % 2 == 0));
        let after = Visibility::load(&index, snapshot).unwrap();
        assert!(before.deleted_ctids().eq(1..=ROWS * BATCHES));
        assert!(after.deleted_ctids().eq((1..=ROWS * BATCHES).step_by(2)));
        Ok(())
    }

    #[pg_test]
    unsafe fn directory_resume_sealed_batches() -> spi::Result<()> {
        Spi::run(
            "CREATE TABLE mvcc_sealed (id bigint PRIMARY KEY, body text) USING heap;
             CREATE INDEX mvcc_sealed_idx ON mvcc_sealed USING paradedb (id, body)",
        )?;
        let oid = Spi::get_one::<pg_sys::Oid>("SELECT 'mvcc_sealed_idx'::regclass::oid")?.unwrap();
        let index = PgSearchRelation::with_lock(oid, pg_sys::RowExclusiveLock as _);
        let directory = XmaxDirectory::create(&index);
        let mut command = *pg_sys::GetActiveSnapshot();
        command.curcid = 1;
        directory.retire_committed(&[(2, 0)]);
        let pending = Visibility::load(&index, &mut command).unwrap();
        assert!(pending.deleted_ctids().eq([2]));
        if index.need_wal() {
            let warm = Visibility::load(&index, &mut command).unwrap();
            assert!(Arc::ptr_eq(&pending.runs[0], &warm.runs[0]));
        }
        directory.retire(1, pg_sys::GetCurrentFullTransactionId(), 0);
        let local = Visibility::load(&index, &mut command).unwrap();
        assert!(local.deleted_ctids().eq([1, 2]));
        command.curcid = 0;
        assert!(
            Visibility::load(&index, &mut command)
                .unwrap()
                .deleted_ctids()
                .eq([2])
        );
        command.curcid = 1;
        directory.maintain(XmaxMaintenance::Flush);
        let original = Visibility::load(&index, &mut command).unwrap();
        assert_eq!(original.runs.len(), 2);
        if index.need_wal() {
            let warm = Visibility::load(&index, &mut command).unwrap();
            assert!(Arc::ptr_eq(&original.runs[1], &warm.runs[1]));
        }

        directory.retire_committed(&[(3, 0)]);
        // Simulate a cancelled flush after freezing, before publication.
        let block = MetaPage::open(&index).visibility_root().unwrap();
        let mut metas = LinkedItemList::open(&index, block);
        assert!(!metas.freeze_mutable_segments_matching(|_| true).is_empty());
        directory.retire_committed(&[(4, 0)]);
        let before = Visibility::load(&index, &mut command).unwrap();
        assert!(before.deleted_ctids().eq(1..=4));
        directory.maintain(XmaxMaintenance::Flush);
        let after = Visibility::load(&index, &mut command).unwrap();
        assert!(after.deleted_ctids().eq(before.deleted_ctids()));
        assert_eq!(directory.reader().pending().count(), 1);
        directory.maintain(XmaxMaintenance::Vacuum(&|id| id == 2 || id == 3));
        let latest = Visibility::load(&index, &mut command).unwrap();
        assert!(latest.deleted_ctids().eq([1, 4]));
        assert!(before.deleted_ctids().eq(1..=4));
        Ok(())
    }

    #[pg_test]
    unsafe fn directory_sweep_respects_published_prefix() -> spi::Result<()> {
        Spi::run(
            "CREATE TABLE mvcc_idle (id int PRIMARY KEY, body text) USING heap;
             CREATE INDEX mvcc_idle_idx ON mvcc_idle USING paradedb (id, body)",
        )?;
        let oid = Spi::get_one::<pg_sys::Oid>("SELECT 'mvcc_idle_idx'::regclass::oid")?.unwrap();
        let index = PgSearchRelation::with_lock(oid, pg_sys::RowExclusiveLock as _);
        let directory = XmaxDirectory::create(&index);
        directory.retire_committed(&[(1, 0)]);
        let metas = MetaPage::open(&index).xmax_segment_metas().unwrap();
        let entry = metas.list(None)[0];
        let SegmentMetaEntryContent::Mutable(log) = entry.content else {
            panic!("missing pending log")
        };
        let mut idle = HashMap::default();
        idle.insert(entry.segment_id(), entry.num_docs());

        // An interrupted append wrote the item but never published its new bound.
        LinkedItemList::open(&index, log.header_block).add_items(
            &[MutableXmaxEntry {
                ctid: 99,
                xmax: 0,
                snapshot_xid: 0,
                cmax: 0,
            }],
            None,
        );
        let old = directory.reader();
        directory.retire_committed(&[(2, 0)]);
        assert!(old.pending().map(|e| e.ctid).eq([1]));
        drop(old);
        directory.maintain(XmaxMaintenance::Idle(&idle));
        let latest = directory.reader();
        assert!(latest.pending().map(|e| e.ctid).eq([1, 2]));
        assert_eq!(latest.immutable.len(), 0);
        drop(latest);

        idle.insert(entry.segment_id(), 2);
        directory.maintain(XmaxMaintenance::Idle(&idle));
        let latest = directory.reader();
        assert_eq!(latest.pending().count(), 0);
        assert!(latest.committed_rows().map(|e| e.ctid).eq([1, 2]));
        Ok(())
    }

    #[pg_test]
    unsafe fn directory_aborted_child() -> spi::Result<()> {
        Spi::run(
            "CREATE TABLE mvcc_child (id bigint PRIMARY KEY, body text) USING heap;
             CREATE INDEX mvcc_child_idx ON mvcc_child USING paradedb (id, body);
             DO $$
             DECLARE child bigint;
             BEGIN
               BEGIN
                 INSERT INTO mvcc_child(id) VALUES (1) RETURNING xmin::text::bigint INTO child;
                 RAISE EXCEPTION 'rollback';
               EXCEPTION WHEN raise_exception THEN
                 INSERT INTO mvcc_child(id) VALUES (child);
               END;
             END $$",
        )?;
        let child = Spi::get_one::<i64>("SELECT id FROM mvcc_child")?.unwrap();
        let xid = pg_sys::FullTransactionId {
            value: full_xid(
                u32::try_from(child).unwrap().into(),
                pg_sys::ReadNextFullTransactionId().value,
            ),
        };
        assert_eq!(Outcome::lookup(xid.value), Outcome::Aborted);
        let oid = Spi::get_one::<pg_sys::Oid>("SELECT 'mvcc_child_idx'::regclass::oid")?.unwrap();
        let index = PgSearchRelation::with_lock(oid, pg_sys::RowExclusiveLock as _);
        let directory = XmaxDirectory::create(&index);
        directory.retire(1, xid, 0);
        let mut command = *pg_sys::GetActiveSnapshot();
        command.curcid = 1;
        assert!(
            Visibility::load(&index, &mut command)
                .unwrap()
                .is_visible(1, 0)
        );
        directory.maintain(XmaxMaintenance::Flush);
        assert_eq!(directory.reader().pending().count(), 0);
        Ok(())
    }
}
