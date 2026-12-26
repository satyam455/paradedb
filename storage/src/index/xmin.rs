// Copyright (c) 2023-2026 ParadeDB, Inc.
// SPDX-License-Identifier: AGPL-3.0-or-later

//! A query can check a segment's visibility in the index or ask PostgreSQL to
//! check the heap. The difference is whether the segment has a `.xmin` file.
//!
//! We write this file once we know which inserts committed. It stores one 64-bit
//! transaction ID per document, in document order, using Tantivy's fast field
//! compression. An older snapshot can still miss a committed insert, so the query
//! checks the ID against its snapshot. Zero means every snapshot can see the
//! insert. `DEAD` marks a document that no snapshot can see.
//!
//! Without this file, queries check the heap. A later merge can separate committed
//! inserts from writes that are still in progress.

use crate::api::{CTID_FIELD_NAME, HashMap, HashSet};
use crate::index::mvcc::MVCCDirectory;
use crate::postgres::heap::HeapFetchState;
use crate::postgres::storage::block::{SegmentMetaEntryImmutable, XMIN_EXT};
use crate::postgres::storage::buffer::BorrowedBuffer;
use crate::postgres::storage::xmax_directory::{XmaxDirectory, committed_xid};
use crate::postgres::utils::{item_pointer_to_u64, u64_to_item_pointer};
use itertools::kmerge as merge_sorted;
use pgrx::pg_sys::{self, HTSV_Result, TransactionId};
use tantivy::columnar::column_index::SerializableColumnIndex;
use tantivy::columnar::{
    Cardinality, CodecType, Column, ColumnarReader, DynamicColumn, Version, open_column_u64,
    serialize_column_mappable_to_u64,
};
use tantivy::directory::error::OpenReadError;
use tantivy::directory::{FileSlice, ManagedDirectory, OwnedBytes, TerminatingWrite};
use tantivy::fastfield::{AliveBitSet, write_alive_bitset};
use tantivy::index::{SegmentComponent, SegmentId, SegmentReader};
use tantivy::indexer::merger::IndexMerger;
use tantivy::{
    BitSet, Directory, DocId, Index, IndexMeta, MergePhase, Order, Segment, SegmentMeta,
    TantivyError,
};

const COLUMN_VERSION: Version = Version::V2;
const CANCEL_INTERVAL: u32 = 8192;
pub const DEAD: u64 = u64::MAX;

fn component() -> SegmentComponent {
    SegmentComponent::Custom(XMIN_EXT.to_string())
}

/// Reads insertion IDs by Tantivy document ID.
#[derive(Clone, Debug)]
pub struct XminReader(Column<u64>);

impl XminReader {
    /// A missing file means the segment still needs heap checks.
    pub fn open(segment: &SegmentReader) -> anyhow::Result<Option<Self>> {
        let file = match segment.open_read(component()) {
            Ok(file) => file,
            Err(OpenReadError::FileDoesNotExist(_)) => return Ok(None),
            Err(error) => return Err(error.into()),
        };
        Ok(Some(Self::read(file, segment.max_doc())?))
    }

    fn read(file: FileSlice, max_doc: u32) -> tantivy::Result<Self> {
        let column = open_column_u64(file, COLUMN_VERSION)?;
        if column.get_cardinality() != Cardinality::Full || column.num_docs() != max_doc {
            return Err(TantivyError::SystemError(
                "invalid insertion visibility column".into(),
            ));
        }
        Ok(Self(column))
    }

    pub fn get(&self, doc: DocId) -> u64 {
        self.0.values.get_val(doc)
    }

    /// If the largest ID is old enough, a query can skip all insert checks for this segment.
    pub fn max_xmin(&self) -> u64 {
        self.0.max_value()
    }
}

/// The lifetime of one indexed row, even if HOT updates gave it several heap tuples.
struct Insertion {
    xmin: u64,
    xmax: Option<u64>,
}

impl Insertion {
    /// Follow the HOT chain from its original insert to the final delete, if any.
    /// If PostgreSQL already pruned the root, every snapshot can see the original
    /// insert. Return None if a transaction is still unresolved.
    fn certify_root(fetch: &HeapFetchState, ctid: u64) -> Option<Self> {
        let mut tid = pg_sys::ItemPointerData::default();
        u64_to_item_pointer(ctid, &mut tid);
        let root = tid.ip_posid;
        let mut call_again = false;
        let mut inserted = None;
        unsafe {
            loop {
                let mut all_dead = false;
                if !fetch.fetch_tuple(
                    &mut tid,
                    &raw mut pg_sys::SnapshotAnyData,
                    &mut call_again,
                    &mut all_dead,
                ) {
                    return (all_dead && inserted.is_none()).then_some(Insertion {
                        xmin: DEAD,
                        xmax: Some(0),
                    });
                }
                let slot = fetch.buffer_heap_slot();
                let buffer = (*slot).buffer;
                let _lock = BorrowedBuffer::from_pg(buffer);
                let tuple = (*slot).base.tuple;
                let mut xmax = pg_sys::InvalidTransactionId;
                let status = pg_sys::HeapTupleSatisfiesVacuumHorizon(tuple, buffer, &mut xmax);
                match status {
                    HTSV_Result::HEAPTUPLE_DEAD => {
                        return Some(Self {
                            xmin: DEAD,
                            xmax: Some(0),
                        });
                    }
                    HTSV_Result::HEAPTUPLE_LIVE | HTSV_Result::HEAPTUPLE_RECENTLY_DEAD => {}
                    _ => return None,
                }
                let header = (*tuple).t_data;
                let xmin = match inserted {
                    Some(xmin) => xmin,
                    None if tid.ip_posid != root
                        || u32::from((*header).t_infomask) & pg_sys::HEAP_XMIN_FROZEN
                            == pg_sys::HEAP_XMIN_FROZEN =>
                    {
                        0
                    }
                    None => committed_xid((*header).t_choice.t_heap.t_xmin)?,
                };
                if status == HTSV_Result::HEAPTUPLE_LIVE {
                    return Some(Self { xmin, xmax: None });
                }
                if u32::from((*header).t_infomask2) & pg_sys::HEAP_HOT_UPDATED == 0 {
                    return Some(Self {
                        xmin,
                        xmax: Some(committed_xid(xmax)?),
                    });
                }
                inserted = Some(xmin);
            }
        }
    }
}

/// Keep the first confirmed xmin as the default for this build worker. It's often
/// zero for the whole table. Track exceptions by CTID because Tantivy can reorder rows.
pub struct BuildXmins {
    common: Option<u64>,
    last: Option<(TransactionId, u64)>,
    exceptions: HashMap<u64, Option<u64>>,
    limit: usize,
}

impl BuildXmins {
    pub(super) fn new(worker_bytes: usize) -> Self {
        // Bound the extra memory per worker, allowing for spare hash table capacity.
        const BUDGET_DIVISOR: usize = 32;
        const BYTES_PER_ENTRY: usize = 2 * size_of::<(u64, Option<u64>)>();
        Self {
            common: None,
            last: None,
            exceptions: HashMap::default(),
            limit: worker_bytes / BUDGET_DIVISOR / BYTES_PER_ENTRY,
        }
    }

    /// Only trust a live root whose insert PostgreSQL has confirmed. A HOT member
    /// can have a different xmin from the root named by the build callback.
    ///
    /// # Safety
    /// The ordinary, non-concurrent heap build scan must still pin this row's buffer.
    pub unsafe fn capture(&mut self, scan: &pg_sys::HeapScanDescData, ctid: u64, alive: bool) {
        if self.limit == 0 {
            return;
        }
        let tuple = &scan.rs_ctup;
        if !alive || item_pointer_to_u64(tuple.t_self) != ctid {
            return self.record(ctid, None);
        }

        // SAFETY: the scan pins this page. Copy both fields under the same lock.
        let (flags, xid) = unsafe {
            let _lock = BorrowedBuffer::from_pg(scan.rs_cbuf);
            let header = tuple.t_data;
            (
                u32::from((*header).t_infomask),
                (*header).t_choice.t_heap.t_xmin,
            )
        };
        let xmin = if flags & pg_sys::HEAP_XMIN_FROZEN == pg_sys::HEAP_XMIN_FROZEN {
            Some(0)
        } else if flags & pg_sys::HEAP_XMIN_COMMITTED == 0 {
            None
        } else if let Some((prev, value)) = self.last
            && prev == xid
        {
            // Rows in a bulk insert often share the same transaction.
            Some(value)
        } else {
            // SAFETY: the heap tuple's commit hint confirms this insert committed.
            let value = unsafe { committed_xid(xid) };
            self.last = value.map(|xmin| (xid, xmin));
            value
        };
        self.record(ctid, xmin);
    }

    /// A missing entry means the row has the common xmin. An explicit None means
    /// we still need the heap to tell us what happened.
    fn record(&mut self, ctid: u64, xmin: Option<u64>) {
        if self.limit == 0 {
            return;
        }
        if let Some(xid) = xmin
            && xid == *self.common.get_or_insert(xid)
        {
            return;
        }
        if self.exceptions.len() == self.limit {
            // Once we miss a row, absence from the map no longer means the common xmin.
            self.common = None;
            self.exceptions = HashMap::default();
            self.limit = 0;
            return;
        }
        self.exceptions.insert(ctid, xmin);
    }

    /// Missing commit hints, recently deleted rows and HOT chains need a heap check.
    fn lookup(&self, ctid: u64) -> Option<u64> {
        self.exceptions.get(&ctid).copied().unwrap_or(self.common)
    }
}

impl MVCCDirectory {
    /// Write the xmin column at build time if we can resolve every row. Concurrent
    /// builds still need validation before queries can use the index.
    pub(super) fn prepare_build(
        &self,
        meta: &IndexMeta,
        previous: &IndexMeta,
        captured: Option<&BuildXmins>,
    ) -> tantivy::Result<bool> {
        let index = self.indexrel();
        if !index.is_create_index() || meta.segments.is_empty() {
            return Ok(false);
        }
        let Some(xmax) = XmaxDirectory::open(index) else {
            return Ok(false);
        };
        let old: HashSet<_> = previous.segments.iter().map(SegmentMeta::id).collect();
        let files = ManagedDirectory::wrap(Box::new(self.clone()))?;
        let mut heap = None;
        let mut lookup = |ctid| {
            if let Some(xmin) = captured.and_then(|scan| scan.lookup(ctid)) {
                return Some(Insertion { xmin, xmax: None });
            }
            let fetch = heap.get_or_insert_with(|| {
                HeapFetchState::new(&index.heap_relation().expect("an index has a heap relation"))
            });
            Insertion::certify_root(fetch, ctid)
        };
        for segment in meta.segments.iter().filter(|s| !old.contains(&s.id())) {
            let output = SegmentXmins {
                files: &files,
                segment,
            };
            // When every row has the same xmin, document order doesn't matter.
            if let Some(xmin) = captured
                .filter(|scan| scan.exceptions.is_empty())
                .and_then(|scan| scan.common)
            {
                output.write(&vec![xmin; segment.max_doc() as usize])?;
            } else {
                output.write_build(&mut lookup, &xmax)?;
            }
        }
        Ok(unsafe { !(*index.rd_index).indisready })
    }
}

/// Pairs the CTID and insertion ID columns of a finished segment by document ID.
struct SegmentXmins<'a> {
    files: &'a ManagedDirectory,
    segment: &'a SegmentMeta,
}

impl SegmentXmins<'_> {
    /// One unresolved insert keeps the whole segment on heap visibility checks.
    fn write_build(
        &self,
        mut lookup: impl FnMut(u64) -> Option<Insertion>,
        xmax: &XmaxDirectory<'_>,
    ) -> tantivy::Result<()> {
        let mut xmins = Vec::with_capacity(self.segment.max_doc() as usize);
        let mut retired = Vec::new();
        for (doc, ctid) in self.ctids()?.values.iter().enumerate() {
            if doc.is_multiple_of(CANCEL_INTERVAL as usize) && self.files.wants_cancel() {
                return Err(TantivyError::Cancelled);
            }
            let Some(insertion) = lookup(ctid) else {
                return Ok(());
            };
            xmins.push(insertion.xmin);
            if let Some(xid) = insertion.xmax {
                retired.push((ctid, xid));
            }
        }
        xmax.retire_committed(&retired);
        self.write(&xmins)
    }

    /// A merge can change document IDs. Match the new documents to their inserts by CTID.
    fn write_merged(&self, columns: Vec<Insertions>, sorted: bool) -> tantivy::Result<()> {
        let mut xmins = Vec::with_capacity(self.segment.max_doc() as usize);
        let output = self.ctids()?;
        if sorted {
            let mut known = merge_sorted(columns);
            for ctid in output.values.iter() {
                let (id, xmin) = known.next().expect("missing merged xmin");
                assert_eq!(ctid, id, "merged CTID order changed");
                xmins.push(xmin);
            }
            assert!(known.next().is_none());
        } else {
            let known: HashMap<_, _> = columns.into_iter().flatten().collect();
            xmins.extend(output.values.iter().map(|ctid| known[&ctid]));
        }
        self.write(&xmins)
    }

    /// Reuse the existing xmin column. Skip deleted documents because a new row
    /// may have reused their CTID.
    fn certified_input(&self) -> tantivy::Result<Insertions> {
        let uuid = self.segment.id().uuid_string();
        let path = |part| SegmentMetaEntryImmutable::path(&uuid, part);
        let ctids = self.ctids()?;
        let xmins = XminReader::read(
            self.files.open_read(&path(component()))?,
            self.segment.max_doc(),
        )?;
        let alive = if self.segment.num_deleted_docs() == 0 {
            None
        } else {
            let file = self.files.open_read(&path(SegmentComponent::Delete))?;
            Some(AliveBitSet::open(file.read_bytes()?))
        };
        Ok(Box::new(
            (0..self.segment.max_doc())
                .filter(move |&doc| alive.as_ref().is_none_or(|bits| bits.is_alive(doc)))
                .map(move |doc| (ctids.values.get_val(doc), xmins.get(doc))),
        ))
    }

    fn ctids(&self) -> tantivy::Result<Column<u64>> {
        let uuid = self.segment.id().uuid_string();
        let fast = SegmentMetaEntryImmutable::path(&uuid, SegmentComponent::FastFields);
        let fast = ColumnarReader::open(self.files.open_read(&fast)?)?;
        let handles = fast.read_columns(CTID_FIELD_NAME)?;
        if let [handle] = handles.as_slice()
            && let DynamicColumn::U64(ctids) = handle.open()?
            && ctids.num_docs() == self.segment.max_doc()
            && ctids.get_cardinality() == Cardinality::Full
        {
            return Ok(ctids);
        }
        Err(TantivyError::SystemError(format!(
            "invalid CTID column for {uuid}"
        )))
    }

    fn write(&self, xmins: &[u64]) -> tantivy::Result<()> {
        assert_eq!(self.segment.max_doc() as usize, xmins.len());
        let mut output = self
            .files
            .open_write(&self.segment.relative_path(component()))?;
        serialize_column_mappable_to_u64(
            SerializableColumnIndex::Full,
            &xmins,
            &[CodecType::Bitpacked, CodecType::BlockwiseLinearV2],
            &mut output,
            COLUMN_VERSION,
        )?;
        output.terminate()?;
        Ok(())
    }
}

/// The input segments and documents Tantivy should copy into one output segment.
#[derive(Default)]
struct MergeInputs {
    segments: Vec<Segment>,
    masks: Vec<Option<AliveBitSet>>,
}

impl MergeInputs {
    /// Only build a mask when the output needs some of the segment's live documents.
    fn add(&mut self, segment: &Segment, docs: Option<BitSet>) -> tantivy::Result<()> {
        let mask = match docs {
            Some(docs) if docs.len() == 0 => return Ok(()),
            Some(docs) if docs.len() != segment.meta().num_docs() as usize => {
                let mut bytes = Vec::new();
                write_alive_bitset(&docs, &mut bytes)?;
                Some(AliveBitSet::open(OwnedBytes::new(bytes)))
            }
            _ => None,
        };
        self.segments.push(segment.clone());
        self.masks.push(mask);
        Ok(())
    }

    fn write(
        self,
        index: &Index,
        progress: &mut dyn FnMut(MergePhase<'_>),
    ) -> tantivy::Result<Option<SegmentMeta>> {
        if self.segments.is_empty() {
            return Ok(None);
        }
        let output = index.new_segment();
        let directory = index.directory().clone();
        let merger = IndexMerger::open_with_custom_alive_set(
            index.schema(),
            index.settings().clone(),
            &self.segments,
            self.masks,
            Box::new(move || directory.wants_cancel()),
            true,
        )?;
        let count = merger.write_with_progress(&output, None, progress)?;
        Ok(Some(index.new_segment_meta(output.id(), count)))
    }
}

type Insertions = Box<dyn Iterator<Item = (u64, u64)>>;

/// A merge can produce two immutable segments. Queries check committed inserts
/// against the snapshot in the index. Only unresolved inserts need a heap lookup.
#[derive(Default)]
pub(super) struct XminMerge {
    index_checked: MergeInputs,
    heap_checked: MergeInputs,
    columns: Vec<Insertions>,
    retired: Vec<(u64, u64)>,
    discarded: u64,
}

impl XminMerge {
    /// Publish both outputs together so a document can never appear in both.
    pub(super) fn promote(
        xmax: XmaxDirectory,
        directory: &MVCCDirectory,
        index: &Index,
        ids: &[SegmentId],
        progress: &mut dyn FnMut(MergePhase<'_>),
    ) -> tantivy::Result<bool> {
        let mut previous = index.load_metas()?;
        let selected: HashSet<_> = ids.iter().copied().collect();
        previous.segments.retain(|s| selected.contains(&s.id()));
        assert_eq!(previous.segments.len(), ids.len(), "missing merge input");
        let mut merge = Self::default();
        let mut heap = None;
        let files = index.directory();
        for meta in &previous.segments {
            if meta.num_docs() == 0 {
                continue;
            }
            let segment = index.segment(meta.clone());
            if directory.has_xmin(&meta.id()) {
                merge.columns.push(
                    SegmentXmins {
                        files,
                        segment: meta,
                    }
                    .certified_input()?,
                );
                merge.index_checked.add(&segment, None)?;
                continue;
            }
            let fetch = heap.get_or_insert_with(|| {
                HeapFetchState::new(
                    &directory
                        .indexrel()
                        .heap_relation()
                        .expect("an index has a heap relation"),
                )
            });
            merge.split(&segment, fetch)?;
        }
        drop(heap);

        // Avoid rewriting the same pair on every sweep while one transaction stays open.
        if merge.heap_checked.segments.len() == 1
            && merge.index_checked.segments.len() == 1
            && directory.has_xmin(&merge.index_checked.segments[0].id())
            && merge.discarded == 0
            && ids.len() == 2
        {
            return Ok(false);
        }
        let mut next = IndexMeta {
            segments: Vec::new(),
            ..previous.clone()
        };
        if let Some(segment) = merge.index_checked.write(index, progress)? {
            let sorted = index
                .settings()
                .sort_by_field
                .as_ref()
                .is_some_and(|sort| sort.field == CTID_FIELD_NAME && sort.order == Order::Asc);
            SegmentXmins {
                files,
                segment: &segment,
            }
            .write_merged(merge.columns, sorted)?;
            next.segments.push(segment);
        }
        next.segments
            .extend(merge.heap_checked.write(index, progress)?);
        let count = |meta: &IndexMeta| {
            meta.segments
                .iter()
                .map(|s| u64::from(s.num_docs()))
                .sum::<u64>()
        };
        assert_eq!(count(&next) + merge.discarded, count(&previous));
        xmax.retire_committed(&merge.retired);
        files.save_metas(&next, &previous, &mut ())?;
        Ok(true)
    }

    /// Check the heap once per live document to decide which output it belongs in.
    fn split(&mut self, segment: &Segment, fetch: &HeapFetchState) -> tantivy::Result<()> {
        let files = segment.index().directory();
        let meta = segment.meta();
        let reader = SegmentReader::open(segment)?;
        let ctids = SegmentXmins {
            files,
            segment: meta,
        }
        .ctids()?;
        let mut committed = BitSet::with_max_value(meta.max_doc());
        let mut unresolved = BitSet::with_max_value(meta.max_doc());
        let mut certified = Vec::new();
        for doc in reader.doc_ids_alive() {
            if doc.is_multiple_of(CANCEL_INTERVAL) && files.wants_cancel() {
                return Err(TantivyError::Cancelled);
            }
            let ctid = ctids.values.get_val(doc);
            match Insertion::certify_root(fetch, ctid) {
                Some(Insertion { xmin: DEAD, .. }) => self.discarded += 1,
                Some(Insertion { xmin, xmax }) => {
                    committed.insert(doc);
                    certified.push((ctid, xmin));
                    if let Some(xmax) = xmax {
                        self.retired.push((ctid, xmax));
                    }
                }
                None => {
                    unresolved.insert(doc);
                }
            }
        }
        self.columns.push(Box::new(certified.into_iter()));
        self.index_checked.add(segment, Some(committed))?;
        self.heap_checked.add(segment, Some(unresolved))
    }
}

#[cfg(test)]
mod build_tests {
    use super::BuildXmins;

    #[test]
    fn build_preserves_exceptions_when_tantivy_reorders_documents() {
        let mut scan = BuildXmins::new(usize::MAX);
        scan.record(1, None);
        scan.record(2, Some(0));
        scan.record(3, Some(42));
        scan.record(4, Some(0));
        assert_eq!(scan.exceptions.len(), 2);
        assert_eq!(
            [3, 1, 4, 2].map(|ctid| scan.lookup(ctid)),
            [Some(42), None, Some(0), Some(0)]
        );
    }

    #[test]
    fn overflow_requires_heap_checks_for_the_rest_of_the_build() {
        let mut scan = BuildXmins {
            limit: 1,
            ..BuildXmins::new(0)
        };
        scan.record(1, Some(42));
        scan.record(2, Some(43));
        scan.record(3, None);
        scan.record(4, Some(42));
        assert!((1..=4).all(|ctid| scan.lookup(ctid).is_none()));
    }
}

#[cfg(any(test, feature = "pg_test"))]
#[pgrx::pg_schema]
mod tests {
    use super::*;
    use crate::index::mvcc::MvccSatisfies;
    use crate::index::writer::index::{Mergeable, SearchIndexMerger};
    use crate::postgres::rel::PgSearchRelation;
    use pgrx::{Spi, pg_test};

    #[pg_test]
    fn mutable_flush_stays_immutable_and_heap_checked() {
        Spi::run(
            "CREATE TABLE heap_checked_flush (id bigint, body text) USING paradedb_heap;
             CREATE INDEX heap_checked_flush_idx ON heap_checked_flush USING paradedb (id, body)
                 WITH (mutable_segment_rows=5, layer_sizes='0', background_layer_sizes='0');
             INSERT INTO heap_checked_flush SELECT g, 'apple' FROM generate_series(1,5) g;
             INSERT INTO heap_checked_flush SELECT g, 'pear' FROM generate_series(6,10) g;",
        )
        .unwrap();
        let oid = Spi::get_one("SELECT 'heap_checked_flush_idx'::regclass::oid")
            .unwrap()
            .unwrap();
        let index = PgSearchRelation::open(oid);
        if XmaxDirectory::open(&index).is_none() {
            XmaxDirectory::create(&index);
        }
        let mut merger = SearchIndexMerger::open(&index, MvccSatisfies::Mergeable).unwrap();
        let ids = merger
            .searchable_segment_ids()
            .unwrap()
            .into_iter()
            .collect::<Vec<_>>();
        assert!(!ids.is_empty());
        assert!(merger.merge_segments(&ids).unwrap());
        let directory = MvccSatisfies::Snapshot.directory(&index);
        let reader = Index::open(directory.clone()).unwrap();
        let metas = reader.searchable_segment_metas().unwrap();
        assert_eq!(metas.len(), 1);
        assert_eq!(metas[0].max_doc(), 10);
        assert!(!directory.is_mutable(&metas[0].id()));
        assert!(!directory.has_xmin(&metas[0].id()));
        assert_eq!(
            Spi::get_one::<i64>("SELECT count(*) FROM heap_checked_flush WHERE body ||| 'apple'")
                .unwrap(),
            Some(5)
        );
    }
}
