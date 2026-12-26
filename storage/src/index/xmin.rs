// Copyright (c) 2023-2026 ParadeDB, Inc.
// SPDX-License-Identifier: AGPL-3.0-or-later

//! An immutable column of committed insertion XIDs, in final document order.

use crate::api::{CTID_FIELD_NAME, HashMap, HashSet};
use crate::index::mvcc::MVCCDirectory;
use crate::postgres::heap::HeapFetchState;
use crate::postgres::storage::block::{SegmentMetaEntryImmutable, XMIN_EXT};
use crate::postgres::storage::buffer::BorrowedBuffer;
use crate::postgres::storage::xmax_directory::{XmaxDirectory, committed_xid};
use crate::postgres::utils::u64_to_item_pointer;
use itertools::kmerge as merge_sorted;
use pgrx::pg_sys::{self, HTSV_Result};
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

#[derive(Clone, Debug)]
pub struct XminReader(Column<u64>);

impl XminReader {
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

    pub fn max_xmin(&self) -> u64 {
        self.0.max_value()
    }
}

/// A build is certified as a whole per segment. Concurrent builds still need validation.
pub(super) fn prepare_build(
    directory: &MVCCDirectory,
    meta: &IndexMeta,
    previous: &IndexMeta,
) -> tantivy::Result<bool> {
    let index = directory.indexrel();
    if !index.is_create_index() || meta.segments.is_empty() {
        return Ok(false);
    }
    let Some(xmax) = XmaxDirectory::open(index) else {
        return Ok(false);
    };
    let old: HashSet<_> = previous.segments.iter().map(SegmentMeta::id).collect();
    let files = ManagedDirectory::wrap(Box::new(directory.clone()))?;
    let heap = HeapFetchState::new(&index.heap_relation().expect("an index has a heap relation"));
    for segment in meta.segments.iter().filter(|s| !old.contains(&s.id())) {
        let mut xmins = Vec::with_capacity(segment.max_doc() as usize);
        let mut retired = Vec::new();
        for (doc, ctid) in ctids(&files, segment)?.values.iter().enumerate() {
            if doc.is_multiple_of(CANCEL_INTERVAL as usize) && directory.wants_cancel() {
                return Err(TantivyError::Cancelled);
            }
            let Some(Insertion { xmin, xmax }) = certify_root(&heap, ctid) else {
                break;
            };
            xmins.push(xmin);
            if let Some(xmax) = xmax {
                retired.push((ctid, xmax));
            }
        }
        if xmins.len() == segment.max_doc() as usize {
            xmax.retire_committed(&retired);
            write_xmins(&files, segment, &xmins)?;
        }
    }
    Ok(unsafe { !(*index.rd_index).indisready })
}

fn ctids(files: &ManagedDirectory, segment: &SegmentMeta) -> tantivy::Result<Column<u64>> {
    let uuid = segment.id().uuid_string();
    let fast = SegmentMetaEntryImmutable::path(&uuid, SegmentComponent::FastFields);
    let fast = ColumnarReader::open(files.open_read(&fast)?)?;
    let handles = fast.read_columns(CTID_FIELD_NAME)?;
    if let [handle] = handles.as_slice()
        && let DynamicColumn::U64(ctids) = handle.open()?
        && ctids.num_docs() == segment.max_doc()
        && ctids.get_cardinality() == Cardinality::Full
    {
        return Ok(ctids);
    }
    Err(TantivyError::SystemError(format!(
        "invalid CTID column for {uuid}"
    )))
}

/// Reuse certified insertions in CTID order. Deleted slots must never supply the XID
/// for a new document that reuses the same heap address.
fn certified_input(
    files: &ManagedDirectory,
    segment: &SegmentMeta,
) -> tantivy::Result<impl Iterator<Item = (u64, u64)> + use<>> {
    let uuid = segment.id().uuid_string();
    let path = |part| SegmentMetaEntryImmutable::path(&uuid, part);
    let ctids = ctids(files, segment)?;
    let xmins = XminReader::read(files.open_read(&path(component()))?, segment.max_doc())?;
    let alive = if segment.num_deleted_docs() == 0 {
        None
    } else {
        let file = files.open_read(&path(SegmentComponent::Delete))?;
        Some(AliveBitSet::open(file.read_bytes()?))
    };
    Ok((0..segment.max_doc())
        .filter(move |&doc| alive.as_ref().is_none_or(|bits| bits.is_alive(doc)))
        .map(move |doc| (ctids.values.get_val(doc), xmins.get(doc))))
}

fn write_xmins(
    files: &ManagedDirectory,
    segment: &SegmentMeta,
    xmins: &[u64],
) -> tantivy::Result<()> {
    assert_eq!(segment.max_doc() as usize, xmins.len());
    let mut output = files.open_write(&segment.relative_path(component()))?;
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

#[derive(Default)]
struct MergeInputs {
    segments: Vec<Segment>,
    masks: Vec<Option<AliveBitSet>>,
}

impl MergeInputs {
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

/// Split immutable inputs before writing either output. Only a certified output gets an
/// xmin column, so an unresolved insert cannot be offloaded or appear in both segments.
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
    let mut green = MergeInputs::default();
    let mut red = MergeInputs::default();
    let files = index.directory();
    let mut columns: Vec<Box<dyn Iterator<Item = (u64, u64)>>> = Vec::new();
    let mut heap = None;
    let mut retired = Vec::new();
    let mut discarded = 0u64;
    for meta in &previous.segments {
        if meta.num_docs() == 0 {
            continue;
        }
        let segment = index.segment(meta.clone());
        if directory.has_xmin(&meta.id()) {
            columns.push(Box::new(certified_input(files, meta)?));
            green.add(&segment, None)?;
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
        let reader = SegmentReader::open(&segment)?;
        let ctids = ctids(files, meta)?;
        let mut committed = BitSet::with_max_value(meta.max_doc());
        let mut unresolved = BitSet::with_max_value(meta.max_doc());
        let mut certified = Vec::new();
        for doc in reader.doc_ids_alive() {
            if doc.is_multiple_of(CANCEL_INTERVAL) && directory.wants_cancel() {
                return Err(TantivyError::Cancelled);
            }
            let ctid = ctids.values.get_val(doc);
            match certify_root(fetch, ctid) {
                Some(Insertion { xmin: DEAD, .. }) => discarded += 1,
                Some(Insertion { xmin, xmax }) => {
                    committed.insert(doc);
                    certified.push((ctid, xmin));
                    if let Some(xmax) = xmax {
                        retired.push((ctid, xmax));
                    }
                }
                None => {
                    unresolved.insert(doc);
                }
            }
        }
        columns.push(Box::new(certified.into_iter()));
        green.add(&segment, Some(committed))?;
        red.add(&segment, Some(unresolved))?;
    }
    drop(heap);

    // A long transaction can leave the same pair eligible on every sweep.
    if red.segments.len() == 1
        && green.segments.len() == 1
        && directory.has_xmin(&green.segments[0].id())
        && discarded == 0
        && ids.len() == 2
    {
        return Ok(false);
    }
    let mut next = IndexMeta {
        segments: Vec::new(),
        ..previous.clone()
    };
    if let Some(segment) = green.write(index, progress)? {
        let mut xmins = Vec::with_capacity(segment.max_doc() as usize);
        let output = ctids(files, &segment)?;
        if index
            .settings()
            .sort_by_field
            .as_ref()
            .is_some_and(|sort| sort.field == CTID_FIELD_NAME && sort.order == Order::Asc)
        {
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
        write_xmins(files, &segment, &xmins)?;
        next.segments.push(segment);
    }
    next.segments.extend(red.write(index, progress)?);
    let count = |meta: &IndexMeta| {
        meta.segments
            .iter()
            .map(|s| u64::from(s.num_docs()))
            .sum::<u64>()
    };
    assert_eq!(count(&next) + discarded, count(&previous));
    xmax.retire_committed(&retired);
    files.save_metas(&next, &previous, &mut ())?;
    Ok(true)
}

struct Insertion {
    xmin: u64,
    xmax: Option<u64>,
}

/// The root supplies the insertion, the last committed HOT member supplies any deletion.
/// PostgreSQL follows redirects and checks the chain links for us. A pruned root was
/// already globally removable, so every remaining snapshot sees the original insertion.
fn certify_root(fetch: &HeapFetchState, ctid: u64) -> Option<Insertion> {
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
                    return Some(Insertion {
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
                return Some(Insertion { xmin, xmax: None });
            }
            if u32::from((*header).t_infomask2) & pg_sys::HEAP_HOT_UPDATED == 0 {
                return Some(Insertion {
                    xmin,
                    xmax: Some(committed_xid(xmax)?),
                });
            }
            inserted = Some(xmin);
        }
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
            "CREATE TABLE red_flush (id bigint, body text) USING paradedb_heap;
             CREATE INDEX red_flush_idx ON red_flush USING paradedb (id, body)
                 WITH (mutable_segment_rows=5, layer_sizes='0', background_layer_sizes='0');
             INSERT INTO red_flush SELECT g, 'apple' FROM generate_series(1,5) g;
             INSERT INTO red_flush SELECT g, 'pear' FROM generate_series(6,10) g;",
        )
        .unwrap();
        let oid = Spi::get_one("SELECT 'red_flush_idx'::regclass::oid")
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
            Spi::get_one::<i64>("SELECT count(*) FROM red_flush WHERE body ||| 'apple'").unwrap(),
            Some(5)
        );
    }
}
