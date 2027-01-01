//! Version 4 on disk. A manifest directly addresses each live block, even
//! across forks. No replay of a chain of intermediate manifests is required.
use super::{graph::*, *};
use anyhow::Context;
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use std::collections::HashMap;

const ROWS: usize = 1024;
const TARGET: usize = 4 << 20;
const MAX_RAW: usize = 32 << 20;
const MAX_PACKED: usize = 34 << 20;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq, Hash)]
enum Kind {
    Closed,
    Open,
    Lifts,
    Deferred,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct Block {
    kind: Kind,
    pack: String,
    offset: u64,
    size: usize,
    raw: usize,
    hash: String,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub(super) struct Index(Vec<Block>);

// Only populated after reading and checking the blocks. Closed nodes are
// immutable and node IDs are append-only until a collection invalidates Base.
#[derive(Clone, Debug, Default)]
pub(super) struct Base {
    sealed: Vec<bool>,
    index: Index,
}

impl Base {
    pub(super) fn invalidate_from(&mut self, earliest: usize) {
        if earliest < self.sealed.len() {
            *self = Self::default();
        }
    }
}

struct Writer<'a, F> {
    id: &'a str,
    write: F,
    offset: u64,
    index: Index,
    previous: HashMap<(Kind, String), Block>,
}

fn digest(kind: Kind, bytes: &[u8]) -> String {
    let mut sha = Sha256::new();
    sha.update(match kind {
        Kind::Closed => [1],
        Kind::Open => [2],
        Kind::Lifts => [3],
        Kind::Deferred => [4],
    });
    sha.update(bytes);
    format!("{:x}", sha.finalize())
}

impl<F: FnMut(&[u8]) -> Result<()>> Writer<'_, F> {
    fn emit<T: Serialize>(&mut self, kind: Kind, rows: &[T]) -> Result<()> {
        if rows.is_empty() {
            return Ok(());
        }
        let bytes = bincode::serde::encode_to_vec(rows, bincode::config::standard())?;
        ensure!(bytes.len() <= MAX_RAW, "oversized frontier block");
        let hash = digest(kind, &bytes);
        if let Some(old) = self.previous.get(&(kind, hash.clone())) {
            self.index.0.push(old.clone());
            return Ok(());
        }
        let compressed = zstd::bulk::compress(&bytes, 1)?;
        ensure!(compressed.len() <= MAX_PACKED, "oversized compressed block");
        (self.write)(&compressed)?;
        self.index.0.push(Block {
            kind,
            pack: self.id.to_owned(),
            offset: self.offset,
            size: compressed.len(),
            raw: bytes.len(),
            hash,
        });
        self.offset += compressed.len() as u64;
        Ok(())
    }
}

impl Snapshot {
    /// Consume the in-memory graph and leave only its manifest for JSON.
    /// The caller must sync the new pack before publishing this snapshot.
    pub fn pack(mut self, id: &str, write: impl FnMut(&[u8]) -> Result<()>) -> Result<Self> {
        ensure!(
            self.version == 2 && self.blocks.is_none(),
            "expected a live frontier"
        );
        let mut writer = Writer {
            id,
            write,
            offset: 0,
            index: Index::default(),
            previous: HashMap::new(),
        };
        let base = std::mem::take(&mut self.base);
        self.nodes
            .par_iter_mut()
            .enumerate()
            .try_for_each(|(id, node)| {
                if base.sealed.get(id) == Some(&true) {
                    return Ok(());
                }
                compact::reduce(node)
            })?;
        for b in base.index.0 {
            if b.kind == Kind::Closed {
                writer.index.0.push(b);
            } else {
                writer.previous.insert((b.kind, b.hash.clone()), b);
            }
        }
        // Open blocks use fixed ID ranges. A closure cannot shift subsequent
        // ranges. New closed records are grouped separately across ranges.
        let mut closed = Vec::new();
        let mut charge = 0;
        for (page, group) in self.nodes.chunks(ROWS).enumerate() {
            let mut open = Vec::new();
            let mut open_charge = 0;
            for (slot, node) in group.iter().enumerate() {
                let key = page * ROWS + slot;
                if base.sealed.get(key) == Some(&true) {
                    ensure!(node.closed(), "sealed node reopened");
                    continue;
                }
                let (kind, rows, used) = if node.closed() {
                    (Kind::Closed, &mut closed, &mut charge)
                } else {
                    (Kind::Open, &mut open, &mut open_charge)
                };
                if rows.len() == ROWS || *used + node.bytes() > TARGET {
                    writer.emit(kind, rows)?;
                    rows.clear();
                    *used = 0;
                }
                rows.push((key, node));
                *used += node.bytes();
            }
            writer.emit(Kind::Open, &open)?;
        }
        writer.emit(Kind::Closed, &closed)?;
        for chunk in self.lifts.make_contiguous().chunks(ROWS) {
            writer.emit(Kind::Lifts, chunk)?;
        }
        // Old snapshots can be interrupted again before the scheduler
        // has converted their deferred witness references into lift jobs.
        for chunk in self.deferred.make_contiguous().chunks(ROWS) {
            writer.emit(Kind::Deferred, chunk)?;
        }
        self.deferred = Default::default();
        self.nodes = Vec::new();
        self.lifts = Default::default();
        self.version = 4;
        self.blocks = Some(writer.index);
        Ok(self)
    }

    /// Legacy snapshots have inline nodes. For new manifests, restore the
    /// exact node IDs and FIFO before the usual graph validation and upgrade.
    pub fn unpack(
        &mut self,
        limit: usize,
        mut read: impl FnMut(&str, u64, usize) -> Result<Vec<u8>>,
    ) -> Result<()> {
        if !matches!(self.version, 3 | 4) {
            ensure!(self.blocks.is_none(), "unexpected block index");
            return Ok(());
        }
        let index = self.blocks.take().context("missing frontier block index")?;
        ensure!(
            self.nodes.is_empty() && self.lifts.is_empty() && self.deferred.is_empty(),
            "mixed inline and packed frontier"
        );
        let count = self
            .metrics
            .open
            .checked_add(self.metrics.closed)
            .context("invalid node count")?;
        ensure!(
            self.metrics.bytes <= limit as u64 && count > 0 && count <= self.metrics.bytes / 1024,
            "invalid frontier block budget"
        );
        let raw_limit = self.metrics.bytes.saturating_mul(2);
        let mut raw = 0u64;
        let node_blocks = index
            .0
            .iter()
            .filter(|b| matches!(b.kind, Kind::Open | Kind::Closed))
            .count();
        ensure!(
            count.div_ceil(ROWS as u64) <= node_blocks as u64,
            "missing frontier blocks"
        );
        for b in &index.0 {
            raw = raw.saturating_add(b.raw as u64);
            ensure!(
                raw <= raw_limit
                    && (1..=MAX_RAW).contains(&b.raw)
                    && (1..=MAX_PACKED).contains(&b.size)
                    && b.pack.len() == 32
                    && b.pack.bytes().all(|c| c.is_ascii_hexdigit())
                    && b.offset.checked_add(b.size as u64).is_some(),
                "invalid frontier block reference"
            );
        }
        let mut nodes = vec![None; usize::try_from(count)?];
        let mut sealed = vec![false; nodes.len()];
        for b in &index.0 {
            let compressed = read(&b.pack, b.offset, b.size)?;
            let bytes = zstd::bulk::decompress(&compressed, b.raw)?;
            ensure!(
                bytes.len() == b.raw && digest(b.kind, &bytes) == b.hash,
                "frontier block digest mismatch"
            );
            match b.kind {
                Kind::Open | Kind::Closed => {
                    for (id, node) in decode::<(usize, Node)>(&bytes)? {
                        ensure!(
                            id < nodes.len()
                                && nodes[id].is_none()
                                && node.closed() == (b.kind == Kind::Closed),
                            "invalid or duplicate frontier node"
                        );
                        sealed[id] = node.closed();
                        nodes[id] = Some(node);
                    }
                }
                Kind::Lifts => self.lifts.extend(decode::<LiftJob>(&bytes)?),
                Kind::Deferred => self.deferred.extend(decode::<(Id, Edge)>(&bytes)?),
            }
        }
        self.nodes = nodes
            .into_iter()
            .collect::<Option<_>>()
            .context("missing frontier node")?;
        // Old packs retained full traces. Migrate those records once.
        if self.version == 4 {
            self.base = Base { sealed, index };
        }
        self.version = 2;
        Ok(())
    }
}

fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<Vec<T>> {
    let (rows, used): (Vec<T>, _) = bincode::serde::decode_from_slice(
        bytes,
        bincode::config::standard().with_limit::<MAX_RAW>(),
    )?;
    ensure!(
        (1..=ROWS).contains(&rows.len()) && used == bytes.len(),
        "invalid frontier block length"
    );
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    const A: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const B: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const LIMIT: usize = 1 << 20;
    fn fixture() -> Snapshot {
        let mut t = TensorF2::zero([2; 3]);
        t.add([1; 3]);
        let mut s = Snapshot::new(t.clone(), 1);
        s.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 4,
        };
        for x in [1, 3] {
            let mut child = Node::new(geometry::child(&t, 0, x).0, 0);
            let edge = Edge {
                axis: 0,
                x,
                to: s.nodes.len(),
            };
            if x == 1 {
                child.phase = Phase::Witness(vec![], Origin::Device);
                for slot in [Some(LiftSlot::Primary), None] {
                    s.lifts.push_back(LiftJob {
                        parent: 0,
                        edge,
                        terms: vec![],
                        offset: 0,
                        origin: Origin::Device,
                        slot,
                    });
                }
            } else {
                child.phase =
                    Phase::Refuted(Recipe::local(&child.tensor, 0, &Step::Flat(0)).unwrap());
            }
            s.nodes.push(child);
            s.nodes[0].insert_edge(edge);
        }
        s.metrics.closed = 2;
        s.metrics.exclusions = 1;
        s.metrics.max_depth = 1;
        s.metrics.bytes = (s.nodes.iter().map(Node::bytes).sum::<usize>()
            + s.lifts.iter().map(LiftJob::bytes).sum::<usize>()) as u64;
        s
    }

    fn save(s: Snapshot, id: &str) -> (Snapshot, Vec<u8>) {
        let mut pack = vec![];
        let manifest = s
            .pack(id, |block| {
                pack.extend_from_slice(block);
                Ok(())
            })
            .unwrap();
        assert!(manifest.nodes.is_empty() && manifest.lifts.is_empty());
        (manifest, pack)
    }

    #[test]
    fn old_json_migrates_with_identical_nodes_and_lift_slots() {
        let s = fixture();
        let mut legacy = serde_json::to_value(&s).unwrap();
        assert_eq!(legacy["version"], 2);
        legacy["lifts"][1].as_object_mut().unwrap().remove("slot");
        let mut live: Snapshot = serde_json::from_value(legacy).unwrap();
        live.unpack(LIMIT, |_, _, _| unreachable!()).unwrap();
        let (manifest, a) = save(live, A);
        let mut restored: Snapshot =
            serde_json::from_slice(&serde_json::to_vec(&manifest).unwrap()).unwrap();
        restored
            .unpack(LIMIT, |_, off, n| Ok(a[off as usize..][..n].to_vec()))
            .unwrap();
        assert_eq!(
            serde_json::to_value(restored).unwrap(),
            serde_json::to_value(s).unwrap()
        );
    }

    #[test]
    fn closing_a_node_does_not_rewrite_later_open_ranges() {
        let mut s = Snapshot::new(TensorF2::zero([2; 3]), 1);
        s.nodes.resize(ROWS + 2, s.nodes[0].clone());
        s.metrics.open = s.nodes.len() as u64;
        s.metrics.bytes = s.nodes.iter().map(|n| n.bytes() as u64).sum();
        let (mut original, a) = save(s, A);
        original
            .unpack(4 * LIMIT, |_, off, n| Ok(a[off as usize..][..n].to_vec()))
            .unwrap();
        original.nodes[1].phase = Phase::Witness(vec![], Origin::Local);
        original.metrics.close(false);
        let (mut changed, b) = save(original, B);
        let blocks = &changed.blocks.as_ref().unwrap().0;
        assert_eq!(blocks.iter().filter(|x| x.pack == A).count(), 1);
        changed
            .unpack(4 * LIMIT, |id, off, n| {
                let pack = if id == A { &a } else { &b };
                Ok(pack[off as usize..][..n].to_vec())
            })
            .unwrap();
        assert!(changed.nodes[1].closed());
        assert!(!changed.nodes[ROWS].closed());
    }

    #[test]
    fn delta_reuses_sealed_evidence_and_unmodified_queues_across_forks() {
        let s = fixture();
        let t = s.nodes[0].tensor.clone();
        let (original, a) = save(s, A);
        let mut fork = original.clone();
        fork.unpack(LIMIT, |id, off, n| {
            assert_eq!(id, A);
            Ok(a[off as usize..][..n].to_vec())
        })
        .unwrap();
        assert_eq!(fork.validate(&t, 1, LIMIT).unwrap(), 1);
        assert!(save(fork.clone(), B).1.is_empty());
        fork.nodes[0].revision += 1;
        let (mut child, b) = save(fork, B);
        assert!(!b.is_empty() && b.len() < a.len());
        for block in &child.blocks.as_ref().unwrap().0 {
            assert_eq!(block.pack, if block.kind == Kind::Open { B } else { A });
        }
        child
            .unpack(LIMIT, |id, off, n| {
                let pack = if id == A { &a } else { &b };
                Ok(pack[off as usize..][..n].to_vec())
            })
            .unwrap();
        assert_eq!(child.nodes[0].revision, 1);
        assert_eq!(child.lifts[0].slot, Some(LiftSlot::Primary));
        assert_eq!(child.lifts[1].slot, None);
        assert_eq!(child.validate(&t, 1, LIMIT).unwrap(), 1);
        assert!(
            sudriter_cert::verify(&child.nodes[2].tensor, 0, &child.evidence(2).unwrap()).is_ok()
        );
        assert_eq!(original.blocks.unwrap().0.len(), 3);
    }

    #[test]
    fn reject_invalid_packs_before_using_any_saved_branch() {
        let (mut s, a) = save(fixture(), A);
        assert!(s.clone().unpack(1, |_, _, _| unreachable!()).is_err());
        assert!(
            s.clone()
                .unpack(LIMIT, |_, _, _| anyhow::bail!("missing"))
                .is_err()
        );
        let load = |_: &str, off: u64, n: usize| Ok(a[off as usize..][..n].to_vec());
        let mut bad = s.clone();
        bad.blocks.as_mut().unwrap().0[0].hash.clear();
        assert!(bad.unpack(LIMIT, load).is_err());
        let mut bad = s.clone();
        bad.blocks.as_mut().unwrap().0[0].pack = "../invalid".into();
        assert!(bad.unpack(LIMIT, |_, _, _| unreachable!()).is_err());
        let blocks = &mut s.blocks.as_mut().unwrap().0;
        blocks.push(blocks[0].clone());
        assert!(s.unpack(LIMIT, load).is_err());
    }
}
