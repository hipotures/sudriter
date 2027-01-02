//! Version 4 node blocks and version 5 proof pages. A manifest directly addresses each live block, even
//! across forks. No replay of a chain of intermediate manifests is required.
use super::{graph::*, *};
use anyhow::Context;
mod pages;
pub(super) use pages::{Batch, Pages};
use sha2::{Digest, Sha256};
use std::{
    collections::HashMap,
    fs::File,
    io::{BufReader, Read, Seek, SeekFrom},
    path::Path,
};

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
    Proof,
}

fn is_zero(v: &u8) -> bool {
    *v == 0
}

// Exact positional bincode layout for v3-v6 node blocks (without `branches`).
#[derive(Serialize)]
struct LegacyNodeRef<'a> {
    tensor: &'a TensorF2,
    cap: usize,
    phase: &'a Phase,
    edges: &'a [Edge],
    revision: u64,
    queued_at: Option<u64>,
}

#[derive(Deserialize)]
struct LegacyNode {
    tensor: TensorF2,
    cap: usize,
    phase: Phase,
    edges: Vec<Edge>,
    revision: u64,
    queued_at: Option<u64>,
}

impl LegacyNode {
    fn into_node(self) -> Node {
        Node {
            tensor: self.tensor,
            cap: self.cap,
            phase: self.phase,
            summary: std::sync::OnceLock::new(),
            blockers: None,
            edges: self.edges,
            branches: None,
            revision: self.revision,
            queued_at: self.queued_at,
        }
    }
}

// Positional bincode layout for v7 node blocks (always emits `branches` tag,
// since `bincode` ignores `#[serde(skip_serializing_if)]`).
#[derive(Serialize)]
struct NodeV7Ref<'a> {
    tensor: &'a TensorF2,
    cap: usize,
    phase: &'a Phase,
    edges: &'a [Edge],
    branches: Option<&'a [BranchEdge]>,
    revision: u64,
    queued_at: Option<u64>,
}

#[derive(Deserialize)]
struct NodeV7 {
    tensor: TensorF2,
    cap: usize,
    phase: Phase,
    edges: Vec<Edge>,
    branches: Option<Vec<BranchEdge>>,
    revision: u64,
    queued_at: Option<u64>,
}

impl NodeV7 {
    fn into_node(self) -> Node {
        Node {
            tensor: self.tensor,
            cap: self.cap,
            phase: self.phase,
            summary: std::sync::OnceLock::new(),
            blockers: None,
            edges: self.edges,
            branches: self.branches.filter(|v| !v.is_empty()).map(Box::new),
            revision: self.revision,
            queued_at: self.queued_at,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct Block {
    kind: Kind,
    pack: String,
    offset: u64,
    size: usize,
    raw: usize,
    hash: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    page: Option<u32>,
    // 0 = legacy v3-v6 Node layout (no `branches`), 1 = v7 Node layout (with `branches`).
    #[serde(default, skip_serializing_if = "is_zero")]
    format: u8,
    // For immutable leaf blocks only. Each run starts at a row number and
    // subtracts a constant from the stored IDs. None skips retired rows.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    rebase: Vec<(usize, Option<usize>)>,
    // Physical and current IDs, independent of how many collections ran.
    #[serde(skip)]
    leaves: Vec<(Id, Id)>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub(super) struct Index(Vec<Block>);

// Only populated after reading and checking the blocks.
#[derive(Clone, Debug, Default)]
pub(super) struct Base {
    sealed: Vec<bool>,
    index: Index,
}

impl Base {
    pub(super) fn remap(&mut self, map: &[Id], first_change: usize) {
        if first_change >= self.sealed.len() {
            return;
        }
        // A cover also contains child IDs. Rewrite these and any heavily
        // fragmented block. A leaf has no embedded IDs to patch.
        self.sealed.fill(false);
        self.index.0.retain_mut(|b| {
            if b.kind != Kind::Closed {
                return true;
            }
            if b.leaves.is_empty() {
                return false;
            }
            b.rebase.clear();
            let mut last = Some(0);
            let mut dead = 0;
            for (row, (physical, id)) in b.leaves.iter_mut().enumerate() {
                if *id != usize::MAX {
                    *id = map[*id];
                }
                let shift = if *id == usize::MAX {
                    dead += 1;
                    None
                } else {
                    Some(*physical - *id)
                };
                if shift != last {
                    b.rebase.push((row, shift));
                    last = shift;
                }
            }
            if dead * 8 > b.leaves.len()
                || b.rebase.len() > ROWS / 8
                || b.raw > (b.leaves.len() - dead) * 1024
            {
                return false;
            }
            for &(_, id) in &b.leaves {
                if id != usize::MAX {
                    self.sealed[id] = true;
                }
            }
            true
        });
        self.sealed
            .truncate(map.iter().filter(|&&id| id != usize::MAX).count());
    }
}

struct Writer<'a, F> {
    id: &'a str,
    write: F,
    offset: u64,
    index: Index,
    previous: HashMap<(Kind, u8, String), Block>,
}

fn digest(kind: Kind, bytes: &[u8]) -> String {
    let mut sha = Sha256::new();
    sha.update(match kind {
        Kind::Closed => [1],
        Kind::Open => [2],
        Kind::Lifts => [3],
        Kind::Deferred => [4],
        Kind::Proof => [5],
    });
    sha.update(bytes);
    format!("{:x}", sha.finalize())
}

impl<F: FnMut(&[u8]) -> Result<()>> Writer<'_, F> {
    fn emit<T: Serialize>(&mut self, kind: Kind, rows: &[T]) -> Result<()> {
        self.emit_fmt(kind, 0, rows)
    }

    fn emit_fmt<T: Serialize>(&mut self, kind: Kind, format: u8, rows: &[T]) -> Result<()> {
        if rows.is_empty() {
            return Ok(());
        }
        let bytes = bincode::serde::encode_to_vec(rows, bincode::config::standard())?;
        ensure!(bytes.len() <= MAX_RAW, "oversized frontier block");
        let hash = digest(kind, &bytes);
        if let Some(old) = self.previous.get(&(kind, format, hash.clone())) {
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
            page: None,
            format,
            rebase: Vec::new(),
            leaves: Vec::new(),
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
        for mut b in base.index.0 {
            if b.kind == Kind::Closed {
                b.leaves = Vec::new();
                writer.index.0.push(b);
            } else {
                writer.previous.insert((b.kind, b.format, b.hash.clone()), b);
            }
        }
        let uses_v7 = self.uses_v7();
        let uses_v6 = self.uses_v6();
        let emit_nodes = |w: &mut Writer<'_, _>, kind: Kind, rows: &[(usize, &Node)]| -> Result<()> {
            if uses_v7 {
                let v7: Vec<(usize, NodeV7Ref<'_>)> = rows
                    .iter()
                    .map(|&(id, n)| {
                        (
                            id,
                            NodeV7Ref {
                                tensor: &n.tensor,
                                cap: n.cap,
                                phase: &n.phase,
                                edges: &n.edges,
                                branches: n.branches.as_deref().map(Vec::as_slice),
                                revision: n.revision,
                                queued_at: n.queued_at,
                            },
                        )
                    })
                    .collect();
                w.emit_fmt(kind, 1, &v7)
            } else {
                let legacy: Vec<(usize, LegacyNodeRef<'_>)> = rows
                    .iter()
                    .map(|&(id, n)| {
                        (
                            id,
                            LegacyNodeRef {
                                tensor: &n.tensor,
                                cap: n.cap,
                                phase: &n.phase,
                                edges: &n.edges,
                                revision: n.revision,
                                queued_at: n.queued_at,
                            },
                        )
                    })
                    .collect();
                w.emit_fmt(kind, 0, &legacy)
            }
        };
        // Open blocks use fixed ID ranges. A closure cannot shift subsequent
        // ranges. New closed records are grouped separately across ranges.
        let mut closed = Vec::new();
        let mut charge = 0;
        let mut leaves = Vec::new();
        let mut leaf_charge = 0;
        for (page, group) in self.nodes.chunks(ROWS).enumerate() {
            let mut open = Vec::new();
            let mut open_charge = 0;
            for (slot, node) in group.iter().enumerate() {
                let key = page * ROWS + slot;
                if base.sealed.get(key) == Some(&true) {
                    ensure!(node.closed(), "sealed node reopened");
                    continue;
                }
                let (kind, rows, used) =
                    if node.closed() && node.edges.is_empty() && node.branches.is_none() {
                        (Kind::Closed, &mut leaves, &mut leaf_charge)
                    } else if node.closed() {
                        (Kind::Closed, &mut closed, &mut charge)
                    } else {
                        (Kind::Open, &mut open, &mut open_charge)
                    };
                if rows.len() == ROWS || *used + node.bytes() > TARGET {
                    emit_nodes(&mut writer, kind, rows)?;
                    rows.clear();
                    *used = 0;
                }
                rows.push((key, node));
                *used += node.bytes();
            }
            emit_nodes(&mut writer, Kind::Open, &open)?;
        }
        emit_nodes(&mut writer, Kind::Closed, &closed)?;
        emit_nodes(&mut writer, Kind::Closed, &leaves)?;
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
        let has_v7_block = writer.index.0.iter().any(|b| b.format == 1);
        // A v4 reader assumes the old charges even when all proofs fit inline.
        // Keep v7 whenever any node OR any carried-forward sealed block uses format 1.
        self.version = if uses_v7 || has_v7_block {
            7
        } else if uses_v6 {
            6
        } else if self.compact_charges {
            5
        } else {
            4
        };
        std::mem::take(&mut self.pages).save(&mut writer)?;
        self.blocks = Some(writer.index);
        Ok(self)
    }

    /// Legacy snapshots have inline nodes. For new manifests, restore the
    /// exact node IDs and FIFO before the usual graph validation and upgrade.
    pub fn unpack(
        &mut self,
        limit: usize,
        read: impl FnMut(&str, u64, usize) -> Result<Vec<u8>>,
    ) -> Result<()> {
        self.unpack_with(limit, None, read)
    }

    /// Coalesce consecutive block reads. Cold proof pages can be faulted
    /// back in from the same immutable packs after the validation pass.
    pub fn unpack_files(&mut self, limit: usize, directory: &Path) -> Result<()> {
        let mut current: Option<(String, BufReader<File>, u64)> = None;
        self.unpack_with(limit, Some(directory), |id, offset, size| {
            if current.as_ref().is_none_or(|(name, _, _)| name != id) {
                let reader = BufReader::with_capacity(1 << 20, open_pack(directory, id)?);
                current = Some((id.to_owned(), reader, 0));
            }
            let (_, file, pos) = current.as_mut().unwrap();
            if *pos != offset {
                // Older packs interleave immutable and changed blocks. Keep
                // any prefetched bytes when skipping a superseded record.
                if let Ok(delta) = i64::try_from(i128::from(offset) - i128::from(*pos)) {
                    file.seek_relative(delta)?;
                } else {
                    file.seek(SeekFrom::Start(offset))?;
                }
            }
            *pos = offset + size as u64;
            read_bytes(file, size)
        })
    }

    fn unpack_with(
        &mut self,
        limit: usize,
        directory: Option<&Path>,
        mut read: impl FnMut(&str, u64, usize) -> Result<Vec<u8>>,
    ) -> Result<()> {
        if !matches!(self.version, 3..=7) {
            ensure!(self.blocks.is_none(), "unexpected block index");
            return Ok(());
        }
        let mut index = self.blocks.take().context("missing frontier block index")?;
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
            self.metrics.bytes <= limit as u64
                && count > 0
                && count <= self.metrics.bytes / CLOSED_BYTES as u64,
            "invalid frontier block budget"
        );
        let raw_limit = self.metrics.bytes.saturating_mul(2);
        let mut proof_charge = 0u64;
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
            ensure!(
                b.rebase.is_empty()
                    || (self.version >= 5 && b.kind == Kind::Closed && b.rebase.len() <= ROWS / 8),
                "invalid leaf mapping"
            );
            if b.kind == Kind::Proof {
                ensure!(
                    self.version >= 5 && self.compact_charges && b.page.is_some(),
                    "bad proof page index"
                );
                proof_charge = proof_charge.saturating_add(pages::charge(b) as u64);
                ensure!(
                    proof_charge <= self.metrics.bytes,
                    "oversized proof archive"
                );
            } else {
                ensure!(b.page.is_none(), "page number on node block");
                raw = raw.saturating_add(b.raw as u64);
            }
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
        // A fork can mix open blocks from many generations. Read node
        // blocks in pack order. Job blocks must preserve the saved FIFO.
        let mut ordered: Vec<_> = index
            .0
            .iter_mut()
            .filter(|b| matches!(b.kind, Kind::Open | Kind::Closed))
            .collect();
        ordered.sort_unstable_by(|a, b| (&a.pack, a.offset).cmp(&(&b.pack, b.offset)));
        for b in ordered {
            ensure!(
                b.format == 0 || (b.format == 1 && self.version >= 7),
                "invalid frontier block format"
            );
            let compressed = read(&b.pack, b.offset, b.size)?;
            let bytes = b.decode(&compressed)?;
            let rows: Vec<(usize, Node)> = if b.format == 0 {
                decode::<(usize, LegacyNode)>(&bytes)?
                    .into_iter()
                    .map(|(id, n)| (id, n.into_node()))
                    .collect()
            } else {
                decode::<(usize, NodeV7)>(&bytes)?
                    .into_iter()
                    .map(|(id, n)| (id, n.into_node()))
                    .collect()
            };
            let leaves = self.version >= 5
                && b.kind == Kind::Closed
                && rows
                    .iter()
                    .all(|(_, n)| n.closed() && n.edges.is_empty() && n.branches.is_none());
            ensure!(
                leaves || b.rebase.is_empty(),
                "mapping requires closed leaves"
            );
            let mut changes = b.rebase.iter().peekable();
            let mut shift = Some(0);
            let mut retired = 0;
            for (row, (physical, node)) in rows.into_iter().enumerate() {
                if changes.peek().is_some_and(|(start, _)| *start == row) {
                    shift = changes.next().unwrap().1;
                }
                let Some(delta) = shift else {
                    b.leaves.push((physical, usize::MAX));
                    retired += 1;
                    continue;
                };
                let id = physical.checked_sub(delta).context("invalid leaf ID")?;
                ensure!(
                    id < nodes.len()
                        && nodes[id].is_none()
                        && node.closed() == (b.kind == Kind::Closed),
                    "invalid or duplicate frontier node"
                );
                if leaves {
                    b.leaves.push((physical, id));
                }
                sealed[id] = node.closed();
                nodes[id] = Some(node);
            }
            ensure!(
                changes.next().is_none() && retired * 8 <= b.leaves.len(),
                "invalid leaf runs"
            );
        }
        for b in index
            .0
            .iter()
            .filter(|b| matches!(b.kind, Kind::Lifts | Kind::Deferred))
        {
            let bytes = b.decode(&read(&b.pack, b.offset, b.size)?)?;
            match b.kind {
                Kind::Lifts => self.lifts.extend(decode::<LiftJob>(&bytes)?),
                Kind::Deferred => self.deferred.extend(decode::<(Id, Edge)>(&bytes)?),
                _ => unreachable!(),
            }
        }
        self.nodes = nodes
            .into_iter()
            .collect::<Option<_>>()
            .context("missing frontier node")?;
        // Load summaries once, after all handles have their final node IDs.
        if self.version >= 5 {
            self.pages
                .load(&self.nodes, &index, directory, limit, read)?;
        }
        if self.version >= 4 {
            index.0.retain(|b| b.kind != Kind::Proof);
            self.base = Base { sealed, index };
        }
        self.version = 2;
        Ok(())
    }
}

fn open_pack(dir: &Path, id: &str) -> Result<File> {
    let path = dir.join(format!("{id}.sdb"));
    let file =
        File::open(&path).with_context(|| format!("missing frontier pack {}", path.display()))?;
    ensure!(file.metadata()?.is_file(), "not a regular frontier pack");
    Ok(file)
}

fn read_bytes(reader: &mut impl Read, size: usize) -> Result<Vec<u8>> {
    let mut bytes = vec![0; size];
    reader.read_exact(&mut bytes)?;
    Ok(bytes)
}

impl Block {
    fn decode(&self, packed: &[u8]) -> Result<Vec<u8>> {
        ensure!(packed.len() == self.size, "frontier block length mismatch");
        let bytes = zstd::bulk::decompress(packed, self.raw)?;
        ensure!(
            bytes.len() == self.raw && digest(self.kind, &bytes) == self.hash,
            "frontier block digest mismatch"
        );
        Ok(bytes)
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
