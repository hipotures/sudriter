//! Immutable Zstd pages for the bodies of compact decisions. Only expanding
//! a premise can fault in a page. Reordering the graph never changes a page.
use super::*;
use std::{
    collections::{BTreeMap, HashSet, VecDeque},
    path::PathBuf,
    sync::{Arc, Mutex},
};

const TARGET_BYTES: usize = 256 << 10;
const CACHE_BYTES: usize = 8 << 20;
const KEEP_PACKED: usize = 64 << 20;
// Include page metadata and bound restore work even on extremely redundant data.
pub(super) fn charge(block: &Block) -> usize {
    256usize.saturating_add(block.size.max(block.raw.div_ceil(64)))
}

#[derive(Clone, Debug)]
struct Page {
    block: Block,
    // Fresh pages are compressed once and stay in RAM until the checkpoint.
    // Saved pages can always be fetched from their immutable, verified pack.
    compressed: Option<Arc<[u8]>>,
}

#[derive(Debug, Default)]
struct Cache {
    // Every compressed byte is already charged. Retain the compressed copy
    // after a cold fault so even LRU thrashing never reads a page twice.
    promoted: HashMap<u32, Arc<[u8]>>,
    promoted_bytes: usize,
    data: VecDeque<(u32, Arc<[u8]>)>,
    bytes: usize,
    reads: u64,
    read_bytes: u64,
    hits: u64,
}

#[derive(Debug, Default)]
pub(in crate::frontier) struct Pages {
    entries: BTreeMap<u32, Page>,
    next: u32,
    directory: Option<PathBuf>,
    cache: Mutex<Cache>,
    charged: usize,
    resident: usize,
}

impl Clone for Pages {
    fn clone(&self) -> Self {
        Self {
            entries: self.entries.clone(),
            next: self.next,
            directory: self.directory.clone(),
            cache: Default::default(),
            charged: self.charged,
            resident: self.resident,
        }
    }
}

impl Pages {
    pub(in crate::frontier) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(in crate::frontier) fn require_pack<S: serde::Serializer>(
        &self,
        _: S,
    ) -> Result<S::Ok, S::Error> {
        Err(serde::ser::Error::custom(
            "pack proof pages before serializing a frontier",
        ))
    }

    pub(in crate::frontier) fn contains(&self, id: u32) -> bool {
        self.entries.contains_key(&id)
    }

    pub(in crate::frontier) fn charge(&self) -> usize {
        self.charged
    }

    pub(in crate::frontier) fn metrics(&self, m: &mut Metrics) {
        let c = self.cache.lock().unwrap();
        m.proof_pages = self.entries.len() as u64;
        m.proof_page_bytes = self.charged as u64;
        m.proof_resident_bytes = (self.resident + c.promoted_bytes + c.bytes) as u64;
        m.proof_page_reads = c.reads;
        m.proof_read_bytes = c.read_bytes;
        m.proof_cache_hits = c.hits;
    }

    // The coordinator owns expansion. The lock protects the small LRU, never
    // worker lookups or the reconstruction of traces from the returned bytes.
    pub(in crate::frontier) fn read(&self, id: u32) -> Result<Arc<[u8]>> {
        let page = self.entries.get(&id).context("unknown proof page")?;
        let mut c = self.cache.lock().unwrap();
        if let Some(i) = c.data.iter().position(|(key, _)| *key == id) {
            let item = c.data.remove(i).unwrap();
            let bytes = item.1.clone();
            c.data.push_front(item);
            c.hits += 1;
            return Ok(bytes);
        }
        let block = &page.block;
        let raw: Arc<[u8]> =
            if let Some(data) = page.compressed.as_ref().or_else(|| c.promoted.get(&id)) {
                block.decode(data)?.into()
            } else {
                let dir = self
                    .directory
                    .as_deref()
                    .context("missing proof pack directory")?;
                let mut file = open_pack(dir, &block.pack)?;
                file.seek(SeekFrom::Start(block.offset))?;
                let packed = read_bytes(&mut file, block.size)?;
                let bytes = block.decode(&packed)?;
                c.reads += 1;
                c.read_bytes += block.size as u64;
                c.promoted_bytes += block.size;
                c.promoted.insert(id, packed.into());
                bytes.into()
            };
        if raw.len() <= CACHE_BYTES {
            while c.bytes + raw.len() > CACHE_BYTES {
                c.bytes -= c.data.pop_back().unwrap().1.len();
            }
            c.bytes += raw.len();
            c.data.push_front((id, raw.clone()));
        }
        Ok(raw)
    }

    // No disk access in GC. Partially referenced pages keep their original
    // charge and offsets. Entirely unused pages disappear from future manifests.
    pub(in crate::frontier) fn retain(&mut self, nodes: &[Node]) {
        if self.entries.is_empty() {
            return;
        }
        let used: HashSet<_> = nodes
            .iter()
            .filter_map(|n| match n.phase {
                Phase::Refuted(Recipe::Paged(r)) => Some(r.page),
                _ => None,
            })
            .collect();
        self.entries.retain(|id, p| {
            if used.contains(id) {
                return true;
            }
            self.charged -= charge(&p.block);
            if p.compressed.is_some() {
                self.resident -= p.block.size;
            }
            false
        });
        let c = self.cache.get_mut().unwrap();
        c.promoted.retain(|id, _| used.contains(id));
        c.promoted_bytes = c.promoted.values().map(|packed| packed.len()).sum();
        c.data.retain(|(id, _)| used.contains(id));
        c.bytes = c.data.iter().map(|(_, raw)| raw.len()).sum();
    }

    fn insert(&mut self, id: u32, block: Block, data: Option<Arc<[u8]>>) -> Result<()> {
        ensure!(!self.contains(id), "duplicate proof page");
        self.next = self
            .next
            .max(id.checked_add(1).context("proof page overflow")?);
        self.charged += charge(&block);
        if data.is_some() {
            self.resident += block.size;
        }
        self.entries.insert(
            id,
            Page {
                block,
                compressed: data,
            },
        );
        Ok(())
    }

    pub(super) fn save(
        self,
        writer: &mut Writer<'_, impl FnMut(&[u8]) -> Result<()>>,
    ) -> Result<()> {
        for (
            _,
            Page {
                mut block,
                compressed,
            },
        ) in self.entries
        {
            if block.pack.is_empty() {
                let bytes = compressed.context("missing new proof page")?;
                (writer.write)(&bytes)?;
                block.offset = writer.offset;
                block.pack = writer.id.to_owned();
                writer.offset += bytes.len() as u64;
            }
            writer.index.0.push(block);
        }
        Ok(())
    }

    pub(super) fn load(
        &mut self,
        nodes: &[Node],
        index: &Index,
        dir: Option<&Path>,
        limit: usize,
        mut read: impl FnMut(&str, u64, usize) -> Result<Vec<u8>>,
    ) -> Result<()> {
        let mut refs: HashMap<u32, Vec<Id>> = HashMap::new();
        for (i, n) in nodes.iter().enumerate() {
            if let Phase::Refuted(Recipe::Paged(r)) = n.phase {
                refs.entry(r.page).or_default().push(i);
            }
        }
        self.directory = dir.map(Path::to_owned);
        let mut blocks: Vec<_> = index.0.iter().filter(|b| b.kind == Kind::Proof).collect();
        blocks.sort_unstable_by_key(|b| (&b.pack, b.offset));
        for b in blocks {
            let id = b.page.context("missing page number")?;
            let mut ids = refs
                .remove(&id)
                .context("unreferenced or duplicate proof page")?;
            let packed = read(&b.pack, b.offset, b.size)?;
            let raw = b.decode(&packed)?;
            // Each immutable recipe owns a distinct range. Check in offset
            // order so even a malformed page cannot amplify decode work.
            let reference = |i: Id| match nodes[i].phase {
                Phase::Refuted(Recipe::Paged(r)) => r,
                _ => unreachable!(),
            };
            ids.sort_unstable_by_key(|&i| reference(i).offset);
            let mut end = 0usize;
            for i in ids {
                let r = reference(i);
                ensure!(r.offset as usize >= end, "overlapping proof ranges");
                let summary = r.summary(&raw)?;
                end = r.offset as usize + r.len as usize;
                nodes[i]
                    .summary
                    .set(summary)
                    .map_err(|_| anyhow::anyhow!("duplicate proof summary"))?;
            }
            let keep = dir.is_none() || self.resident + packed.len() <= KEEP_PACKED.min(limit / 16);
            self.insert(id, b.clone(), keep.then(|| packed.into()))?;
        }
        ensure!(refs.is_empty(), "missing proof page");
        Ok(())
    }
}

// Buffer only node IDs. The bodies are charged inline until a complete batch
// is replaced with a smaller, independently addressable page.
#[derive(Default)]
pub(in crate::frontier) struct Batch {
    ids: Vec<Id>,
    bytes: usize,
}

impl Batch {
    pub(in crate::frontier) fn add(&mut self, g: &mut Snapshot, id: Id) -> Result<usize> {
        let Phase::Refuted(Recipe::Decisions(d)) = &g.nodes[id].phase else {
            return Ok(0);
        };
        let size = d.steps.len();
        let mut credit = 0;
        if size >= TARGET_BYTES && !self.ids.is_empty() {
            credit += self.flush(g)?;
        }
        self.ids.push(id);
        self.bytes += size;
        if self.bytes < TARGET_BYTES && self.ids.len() < 8192 {
            return Ok(credit);
        }
        Ok(credit + self.flush(g)?)
    }

    fn flush(&mut self, g: &mut Snapshot) -> Result<usize> {
        let credit = self.seal(g)?;
        self.ids.clear();
        self.bytes = 0;
        Ok(credit)
    }

    fn seal(&self, g: &mut Snapshot) -> Result<usize> {
        let mut raw = Vec::with_capacity(self.bytes);
        let mut inline = 0;
        for &i in &self.ids {
            let Phase::Refuted(Recipe::Decisions(d)) = &g.nodes[i].phase else {
                anyhow::bail!("stale proof batch")
            };
            raw.extend_from_slice(&d.steps);
            inline += d.charge();
        }
        let packed = zstd::bulk::compress(&raw, 1)?;
        let id = g.pages.next;
        let block = Block {
            kind: Kind::Proof,
            pack: String::new(),
            offset: 0,
            page: Some(id),
            size: packed.len(),
            raw: raw.len(),
            hash: digest(Kind::Proof, &raw),
            format: 0,
            rebase: Vec::new(),
            leaves: Vec::new(),
        };
        let Some(credit) = inline.checked_sub(charge(&block)) else {
            return Ok(0);
        };
        g.pages.insert(id, block, Some(packed.into()))?;
        if self
            .ids
            .iter()
            .any(|&i| g.base.sealed.get(i) == Some(&true))
        {
            // Only happens when migrating old inline proofs.
            g.base = Base::default();
        }
        let mut offset = 0;
        for &i in &self.ids {
            let node = &mut g.nodes[i];
            let Phase::Refuted(Recipe::Decisions(d)) = &node.phase else {
                unreachable!()
            };
            if node.summary.get().is_none() {
                let _ = node.summary.set(Summary::local(&d.steps()?, d.size())?);
            }
            let r = compact::Reference::new(id, offset, d);
            offset += d.steps.len();
            node.phase = Phase::Refuted(Recipe::Paged(r));
        }
        Ok(credit)
    }
}

impl Snapshot {
    // Migrate old inline decision frames once after validation and pruning.
    // Avoid invalidating the sealed prefix for a short leftover batch.
    pub(in crate::frontier) fn page_inline_decisions(&mut self) -> Result<()> {
        if !self.pages.is_empty() {
            self.pages.metrics(&mut self.metrics);
            return Ok(());
        }
        let mut batch = Batch::default();
        for i in 0..self.nodes.len() {
            if let Phase::Refuted(Recipe::Decisions(_)) = self.nodes[i].phase {
                let credit = batch.add(self, i)?;
                self.metrics.bytes -= credit as u64;
            }
        }
        self.pages.metrics(&mut self.metrics);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, time::Duration};

    const A: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const B: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const LIMIT: usize = 32 << 20;

    fn fixture() -> (Snapshot, Step) {
        let mut t = TensorF2::zero([2; 3]);
        for term in [[1, 1, 2], [1, 2, 1], [2, 1, 1]] {
            t.add(term);
        }
        let mut state = NodeState::new(t.clone(), 2);
        let b = Budget::new(8192, Duration::from_secs(5));
        let RuleOutcome::Excluded(p) = dispatch(
            &rules::restricted_rq::RestrictedRQ,
            &mut state,
            EventMask::ROOT,
            &b,
        ) else {
            panic!("missing restriction")
        };
        let mut node = Node::new(t.clone(), 2);
        node.phase = Phase::Refuted(Recipe::local(&t, 2, &p).unwrap());
        assert!(matches!(node.phase, Phase::Refuted(Recipe::Decisions(_))));
        // Independent, detached copies exercise the full batch without having
        // to solve thousands of instances in the test.
        let mut g = Snapshot::new(t, 3);
        g.nodes.resize(8193, node);
        g.metrics.closed = 8192;
        g.metrics.refuted = 8192;
        g.metrics.max_depth = 1;
        g.metrics.bytes = g.nodes.iter().map(|n| n.bytes() as u64).sum();
        (g, p)
    }

    fn save(g: Snapshot, id: &str) -> (Snapshot, Vec<u8>) {
        let mut data = Vec::new();
        let m = g
            .pack(id, |b| {
                data.extend_from_slice(b);
                Ok(())
            })
            .unwrap();
        (m, data)
    }

    #[test]
    fn legacy_charge_is_validated_once_then_replaced_by_compact_storage() {
        let (mut g, _) = fixture();
        let t = g.nodes[0].tensor.clone();
        let inline = g.metrics.bytes;
        g.compact_charges = false;
        assert!(g.validate(&t, 3, LIMIT).is_err());
        for n in &g.nodes {
            if let Phase::Refuted(Recipe::Decisions(d)) = &n.phase {
                g.metrics.bytes += (n.witness_reserve() + d.old_charge() - d.charge()) as u64;
            }
        }
        assert!(g.metrics.bytes > inline);
        let (manifest, data) = save(g, A);
        assert_eq!(manifest.version, 4);
        let mut old = serde_json::to_value(manifest).unwrap();
        old.as_object_mut().unwrap().remove("compact_charges");
        let mut g: Snapshot = serde_json::from_value(old).unwrap();
        g.unpack(LIMIT, |_, pos, size| {
            Ok(data[pos as usize..][..size].to_vec())
        })
        .unwrap();
        g.validate(&t, 3, LIMIT).unwrap();
        g.upgrade(LIMIT).unwrap();
        assert_eq!(g.metrics.bytes, inline);
        g.upgrade(LIMIT).unwrap();
        assert_eq!(g.metrics.bytes, inline);
        g.page_inline_decisions().unwrap();
        assert!(g.metrics.bytes < inline);
        g.validate(&t, 3, LIMIT).unwrap();
    }

    #[test]
    fn disk_page_is_cold_until_replay_and_survives_node_remapping() {
        let (mut g, p) = fixture();
        g.page_inline_decisions().unwrap();
        let t = g.nodes[0].tensor.clone();
        assert!(serde_json::to_vec(&g).is_err());
        assert_eq!(g.evidence(1).unwrap(), p);
        let (mut h, pack) = save(g, A);
        assert_eq!(h.version, 5);
        let path = std::env::temp_dir().join(format!("sudriter-pages-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let file = path.join(format!("{A}.sdb"));
        fs::write(&file, &pack).unwrap();
        h.unpack_files(LIMIT, &path).unwrap();
        // Force the on-demand path even for this tiny compressed fixture.
        for page in h.pages.entries.values_mut() {
            page.compressed = None;
        }
        h.pages.resident = 0;
        h.validate(&t, 3, LIMIT).unwrap();
        for i in 1..h.nodes.len() {
            h.summary(i, 0).unwrap();
        }
        assert_eq!(h.pages.cache.lock().unwrap().reads, 0);
        let mut corrupt = h.clone();
        let before = h.evidence(1).unwrap();
        assert_eq!(before, p);
        sudriter_cert::verify(&t, 2, &before).unwrap();
        assert_eq!(h.evidence(2).unwrap(), p);
        assert_eq!(h.pages.cache.lock().unwrap().reads, 1);
        assert_eq!(h.pages.cache.lock().unwrap().hits, 1);
        assert!(save(h.clone(), B).1.is_empty());

        // Remap the remaining leaves. Neither reading nor rewriting their
        // proof page is necessary at save time.
        let mut map: Vec<_> = (0..h.nodes.len()).map(|i| i.saturating_sub(1)).collect();
        map[1] = usize::MAX;
        h.base.remap(&map, 1);
        let n = h.nodes.remove(1);
        h.metrics.closed -= 1;
        h.metrics.refuted -= 1;
        h.metrics.bytes -= n.bytes() as u64;
        let (mut next, delta) = save(h, B);
        assert!(delta.is_empty());
        assert!(
            next.blocks
                .as_ref()
                .unwrap()
                .0
                .iter()
                .any(|b| !b.rebase.is_empty())
        );
        next = serde_json::from_slice(&serde_json::to_vec(&next).unwrap()).unwrap();
        let mut bad = next.clone();
        let block = bad
            .blocks
            .as_mut()
            .unwrap()
            .0
            .iter_mut()
            .find(|b| !b.rebase.is_empty())
            .unwrap();
        block.rebase = vec![(0, Some(usize::MAX))];
        assert!(
            bad.unpack(LIMIT, |_, offset, n| Ok(
                pack[offset as usize..][..n].to_vec()
            ))
            .is_err()
        );
        assert!(
            next.blocks
                .as_ref()
                .unwrap()
                .0
                .iter()
                .any(|b| b.kind == Kind::Proof && b.pack == A)
        );
        next.unpack(LIMIT, |id, offset, len| {
            let from = if id == A { &pack } else { &delta };
            Ok(from[offset as usize..][..len].to_vec())
        })
        .unwrap();
        next.validate(&t, 3, LIMIT).unwrap();
        assert_eq!(next.evidence(1).unwrap(), p);
        // The original graph still has a promoted compressed copy after an
        // LRU miss, whereas a cold clone must detect corruption on disk.
        let mut warm = corrupt.clone();
        assert_eq!(warm.evidence(1).unwrap(), p);
        warm.pages.cache.get_mut().unwrap().data.clear();
        warm.pages.cache.get_mut().unwrap().bytes = 0;
        fs::write(&file, vec![0; pack.len()]).unwrap();
        assert_eq!(warm.evidence(1).unwrap(), p);
        assert_eq!(warm.pages.cache.lock().unwrap().reads, 1);
        assert!(corrupt.evidence(1).is_err());
        fs::remove_file(file).unwrap();
        fs::remove_dir(path).unwrap();

        corrupt.pages.retain(&corrupt.nodes[..1]);
        assert_eq!(corrupt.pages.charge(), 0);
    }

    #[test]
    fn reject_missing_corrupt_and_overlapping_proof_records() {
        let (mut g, _) = fixture();
        g.page_inline_decisions().unwrap();
        let (s, data) = save(g.clone(), A);
        let load = |_: &str, pos: u64, n: usize| Ok(data[pos as usize..][..n].to_vec());
        let mut missing = s.clone();
        missing
            .blocks
            .as_mut()
            .unwrap()
            .0
            .retain(|b| b.kind != Kind::Proof);
        assert!(missing.unpack(LIMIT, load).is_err());
        let mut corrupt = s;
        corrupt
            .blocks
            .as_mut()
            .unwrap()
            .0
            .last_mut()
            .unwrap()
            .hash
            .clear();
        assert!(corrupt.unpack(LIMIT, load).is_err());
        g.nodes[2].phase = g.nodes[1].phase.clone();
        let (mut s, data) = save(g, A);
        let err = s
            .unpack(LIMIT, |_, pos, n| Ok(data[pos as usize..][..n].to_vec()))
            .unwrap_err();
        assert!(err.to_string().contains("overlapping"));
    }
}
