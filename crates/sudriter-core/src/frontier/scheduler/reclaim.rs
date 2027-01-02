//! Preserve the complete live proof DAG, with a bounded cache of detached results.
//! Only the coordinator runs this, with no outstanding CPU completions.
use super::*;

const DEAD: Id = usize::MAX;
// Require three complete pressure windows after the baseline.
const STALLED_WINDOWS: u64 = 3;

impl Scheduler<'_> {
    // Count net advances. An exclusion reattached to a regenerated parent
    // increases the cumulative event counter even if no new cut survived.
    fn proof_progress(&self) -> [u64; 4] {
        let m = &self.graph.metrics;
        [m.refuted, m.exclusions, m.root_settled, m.root_fibers]
    }

    pub(super) fn observe_pressure(&mut self) {
        let current = self.proof_progress();
        let m = &mut self.graph.metrics;
        let mut advanced = self.limit as u64 > m.reclaim_limit;
        for (high, count) in m.reclaim_progress.iter_mut().zip(current) {
            advanced |= count > *high;
            *high = (*high).max(count);
        }
        m.reclaim_limit = self.limit as u64;
        m.reclaim_streak = if advanced {
            0
        } else {
            m.reclaim_streak.saturating_add(1)
        };
        m.reclaim_stalled = m.reclaim_streak >= STALLED_WINDOWS;
    }

    // Consult after applying any newly available seeds on restore. A larger
    // budget or new evidence can unblock this strategy. No proof decision
    // depends on the guard, which can only park unfinished work.
    pub(super) fn reclaim_paused(&mut self) -> bool {
        let m = &self.graph.metrics;
        if m.reclaim_stalled
            && (self.limit as u64 > m.reclaim_limit
                || self
                    .proof_progress()
                    .into_iter()
                    .zip(m.reclaim_progress)
                    .any(|(count, high)| count > high))
        {
            self.observe_pressure();
        }
        self.graph.metrics.reclaim_stalled
    }

    pub(super) fn device_node(&self, token: usize) -> Option<Id> {
        if token == 0 {
            return Some(0);
        }
        token
            .checked_sub(self.device_base)
            .filter(|&id| id != 0 && id < self.links.len())
    }

    pub(super) fn update_order(&mut self) {
        let used = self.graph.metrics.bytes as usize;
        let deep = if self.depth_first {
            used > self.limit / 2
        } else {
            used >= self.limit - self.limit / 4
        };
        if deep == self.depth_first {
            return;
        }
        self.depth_first = deep;
        // Re-key the existing queue as well as future insertions. Keep FIFO
        // ages and revisit priority, even for wide unfinished covers.
        self.ready = std::mem::take(&mut self.ready)
            .into_iter()
            .map(|mut p| {
                p.remaining_cap = if deep { self.graph.nodes[p.id].cap } else { 0 };
                self.links[p.id].task_mut().queued = Some(p);
                p
            })
            .collect();
    }

    pub(super) fn obsolete(node: &Node) -> usize {
        let branches = node.branch_edges().len();
        match &node.phase {
            Phase::Refuted(Recipe::Cover(a, _)) => {
                node.edges
                    .len()
                    .saturating_sub(1usize << (node.tensor.dims[*a] - 1))
                    + branches
            }
            Phase::Refuted(Recipe::OrbitCover(d)) => {
                node.edges.len().saturating_sub(d.reps.len()) + branches
            }
            Phase::Refuted(Recipe::Split(r)) => {
                node.edges.len() + branches.saturating_sub(r.reps.len())
            }
            Phase::Refuted(_) | Phase::Witness(..) => node.edges.len() + branches,
            _ => 0,
        }
    }

    fn drained_under_pressure(&self) -> bool {
        self.graph.metrics.memory_pending != 0 && self.idle()
    }

    pub(super) fn collection_due(&self) -> bool {
        // Avoid rescanning the entire graph for each failed allocation.
        // Even when growth stops, another large batch of dead edges
        // can justify a new pass (at least 1/32 of the budget).
        let used = self.graph.metrics.bytes as usize;
        let high = self.limit - self.limit / 8;
        // A resumed graph can still have disconnected cached results when
        // no edges are dirty. Drop this last reserve before parking.
        if !self.drained_collection
            && self.drained_under_pressure()
            && (self.obsolete_edges > 0 || self.graph.metrics.closed > 0)
        {
            return true;
        }
        self.obsolete_edges > 0
            && (used >= self.next_collection
                || (self.graph.metrics.memory_pending != 0 && self.next_collection == high)
                || (used >= high && self.obsolete_edges >= self.limit / 32 / EDGE_BYTES))
    }

    pub(super) fn collect(&mut self) {
        // Give blocked generators one final opportunity before parking.
        // A newly admitted child must not buy another full sweep by itself.
        // Only a regular threshold collection can rearm this fallback.
        self.drained_collection = self.drained_under_pressure();
        let map = self.prune();
        self.next_collection = (self.graph.metrics.bytes as usize)
            .saturating_add(self.limit / 16)
            .max(self.limit - self.limit / 8);
        // Old non-root device replies cannot ever refer to a recycled ID.
        if self.graph.nodes.len() != map.len() {
            self.device_base += map.len();
        }
        for shard in &mut self.index {
            shard.retain(|_, bucket| match bucket {
                Bucket::One(id) => {
                    *id = map[*id];
                    *id != DEAD
                }
                Bucket::Many(ids) => {
                    ids.retain_mut(|id| {
                        *id = map[*id];
                        *id != DEAD
                    });
                    !ids.is_empty()
                }
            });
            if shard.len() < shard.capacity() / 4 {
                shard.shrink_to_fit();
            }
        }
        let mut ids = map.iter();
        self.links.retain(|_| *ids.next().unwrap() != DEAD);
        if self.links.len() < self.links.capacity() / 3 {
            self.links.shrink_to_fit();
        }
        self.ready.clear();
        self.fifo.clear();
        for (id, link) in self.links.iter_mut().enumerate() {
            link.parents.retain_mut(|(p, edge)| {
                *p = map[*p];
                edge.to = id;
                *p != DEAD && !self.graph.nodes[*p].closed()
            });
            if let Some(bp) = link.branch_parents.as_mut() {
                bp.retain_mut(|(p, _)| {
                    *p = map[*p];
                    *p != DEAD && !self.graph.nodes[*p].closed()
                });
                if bp.is_empty() {
                    link.branch_parents = None;
                }
            }
            if let Some(p) = link.task.as_mut().and_then(|task| task.queued.as_mut()) {
                p.id = id;
                self.ready.insert(*p);
                self.fifo.insert((p.age, id));
            }
        }
        self.deferred = std::mem::take(&mut self.deferred)
            .into_iter()
            .filter_map(|(cost, old)| (map[old] != DEAD).then_some((cost, map[old])))
            .collect();
        if !self.orbit_jobs.is_empty() {
            let jobs = std::mem::take(&mut self.orbit_jobs);
            for (key, mut job) in jobs {
                let next = map[job.parent];
                if next != DEAD && !self.graph.nodes[next].closed() {
                    job.parent = next;
                    self.orbit_jobs.insert(key, job);
                } else {
                    self.orbit_stats.skipped += 1;
                }
            }
        }
        // Both emergency passes are finite and cover only their original
        // prefix. Preserve the visited boundary even across deleted IDs.
        for range in [&mut self.sweep, &mut self.trials].into_iter().flatten() {
            let rank = |i| map[..i].iter().filter(|&&id| id != DEAD).count();
            *range = rank(range.start)..rank(range.end);
        }
        self.overflow = self
            .graph
            .lifts
            .iter()
            .filter(|j| j.slot == Some(LiftSlot::Alternate))
            .count();
        self.release(0);
    }

    fn cache_target(limit: usize) -> usize {
        (limit / 16).clamp(64 << 10, 128 << 20)
    }

    // Before allocating the reverse links and hash index, trim legacy
    // detached forests. This also handles packs with zero obsolete edges.
    pub(in crate::frontier) fn trim_restored(g: &mut Snapshot, limit: usize) {
        let target = Self::cache_target(limit);
        if g.release_refuted_slots
            && g.deferred.is_empty()
            && g.metrics.closed > (target / CLOSED_BYTES) as u64
        {
            Self::compact_graph(g, target);
            // The restored scheduler will rebuild reachability from scratch.
            g.metrics.live_open = g.metrics.open;
        }
    }

    pub(in crate::frontier) fn into_checkpoint(mut self) -> Snapshot {
        if self.obsolete_edges != 0 {
            // The runtime queues will be dropped. Only compact the snapshot.
            self.prune();
        }
        self.graph
    }

    fn prune(&mut self) -> Vec<Id> {
        debug_assert!(!self.graph.nodes[0].closed());
        let pressure = self.graph.metrics.memory_pending != 0
            || self.graph.metrics.bytes as usize >= self.limit - self.limit / 8;
        self.obsolete_edges = 0;
        // Pending bodies are already compact, charged and self-contained.
        // A partial batch must never carry old node numbers across remapping.
        self.proof_batch = Default::default();
        let target = if self.drained_under_pressure() {
            0
        } else {
            Self::cache_target(self.limit)
        };
        let map = Self::compact_graph(&mut self.graph, target);
        debug_assert_eq!(self.graph.metrics.live_open, self.graph.metrics.open);
        if pressure && self.graph.nodes.len() < map.len() {
            self.observe_pressure();
        }
        map
    }

    fn compact_graph(g: &mut Snapshot, cache_target: usize) -> Vec<Id> {
        let mut first_change = g.nodes.len();
        for (id, n) in g.nodes.iter_mut().enumerate() {
            if Self::obsolete(n) == 0 {
                continue;
            }
            first_change = first_change.min(id);
            match &n.phase {
                Phase::Refuted(Recipe::Cover(a, h)) => {
                    let (a, h) = (*a, *h);
                    n.edges.retain(|e| e.axis == a && parity(e.x, h) == 1);
                    n.branches = None;
                }
                Phase::Refuted(Recipe::OrbitCover(d)) => {
                    let reps = &d.reps;
                    n.edges.retain(|e| reps.contains(&(e.axis as u8, e.x)));
                    n.branches = None;
                }
                Phase::Refuted(Recipe::Split(r)) => {
                    let reps = &r.reps;
                    n.edges.clear();
                    if let Some(branches) = n.branches.as_mut() {
                        branches.retain(|b| reps.contains(&b.key));
                        if branches.is_empty() {
                            n.branches = None;
                        } else {
                            branches.shrink_to_fit();
                        }
                    }
                }
                Phase::Refuted(_) | Phase::Witness(..) => {
                    n.edges.clear();
                    n.branches = None;
                }
                _ => unreachable!(),
            }
            n.edges.shrink_to_fit();
        }

        // The root retains every direct edge, including feasible directions
        // that rule out a cover. Open descendants keep their exact prefixes.
        // Quotient axes strictly shrink, so this traversal visits a node at
        // most once regardless of incoming edges or allocation order.
        fn mark(nodes: &[Node], map: &mut [Id], id: Id) -> usize {
            if map[id] != DEAD {
                return 0;
            }
            map[id] = 0;
            let mut bytes = nodes[id].bytes();
            for e in &nodes[id].edges {
                bytes += mark(nodes, map, e.to);
            }
            for b in nodes[id].branch_edges() {
                bytes += mark(nodes, map, b.to);
            }
            bytes
        }
        let mut map = vec![DEAD; g.nodes.len()];
        mark(&g.nodes, &mut map, 0);
        // A closed result outside this traversal is optional. Retain the
        // newest detached entries up to the cache target. A detached cover
        // is reusable only if every premise is already retained. Pulling an
        // entire subgraph in for one last cache slot could exceed the limit.
        let mut retained = 0;
        for (id, node) in g.nodes.iter().enumerate().rev() {
            if cache_target - retained < CLOSED_BYTES {
                break;
            }
            if map[id] == DEAD
                && node.closed()
                && node.bytes() <= cache_target - retained
                && node.edges.iter().all(|e| map[e.to] != DEAD)
                && node.branch_edges().iter().all(|b| map[b.to] != DEAD)
            {
                map[id] = 0;
                retained += node.bytes();
            }
        }
        let mut next = 0;
        for (old, id) in map.iter_mut().enumerate() {
            if *id == DEAD {
                first_change = first_change.min(old);
            } else {
                *id = next;
                next += 1;
            }
        }
        g.base.remap(&map, first_change);
        let old_lifts = g.lifts.len();
        g.lifts.retain_mut(|job| {
            if map[job.parent] == DEAD || g.nodes[job.parent].closed() {
                return false;
            }
            job.parent = map[job.parent];
            job.edge.to = map[job.edge.to];
            true
        });
        debug_assert!(g.deferred.is_empty());
        let mut ids = map.iter();
        g.nodes.retain_mut(|n| {
            if *ids.next().unwrap() == DEAD {
                return false;
            }
            for e in &mut n.edges {
                e.to = map[e.to];
            }
            if let Some(branches) = n.branches.as_deref_mut() {
                for b in branches {
                    b.to = map[b.to];
                }
            }
            true
        });

        if first_change == map.len() && old_lifts == g.lifts.len() {
            return map;
        }
        if g.nodes.len() < g.nodes.capacity() / 3 {
            g.nodes.shrink_to_fit();
        }
        g.pages.retain(&g.nodes);
        let fiber_bytes = g.fiber_bytes() as u64;
        let m = &mut g.metrics;
        let before = m.bytes;
        let exclusions = m.exclusions;
        let settled = (m.closed, m.refuted);
        m.closed = 0;
        m.refuted = 0;
        m.exclusions = 0;
        m.max_depth = 0;
        m.bytes = fiber_bytes
            + g.pages.charge() as u64
            + g.lifts.iter().map(|j| j.bytes() as u64).sum::<u64>();
        for n in &g.nodes {
            m.max_depth = m.max_depth.max((g.nodes[0].cap - n.cap) as u64);
            m.closed += u64::from(n.closed());
            m.refuted += u64::from(n.refuted());
            let cuts = n.edges.iter().filter(|e| g.nodes[e.to].refuted()).count();
            let branch_cuts = n
                .branch_edges()
                .iter()
                .filter(|b| g.nodes[b.to].refuted())
                .count();
            m.exclusions += (cuts + branch_cuts) as u64;
            m.bytes += (n.bytes() - cuts * Node::lift_reserve(n.cap.saturating_sub(1))) as u64;
        }
        m.open = next as u64 - m.closed;
        debug_assert!(m.closed <= settled.0 && m.refuted <= settled.1);
        m.evicted_closed = m.evicted_closed.saturating_add(settled.0 - m.closed);
        m.witnesses = m.closed - m.refuted;
        m.collections = m.collections.saturating_add(1);
        m.collected_nodes = m.collected_nodes.saturating_add((map.len() - next) as u64);
        m.collected_exclusions = m
            .collected_exclusions
            .saturating_add(exclusions - m.exclusions);
        m.reclaimed_bytes = m.reclaimed_bytes.saturating_add(before - m.bytes);
        map
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const LIMIT: usize = 1 << 20;
    fn diagonal() -> TensorF2 {
        let mut t = TensorF2::zero([4; 3]);
        for i in 0..4 {
            t.add([1 << i; 3]);
        }
        t
    }

    fn scheduler(cap: usize) -> Scheduler<'static> {
        let mut g = Snapshot::new(diagonal(), cap);
        g.nodes[0].phase = Phase::Revisit;
        Scheduler::new(g, LIMIT, None)
    }

    fn close_flat(s: &mut Scheduler<'_>, id: Id) {
        let n = &s.graph.nodes[id];
        let step = Step::Flat(1);
        sudriter_cert::verify(&n.tensor, n.cap, &step).unwrap();
        let proof = Recipe::local(&n.tensor, n.cap, &step).unwrap();
        s.settle(id, Phase::Refuted(proof));
    }

    #[test]
    fn detached_models_require_verification_and_open_orphans_are_rejected() {
        let parent = diagonal();
        let child = geometry::child(&parent, 0, 1).0;
        for (phase, accepted) in [
            (Phase::Fresh, false),
            (Phase::Witness(vec![], Origin::Local), false),
            (Phase::Witness(child.terms(), Origin::Local), true),
        ] {
            let mut g = Snapshot::new(parent.clone(), 4);
            let mut orphan = Node::new(child.clone(), 3);
            orphan.phase = phase;
            g.metrics.open += 1;
            if orphan.closed() {
                g.metrics.close(false);
            }
            g.metrics.max_depth = 1;
            g.metrics.bytes += orphan.bytes() as u64;
            g.nodes.push(orphan);
            assert_eq!(g.validate(&parent, 4, LIMIT).is_ok(), accepted);
        }
    }

    #[test]
    fn detached_cache_can_be_evicted_without_losing_a_shared_cover() {
        let mut s = scheduler(3);
        let shared = s.connect(0, 0, 1).unwrap().to;
        for x in directions(s.graph.nodes[shared].tensor.dims[0], 1) {
            let id = s.connect(shared, 0, x).unwrap().to;
            close_flat(&mut s, id);
        }
        s.settle(shared, Phase::Refuted(Recipe::Cover(0, 1)));
        let mut g = s.into_checkpoint();
        let proof = g.evidence(shared).unwrap();
        sudriter_cert::verify(&g.nodes[shared].tensor, 2, &proof).unwrap();
        let live = g.nodes.len();
        let bytes = g.metrics.bytes;
        // Detached copies depend on the very same leaves as the live cover.
        for _ in 0..128 {
            let copy = g.nodes[shared].clone();
            g.metrics.open += 1;
            g.metrics.close(true);
            g.metrics.exclusions += copy.edges.len() as u64;
            g.metrics.bytes += (copy.bytes() - copy.edges.len() * Node::lift_reserve(1)) as u64;
            g.nodes.push(copy);
        }
        g.validate(&diagonal(), 3, LIMIT).unwrap();
        Scheduler::trim_restored(&mut g, LIMIT);
        assert!(g.metrics.evicted_closed > 0 && g.metrics.evicted_closed < 128);
        assert_eq!(g.evidence(shared).unwrap(), proof);
        g.validate(&diagonal(), 3, LIMIT).unwrap();
        let mut s = Scheduler::new(g, LIMIT, None);
        assert_eq!(s.obsolete_edges, 0);
        s.postpone(0, LIMIT - s.graph.metrics.bytes as usize + 1);
        s.sweep = Some(0..0);
        assert!(s.collection_due());
        s.collect();
        let g = s.graph;
        assert_eq!(g.metrics.memory_pending, 0);
        assert_eq!(g.nodes.len(), live);
        assert_eq!(g.metrics.evicted_closed, 128);
        assert_eq!(g.metrics.bytes, bytes);
        assert_eq!(g.evidence(shared).unwrap(), proof);
        g.validate(&diagonal(), 3, LIMIT).unwrap();
    }

    #[test]
    fn destructive_windows_park_a_stalled_strategy_across_restore() {
        let mut s = scheduler(5);
        let model = s.connect(0, 0, 1).unwrap();
        let terms = s.graph.nodes[model.to].tensor.terms();
        s.candidate(model.to, terms, Origin::Local).unwrap();
        let masks = s.graph.masks(0);
        for window in 0..=STALLED_WINDOWS {
            // Simulate re-admission of the same unsuccessful open branch.
            // Its blocker is already verified and contributes no new evidence.
            s.connect(0, 0, 3).unwrap();
            s.graph.nodes[0].phase = Phase::Generate {
                axis: 0,
                h: 1,
                next: 1,
            };
            s.invalidate_cover(0, model);
            s.postpone(0, LIMIT);
            s.graph.metrics.expanded += 1;
            s.graph.metrics.cumulative_exclusions += 1;
            s.collect();
            assert_eq!(s.graph.metrics.reclaim_streak, window);
            assert_eq!(s.reclaim_paused(), window == STALLED_WINDOWS);
            assert_eq!(s.graph.masks(0), masks);
            assert_eq!(s.graph.nodes.len(), 2);
            s.schedule(0);
        }
        let g = s.into_checkpoint();
        g.validate(&diagonal(), 5, LIMIT).unwrap();
        let saved = serde_json::to_vec(&g).unwrap();
        let mut s = Scheduler::new(serde_json::from_slice(&saved).unwrap(), LIMIT, None);
        assert!(s.reclaim_paused());
        assert!(!s.graph.nodes[0].closed());
        assert_eq!(s.graph.metrics.exclusions, 0);
        s.limit *= 2;
        assert!(!s.reclaim_paused());
        assert_eq!(s.graph.metrics.reclaim_streak, 0);
    }

    #[test]
    fn retained_progress_resets_stall_but_replacing_lost_exclusions_does_not() {
        let mut s = scheduler(5);
        s.observe_pressure();
        for i in 0..4 {
            for _ in 0..STALLED_WINDOWS {
                s.observe_pressure();
            }
            assert!(s.reclaim_paused());
            let m = &mut s.graph.metrics;
            match i {
                0 => m.refuted += 1,
                1 => m.exclusions += 1,
                2 => m.root_settled += 1,
                _ => m.root_fibers += 1,
            }
            assert!(!s.reclaim_paused());
            assert_eq!(s.graph.metrics.reclaim_streak, 0);
        }
        s.graph.metrics.exclusions -= 1;
        s.observe_pressure();
        s.graph.metrics.exclusions += 1;
        s.observe_pressure();
        assert_eq!(s.graph.metrics.reclaim_streak, 2);
    }

    #[test]
    fn cancelled_branch_keeps_its_proof_cache_but_only_live_directions_exclude() {
        let mut s = scheduler(4);
        let parent = s.connect(0, 0, 1).unwrap().to;
        // Drop one open sibling before the proof to force ID remapping.
        let sibling = s.connect(parent, 0, 1).unwrap().to;
        let cached = s.connect(parent, 0, 3).unwrap().to;
        for x in directions(2, 2) {
            let leaf = s.connect(cached, 0, x).unwrap().to;
            close_flat(&mut s, leaf);
        }
        s.settle(cached, Phase::Refuted(Recipe::Cover(0, 2)));
        let proof = s.graph.evidence(cached).unwrap();
        let tensor = s.graph.nodes[cached].tensor.clone();
        sudriter_cert::verify(&tensor, 2, &proof).unwrap();

        let root_cut = s.connect(0, 0, 15).unwrap().to;
        close_flat(&mut s, root_cut);
        let live = s.connect(0, 0, 3).unwrap().to;
        s.postpone(sibling, LIMIT);
        let witness = s.graph.nodes[parent].tensor.terms();
        s.candidate(parent, witness, Origin::Local).unwrap();
        assert_eq!(s.links[sibling].live, 0);
        assert_eq!(s.graph.metrics.memory_pending, 0);
        assert_eq!(s.links[cached].live, 0);
        assert_eq!(s.graph.metrics.live_open, 2);
        assert_eq!(s.graph.metrics.open, 3);
        let masks = s.graph.masks(0);
        assert_eq!(masks.0[0], [15]);
        assert_eq!(masks.1[0], [1]);
        assert_eq!(s.graph.metrics.refuted, 4);
        assert!(s.graph.completed_fibers.insert([27; 32]));
        s.graph.metrics.root_fibers = 1;
        s.graph.metrics.bytes += Snapshot::FIBER_BYTES as u64;
        let charged = s.graph.metrics.bytes;
        s.collect();
        assert!(s.graph.metrics.bytes < charged);
        assert_eq!(s.graph.metrics.collected_nodes, 1);
        assert_eq!(s.graph.metrics.collected_exclusions, 1);
        assert_eq!(s.graph.metrics.live_open, 2);
        assert_eq!(s.graph.metrics.open, 2);
        assert_eq!(s.graph.metrics.refuted, 4);
        assert_eq!(s.graph.metrics.cumulative_refuted, 4);
        assert_eq!(s.graph.metrics.cumulative_exclusions, 4);
        assert_eq!(s.graph.metrics.root_feasible, [1, 0, 0]);
        assert_eq!(s.graph.metrics.feasible_rank, [1, 0, 0]);
        assert_eq!(s.graph.metrics.root_settled, 2);
        assert_eq!(s.graph.metrics.root_fibers, 1);
        assert_eq!(s.graph.masks(0), masks);
        assert_ne!(s.graph.nodes[0].edge(0, 3).unwrap().to, live);
        assert_eq!(s.graph.validate(&diagonal(), 4, LIMIT).unwrap(), 4);

        let mut data = vec![];
        let mut g = s
            .into_checkpoint()
            .pack("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", |b| {
                data.extend_from_slice(b);
                Ok(())
            })
            .unwrap();
        g.unpack(LIMIT, |_, offset, n| {
            Ok(data[offset as usize..][..n].to_vec())
        })
        .unwrap();
        assert_eq!(g.validate(&diagonal(), 4, LIMIT).unwrap(), 4);
        let mut s = Scheduler::new(g, LIMIT, None);
        assert!(s.graph.completed_fibers.contains(&[27; 32]));
        assert_eq!(s.graph.metrics.root_fibers, 1);
        assert_eq!(s.graph.metrics.root_settled, 2);
        assert_eq!(s.graph.metrics.feasible_rank, [1, 0, 0]);
        let live = s.graph.nodes[0].edge(0, 3).unwrap().to;
        let hits = s.graph.metrics.cache_hits;
        // Tying two diagonal coordinates and dropping a third gives the
        // same normalized quotient as doing those operations in reverse.
        let child = s.connect(live, 1, 4).unwrap().to;
        assert_eq!(s.graph.metrics.cache_hits, hits + 1);
        assert_eq!(s.graph.nodes[child].tensor, tensor);
        assert_eq!(s.graph.evidence(child).unwrap(), proof);
        assert!(s.links[child].queued().is_none());
        assert_eq!(s.graph.masks(live).0[1], [4]);
        assert_eq!(s.graph.masks(0), masks);
        assert_eq!(s.graph.metrics.cumulative_refuted, 4);
        assert_eq!(s.graph.metrics.cumulative_exclusions, 5);
        assert_eq!(s.graph.validate(&diagonal(), 4, LIMIT).unwrap(), 4);
    }

    #[test]
    fn idle_pressure_compacts_once_below_the_normal_collection_threshold() {
        let mut s = scheduler(5);
        let p = s.connect(0, 0, 1).unwrap().to;
        s.connect(p, 0, 1).unwrap();
        let live = s.connect(0, 0, 3).unwrap().to;
        s.candidate(p, s.graph.nodes[p].tensor.terms(), Origin::Local)
            .unwrap();
        let job = s.graph.lifts.pop_front().unwrap();
        s.release_lift(&job);
        s.remove(0);
        s.graph.nodes[live].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 1,
        };
        // Simulate the last reservation missing by one byte after a
        // threshold-based sweep has already raised the next watermark.
        s.next_collection = LIMIT + 1;
        let request = LIMIT - s.graph.metrics.bytes as usize + 1;
        s.postpone(live, request);
        assert!(!s.collection_due());
        s.sweep = Some(0..0);
        assert!(s.collection_due());
        s.collect();
        assert!(s.drained_collection);
        assert_eq!(s.graph.metrics.memory_pending, 0);
        let live = s.graph.nodes[0].edge(0, 3).unwrap().to;
        assert!(s.links[live].queued().is_some());
        s.graph.validate(&diagonal(), 5, LIMIT).unwrap();

        // Another small cancellation must not start a collect-and-wake loop.
        s.connect(live, 0, 1).unwrap();
        s.candidate(live, s.graph.nodes[live].tensor.terms(), Origin::Local)
            .unwrap();
        let job = s.graph.lifts.pop_front().unwrap();
        s.release_lift(&job);
        s.postpone(0, LIMIT);
        s.next_collection = LIMIT + 1;
        assert!(s.obsolete_edges > 0 && s.idle());
        assert!(!s.collection_due());
    }

    #[test]
    fn depth_priority_rekeys_ready_work_and_keeps_fifo_ages() {
        let mut s = scheduler(5);
        let a = s.connect(0, 0, 1).unwrap().to;
        let b = s.connect(a, 0, 1).unwrap().to;
        s.graph.nodes[a].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 2,
        };
        s.remove(0);
        let old = s.fifo.clone();
        let used = s.graph.metrics.bytes as usize;
        s.limit = used;
        s.update_order();
        assert!(s.depth_first);
        assert_eq!(s.ready.first().unwrap().id, b);
        assert_eq!(s.links[b].queued().unwrap().remaining_cap, 3);
        assert_eq!(s.fifo, old);
        s.limit = 3 * used;
        s.update_order();
        assert!(s.ready.iter().all(|p| p.remaining_cap == 0));
        s.remove(b);
        assert_eq!(s.ready.len(), 1);
    }

    #[test]
    fn collection_wakes_generator_remaps_lifts_and_rejects_stale_device_ids() {
        let mut s = scheduler(5);
        let p = s.connect(0, 0, 1).unwrap().to;
        let cached = s.connect(p, 0, 1).unwrap().to;
        assert_eq!(s.connect(p, 0, 2).unwrap().to, cached);
        let dead = s.connect(p, 0, 3).unwrap().to;
        let live = s.connect(0, 0, 3).unwrap().to;
        assert!(dead < live);
        for id in [cached, p] {
            s.candidate(id, s.graph.nodes[id].tensor.terms(), Origin::Local)
                .unwrap();
        }
        assert_eq!(s.graph.lifts.len(), 3);
        s.graph.nodes[live].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 1,
        };
        let limit = s.graph.metrics.bytes as usize;
        let mut s = Scheduler::new(s.graph, limit, None);
        assert!(s.connect(live, 0, 1).is_none());
        s.sweep = Some(2..5);
        s.trials = Some(3..5);
        assert!(s.collection_due());
        s.collect();
        assert_eq!(s.graph.metrics.collected_nodes, 1);
        assert_eq!(s.graph.metrics.memory_pending, 0);
        assert_eq!(s.graph.lifts.len(), 1);
        assert_eq!(s.graph.lifts[0].parent, 0);
        assert_eq!(s.sweep, Some(2..4));
        assert_eq!(s.trials, Some(3..4));
        assert_eq!(s.device_node(dead), None);
        assert_eq!(s.device_node(0), Some(0));
        assert_eq!(s.device_node(s.device_base + 2), Some(2));
        assert!(s.graph.nodes[cached].closed());
        assert!(s.links[cached].parents.is_empty());
        assert!(s.links[3].queued().is_some());
        assert_eq!(s.graph.nodes[0].edge(0, 3).unwrap().to, 3);
        s.graph.validate(&diagonal(), 5, s.limit).unwrap();
        assert!(s.connect(3, 0, 1).is_some());
        s.graph.validate(&diagonal(), 5, s.limit).unwrap();
    }

    #[test]
    fn preserved_cover_replays_after_collection_and_packed_resume() {
        let mut s = scheduler(3);
        let p = s.connect(0, 0, 1).unwrap().to;
        // A direction outside the chosen hyperplane points to a shared leaf.
        let extra = s.connect(p, 0, 2).unwrap().to;
        for x in directions(3, 1) {
            let id = s.connect(p, 0, x).unwrap().to;
            if !s.graph.nodes[id].closed() {
                let n = &s.graph.nodes[id];
                let proof = Recipe::local(&n.tensor, n.cap, &Step::Flat(0)).unwrap();
                s.settle(id, Phase::Refuted(proof));
            }
        }
        assert_eq!(extra, s.graph.nodes[p].edge(0, 1).unwrap().to);
        s.settle(p, Phase::Refuted(Recipe::Cover(0, 1)));
        let before = s.graph.evidence(p).unwrap();
        let saved = s.into_checkpoint();
        assert_eq!(saved.nodes[p].edges.len(), 4);
        assert_eq!(saved.metrics.exclusions, 5);
        assert_eq!(saved.metrics.collected_exclusions, 1);
        let mut data = vec![];
        let mut g = saved
            .pack("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", |b| {
                data.extend_from_slice(b);
                Ok(())
            })
            .unwrap();
        g.unpack(LIMIT, |_, offset, n| {
            Ok(data[offset as usize..][..n].to_vec())
        })
        .unwrap();
        g.validate(&diagonal(), 3, LIMIT).unwrap();
        let step = g.evidence(p).unwrap();
        assert_eq!(before, step);
        sudriter_cert::verify(&g.nodes[p].tensor, 2, &step).unwrap();
        let used = g.metrics.bytes;
        let s = Scheduler::new(g, LIMIT, None);
        assert_eq!(used, s.graph.metrics.bytes);
    }

    #[test]
    fn legacy_lift_reservations_released_once_and_checked_on_restore() {
        let mut s = scheduler(3);
        let child = s.connect(0, 0, 1).unwrap().to;
        let n = &s.graph.nodes[child];
        let proof = Recipe::local(&n.tensor, n.cap, &Step::Flat(0)).unwrap();
        s.settle(child, Phase::Refuted(proof));
        assert_eq!(s.connect(0, 0, 2).unwrap().to, child);
        let saved = s.graph.metrics.bytes;
        let credit = 2 * Node::lift_reserve(2) as u64;
        assert_eq!(s.graph.metrics.reclaimed_bytes, credit);
        let mut g = s.graph;
        g.release_refuted_slots = false;
        assert!(g.validate(&diagonal(), 3, LIMIT).is_err());
        g.metrics.bytes += credit;
        g.metrics.reclaimed_bytes = 0;
        g.validate(&diagonal(), 3, LIMIT).unwrap();
        let s = Scheduler::new(g, LIMIT, None);
        assert_eq!(saved, s.graph.metrics.bytes);
        assert_eq!(s.graph.metrics.reclaimed_bytes, credit);
        s.graph.validate(&diagonal(), 3, LIMIT).unwrap();
    }

    #[test]
    fn live_open_tracks_diamonds_discard_resurrection_and_root_closure() {
        let mut s = scheduler(5);
        assert_eq!((s.graph.metrics.open, s.graph.metrics.live_open), (1, 1));
        let a = s.connect(0, 0, 1).unwrap().to;
        let b = s.connect(0, 0, 3).unwrap().to;
        let shared = s.connect(a, 0, 1).unwrap().to;
        assert_eq!(s.connect(b, 0, 1).unwrap().to, shared);
        let dead_only = s.connect(a, 0, 3).unwrap().to;
        assert_eq!((s.graph.metrics.open, s.graph.metrics.live_open), (5, 5));

        // Cancelling branch `a` kills `a` and `dead_only`, keeps `shared` live via `b`.
        let model_a = s.graph.nodes[a].tensor.terms();
        s.candidate(a, model_a, Origin::Local).unwrap();
        assert_eq!(s.links[shared].live, 1);
        assert_eq!(s.links[dead_only].live, 0);
        assert_eq!((s.graph.metrics.open, s.graph.metrics.live_open), (4, 3));

        // Resurrecting the uncollected dead node via the index restores `live_open`.
        let resurrected = s.connect(b, 1, 4).unwrap().to;
        assert_eq!(resurrected, dead_only);
        assert_eq!(s.links[dead_only].live, 1);
        assert_eq!((s.graph.metrics.open, s.graph.metrics.live_open), (4, 4));

        // Dropping `b` via cover invalidation cancels `b`, `shared`, and `dead_only`.
        s.graph.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 2,
        };
        s.invalidate_cover(0, s.graph.nodes[0].edge(0, 3).unwrap());
        assert_eq!((s.graph.metrics.open, s.graph.metrics.live_open), (4, 1));

        s.collect();
        assert_eq!((s.graph.metrics.open, s.graph.metrics.live_open), (1, 1));

        let root_model = s.graph.nodes[0].tensor.terms();
        s.settle(0, Phase::Witness(root_model, Origin::Local));
        assert_eq!((s.graph.metrics.open, s.graph.metrics.live_open), (0, 0));
    }
}
