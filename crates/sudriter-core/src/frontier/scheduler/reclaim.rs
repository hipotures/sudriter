//! Keep the live proof DAG and the immutable cache of refuted quotients.
//! Only the coordinator runs this, with no outstanding CPU completions.
use super::*;

const DEAD: Id = usize::MAX;

impl Scheduler<'_> {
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
                self.links[p.id].queued = Some(p);
                p
            })
            .collect();
    }

    pub(super) fn obsolete(node: &Node) -> usize {
        match node.phase {
            Phase::Refuted(Recipe::Cover(a, _)) => node
                .edges
                .len()
                .saturating_sub(1usize << (node.tensor.dims[a] - 1)),
            Phase::Refuted(_) | Phase::Witness(..) => node.edges.len(),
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
        self.obsolete_edges > 0
            && (used >= self.next_collection
                || (self.graph.metrics.memory_pending != 0 && self.next_collection == high)
                || (used >= high && self.obsolete_edges >= self.limit / 32 / EDGE_BYTES)
                // Dead edges can pin whole subtrees. Their count can be
                // small even if removing them would free substantial room.
                || (!self.drained_collection && self.drained_under_pressure()))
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
        self.index.retain(|_, bucket| {
            bucket.retain_mut(|id| {
                *id = map[*id];
                *id != DEAD
            });
            !bucket.is_empty()
        });
        let mut ids = map.iter();
        self.links.retain(|_| *ids.next().unwrap() != DEAD);
        self.ready.clear();
        self.fifo.clear();
        for (id, link) in self.links.iter_mut().enumerate() {
            link.parents.retain_mut(|(p, edge)| {
                *p = map[*p];
                edge.to = id;
                *p != DEAD && !self.graph.nodes[*p].closed()
            });
            if let Some(p) = &mut link.queued {
                p.id = id;
                self.ready.insert(*p);
                self.fifo.insert((p.age, id));
            }
        }
        self.deferred = std::mem::take(&mut self.deferred)
            .into_iter()
            .filter_map(|(cost, old)| (map[old] != DEAD).then_some((cost, map[old])))
            .collect();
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

    pub(in crate::frontier) fn into_checkpoint(mut self) -> Snapshot {
        if self.obsolete_edges != 0 {
            // The runtime queues will be dropped. Only compact the snapshot.
            self.prune();
        }
        self.graph
    }

    fn prune(&mut self) -> Vec<Id> {
        debug_assert!(!self.graph.nodes[0].closed());
        self.obsolete_edges = 0;
        let g = &mut self.graph;
        let mut first_change = g.nodes.len();
        for (id, n) in g.nodes.iter_mut().enumerate() {
            if Self::obsolete(n) == 0 {
                continue;
            }
            first_change = first_change.min(id);
            match n.phase {
                Phase::Refuted(Recipe::Cover(a, h)) => {
                    n.edges.retain(|e| e.axis == a && parity(e.x, h) == 1)
                }
                Phase::Refuted(_) | Phase::Witness(..) => n.edges.clear(),
                _ => unreachable!(),
            }
            n.edges.shrink_to_fit();
        }

        // The root retains every direct edge, including feasible directions
        // that rule out a cover. Open descendants keep their exact prefixes.
        // Quotient axes strictly shrink, so this traversal visits a node at
        // most once regardless of incoming edges or allocation order.
        fn mark(nodes: &[Node], map: &mut [Id], id: Id) {
            if map[id] != DEAD {
                return;
            }
            map[id] = 0;
            for e in &nodes[id].edges {
                mark(nodes, map, e.to);
            }
        }
        let mut map = vec![DEAD; g.nodes.len()];
        mark(&g.nodes, &mut map, 0);
        // A model or shorter proof can cancel an entire ancestor branch.
        // Its refutations still hold for their exact tensor and cap. Keep
        // them and their recipe premises in the hash index for future hits.
        // No detached refutation can exclude a parent direction until an
        // actual quotient edge has been matched against that cached tensor.
        for (id, node) in g.nodes.iter().enumerate() {
            if node.refuted() {
                mark(&g.nodes, &mut map, id);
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
        g.base.invalidate_from(first_change);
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
            true
        });

        let fiber_bytes = g.fiber_bytes() as u64;
        let m = &mut g.metrics;
        let before = m.bytes;
        let exclusions = m.exclusions;
        let refutations = m.refuted;
        m.closed = 0;
        m.refuted = 0;
        m.exclusions = 0;
        m.max_depth = 0;
        m.bytes = fiber_bytes + g.lifts.iter().map(|j| j.bytes() as u64).sum::<u64>();
        for n in &g.nodes {
            m.max_depth = m.max_depth.max((g.nodes[0].cap - n.cap) as u64);
            m.closed += u64::from(n.closed());
            m.refuted += u64::from(n.refuted());
            let cuts = n.edges.iter().filter(|e| g.nodes[e.to].refuted()).count();
            m.exclusions += cuts as u64;
            m.bytes += (n.bytes() - cuts * Node::lift_reserve(n.cap.saturating_sub(1))) as u64;
        }
        m.open = next as u64 - m.closed;
        debug_assert_eq!(m.refuted, refutations);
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
    fn detached_models_and_unresolved_nodes_are_not_cache_entries() {
        let parent = diagonal();
        let child = geometry::child(&parent, 0, 1).0;
        for phase in [Phase::Fresh, Phase::Witness(child.terms(), Origin::Local)] {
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
            assert!(g.validate(&parent, 4, LIMIT).is_err());
        }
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
        assert!(s.links[child].queued.is_none());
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
        assert!(s.links[live].queued.is_some());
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
        assert_eq!(s.links[b].queued.unwrap().remaining_cap, 3);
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
        let dead = s.connect(p, 0, 1).unwrap().to;
        assert_eq!(s.connect(p, 0, 2).unwrap().to, dead);
        let live = s.connect(0, 0, 3).unwrap().to;
        assert!(dead < live);
        for id in [dead, p] {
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
        s.sweep = Some(2..4);
        s.trials = Some(3..4);
        assert!(s.collection_due());
        s.collect();
        assert_eq!(s.graph.metrics.collected_nodes, 1);
        assert_eq!(s.graph.metrics.memory_pending, 0);
        assert_eq!(s.graph.lifts.len(), 1);
        assert_eq!(s.graph.lifts[0].parent, 0);
        assert_eq!(s.sweep, Some(2..3));
        assert_eq!(s.trials, Some(2..3));
        assert_eq!(s.device_node(dead), None);
        assert_eq!(s.device_node(0), Some(0));
        assert_eq!(s.device_node(s.device_base + 2), Some(2));
        assert!(s.links[2].queued.is_some());
        assert_eq!(s.graph.nodes[0].edge(0, 3).unwrap().to, 2);
        s.graph.validate(&diagonal(), 5, s.limit).unwrap();
        assert!(s.connect(2, 0, 1).is_some());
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
}
