//! The coordinator installs verified quotient models before scheduling covers.
//! A feasible edge blocks a refutation, but remains available for lifting.
use super::*;
use rayon::prelude::*;

impl Scheduler<'_> {
    pub(super) fn seed_orbit(
        &mut self,
        seed: &[Term],
        b: &Budget,
        exchange: &dyn Exchange,
    ) -> Result<()> {
        self.seed_at(0, seed, b, Some(exchange), &orbit::Actions::default())
    }

    fn seed_at(
        &mut self,
        parent: Id,
        seed: &[Term],
        b: &Budget,
        exchange: Option<&dyn Exchange>,
        actions: &orbit::Actions,
    ) -> Result<()> {
        let root = &self.graph.nodes[parent];
        let cap = root.cap;
        if b.expired() {
            return Ok(());
        }
        let tensor = root.tensor.clone();
        let mut result = Ok(());
        actions.visit(&tensor, cap, seed, b, |axis, x, raw| {
            if self.links[parent].live == 0 || self.graph.nodes[parent].closed() {
                return false;
            }
            let previous = self.graph.nodes[parent].edge(axis, x);
            let Some(edge) = previous.or_else(|| self.connect(parent, axis, x)) else {
                // Keep actual verified directions, never linear combinations
                // as models. Only their span matters to cover selection.
                let node = &mut self.graph.nodes[parent];
                let rows = &mut node.blockers.get_or_insert_with(Default::default)[axis];
                let mut basis = [0; 32];
                for &v in rows.iter() {
                    sudriter_cert::insert(&mut basis, v);
                }
                if sudriter_cert::insert(&mut basis, x) {
                    *rows.iter_mut().find(|v| **v == 0).unwrap() = x;
                    node.revision = node.revision.wrapping_add(1);
                    if parent == 0 {
                        self.graph.refresh_blocked(axis, self.root_basis[axis]);
                    }
                }
                self.invalidate_direction(parent, axis, x);
                self.schedule(parent);
                // Later directions in this orbit may already have a
                // reservation. Settling them can cancel many siblings.
                return true;
            };
            let child = &self.graph.nodes[edge.to];
            if matches!(child.phase, Phase::Witness(..)) {
                return true;
            }
            let (_, transport) = geometry::child(&tensor, axis, x);
            let model = transport.project(raw);
            // The orbit verified the raw quotient. Check the actual memo
            // entry too, including concision and its axis permutation.
            result = self.candidate(edge.to, model, Origin::Local);
            if result.is_err() {
                return false;
            }
            let node = &self.graph.nodes[edge.to];
            if let Phase::Witness(w, _) = &node.phase
                && let Some(exchange) = exchange
                && exchange.enabled()
                && exchange.send(
                    self.device_base + edge.to,
                    &node.tensor,
                    node.cap,
                    w.clone(),
                )
            {
                self.graph.metrics.dispatched += 1;
            }
            true
        });
        result
    }

    // Called after validating every saved tensor, edge and witness and
    // before admitting any work. A saved cursor is only an enumeration hint.
    pub(in crate::frontier) fn revalidate(&mut self) -> Result<()> {
        let budget = Budget::new(usize::MAX, Duration::from_secs(u32::MAX as u64));
        self.revalidate_with_budget(&budget)?;
        Ok(())
    }

    // At a drained barrier each entry is independently verified. An interrupted
    // pass can safely retain the prefix already applied to the live graph.
    pub(super) fn revalidate_with_budget(&mut self, budget: &Budget) -> Result<bool> {
        // A closed node cannot reopen. Only precompute immutable symmetry
        // data, in small batches. Live paths, newly settled directions and
        // the actual graph mutations still follow the original ID order.
        let open: Vec<_> = self
            .graph
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(id, n)| {
                (!n.closed() && n.cap != 0 && self.links[id].live > 0).then_some(id)
            })
            .collect();
        for batch in open.chunks(256) {
            if budget.expired() {
                return Ok(false);
            }
            let prepared: Vec<_> = batch
                .par_iter()
                .map(|&id| {
                    let n = &self.graph.nodes[id];
                    if self.links[id].live > 0
                        && !n.closed()
                        && (matches!(n.phase, Phase::Generate { .. })
                            || n.edges.iter().any(|e| !self.graph.nodes[e.to].closed()))
                        && n.edges
                            .iter()
                            .any(|e| matches!(self.graph.nodes[e.to].phase, Phase::Witness(..)))
                    {
                        orbit::Actions::prepare(&n.tensor, budget)
                    } else {
                        orbit::Actions::default()
                    }
                })
                .collect();
            for (&id, actions) in batch.iter().zip(prepared) {
                if budget.expired() {
                    return Ok(false);
                }
                if self.links[id].live == 0 {
                    continue;
                }
                let node = &self.graph.nodes[id];
                if node.closed()
                    || node.cap == 0
                    || (!matches!(node.phase, Phase::Generate { .. })
                        && !node.edges.iter().any(|e| !self.graph.nodes[e.to].closed()))
                {
                    continue;
                }
                // A legacy Waiting or Revisit node may have lost its cursor.
                // Keep a surviving cover's open prefix and all settled edges.
                let unknown = self.links[id].cursor().is_none();
                let mut basis = [[0; 32]; 3];
                let anchors: Vec<_> = node
                    .edges
                    .iter()
                    .copied()
                    .filter(|e| {
                        matches!(self.graph.nodes[e.to].phase, Phase::Witness(..))
                            && sudriter_cert::insert(&mut basis[e.axis], e.x)
                    })
                    .collect();
                if self.seed.is_some()
                    && let Some(seed) = self.projected(id)
                {
                    self.seed_at(id, &seed, budget, None, &actions)?;
                }
                for e in anchors {
                    if budget.expired() {
                        return Ok(false);
                    }
                    let t = &self.graph.nodes[id].tensor;
                    let Phase::Witness(w, _) = &self.graph.nodes[e.to].phase else {
                        unreachable!()
                    };
                    let mut raw = w.clone();
                    geometry::child(t, e.axis, e.x).1.restore(&mut raw);
                    let model = lifting::orbit_parent(t, e.axis, e.x, &raw)
                        .context("invalid quotient section during cover audit")?;
                    self.seed_at(id, &model, budget, None, &actions)?;
                }
                if unknown {
                    self.check_prefix(id);
                }
            }
        }
        Ok(!budget.expired())
    }

    // Older checkpoints can store a waiting parent without its former
    // hyperplane. Retain open edges only on a currently usable cover.
    fn check_prefix(&mut self, id: Id) {
        let node = &self.graph.nodes[id];
        if !node.edges.iter().any(|e| !self.graph.nodes[e.to].closed()) {
            return;
        }
        let (cuts, feasible) = self.graph.masks(id);
        if feasible.iter().all(Vec::is_empty) {
            return;
        }
        let keep = geometry::choose_cover(&node.tensor, node.cap, &cuts, &feasible);
        let stale = |e: &Edge| keep.is_none_or(|(a, h)| a != e.axis || parity(h, e.x) == 0);
        if node
            .edges
            .iter()
            .any(|e| stale(e) && !self.graph.nodes[e.to].closed())
        {
            self.discard_open(id, stale);
            self.schedule(id);
        }
    }

    /// A model can arrive directly from a quotient worker without a useful
    /// incumbent at the root. Close the feasible input span under the group
    /// before the next admission. Linear maps of a basis suffice for the
    /// span, and each orbit still produces individual verified witnesses.
    pub(super) fn extend_inputs(&mut self, b: &Budget, exchange: &dyn Exchange) -> Result<()> {
        let ranks = self.graph.metrics.feasible_rank;
        if self.transported == Some(ranks) {
            return Ok(());
        }
        let root = &self.graph.nodes[0];
        let full = root.tensor.dims.map(|n| n as u64);
        if ranks == full {
            self.transported = None;
            return Ok(());
        }
        let mut basis = [[0; 32]; 3];
        let inputs: Vec<_> = root
            .edges
            .iter()
            .copied()
            .filter(|e| {
                ranks[e.axis] < full[e.axis]
                    && self.graph.nodes[e.to].direction() == Direction::Feasible
                    && sudriter_cert::insert(&mut basis[e.axis], e.x)
            })
            .collect();
        for e in inputs {
            if b.expired() {
                break;
            }
            let root = &self.graph.nodes[0];
            let Phase::Witness(w, _) = &self.graph.nodes[e.to].phase else {
                unreachable!()
            };
            let mut raw = w.clone();
            geometry::child(&root.tensor, e.axis, e.x)
                .1
                .restore(&mut raw);
            let parent = lifting::orbit_parent(&root.tensor, e.axis, e.x, &raw)
                .context("cannot transport verified input witness")?;
            if parent.len() <= root.cap {
                self.candidate(0, parent, Origin::Local)?;
                break;
            }
            self.seed_orbit(&parent, b, exchange)?;
            if self.graph.metrics.feasible_rank == full {
                break;
            }
        }
        self.transported = Some(self.graph.metrics.feasible_rank);
        Ok(())
    }

    /// Retire pending work for a disproven cover. Keep every settled edge,
    /// including the blocker. Other parents can still use a shared sibling.
    pub(super) fn invalidate_cover(&mut self, parent: Id, witness: Edge) {
        self.invalidate_direction(parent, witness.axis, witness.x);
    }

    fn invalidate_direction(&mut self, parent: Id, a: usize, x: u32) {
        let (axis, h) = match self.graph.nodes[parent].phase {
            Phase::Generate { axis, h, .. } => (axis, h),
            _ => match self.links[parent].cursor() {
                Some((axis, h, _)) => (axis, h),
                None if self.links[parent].inherited_prefix => return self.check_prefix(parent),
                None => return,
            },
        };
        if a != axis || parity(h, x) == 0 {
            return;
        }
        self.discard_open(parent, |e| e.axis == axis && parity(h, e.x) != 0);
    }

    fn discard_open(&mut self, parent: Id, stale: impl Fn(&Edge) -> bool) {
        self.graph.metrics.invalidated_covers += 1;
        self.graph.nodes[parent].revision = self.graph.nodes[parent].revision.wrapping_add(1);
        self.links[parent].task_mut().cursor = None;
        self.graph.nodes[parent].phase = Phase::Revisit;
        let mut edges = std::mem::take(&mut self.graph.nodes[parent].edges);
        let before = edges.len();
        edges.retain(|e| {
            if !stale(e) || self.graph.nodes[e.to].closed() {
                return true;
            }
            self.links[e.to]
                .parents
                .retain(|&(p, link)| p != parent || link != *e);
            if self.links[parent].live > 0 {
                self.links[e.to].live -= 1;
                if self.links[e.to].live == 0 {
                    self.graph.metrics.live_open -= 1;
                    self.cancel(e.to);
                }
            }
            false
        });
        let dropped = before - edges.len();
        self.graph.nodes[parent].edges = edges;
        if dropped != 0 {
            self.obsolete_edges += dropped;
            self.release(dropped * Node::edge_bytes(self.graph.nodes[parent].cap - 1));
        }
    }

    pub(super) fn record_fiber(&mut self, job: &LiftJob, chunk: &Chunk) {
        if job.parent != 0 || chunk.next.is_some() {
            return;
        }
        // A Gray suffix can finish a previous slice. Disjoint windows of
        // a >64-term model are only a heuristic unless a model was found.
        if chunk.one_slot.is_none()
            && chunk.model.is_none()
            && (job.terms.len() > 64 || chunk.residual == usize::MAX)
        {
            return;
        }
        let key = fiber_id(
            &self.graph.nodes[0].tensor,
            job.edge.axis,
            job.edge.x,
            &job.terms,
        );
        if self.graph.completed_fibers.insert(key) {
            // The job is complete. Its reservation (or, for an unreserved
            // job, its charge about to be released) pays for this digest.
            if let Some(slot) = job.slot {
                let fresh = self
                    .graph
                    .retired_slots
                    .insert((job.edge.axis, job.edge.x, slot));
                debug_assert!(fresh);
            } else {
                debug_assert!(job.bytes() >= Snapshot::FIBER_BYTES);
                self.graph.metrics.bytes += Snapshot::FIBER_BYTES as u64;
            }
            self.graph.metrics.root_fibers += 1;
        }
    }
}
