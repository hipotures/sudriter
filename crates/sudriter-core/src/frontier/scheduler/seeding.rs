//! The coordinator installs verified quotient models before scheduling covers.
//! A feasible edge blocks a refutation, but remains available for lifting.
use super::*;

impl Scheduler<'_> {
    pub(super) fn seed_orbit(
        &mut self,
        seed: &[Term],
        b: &Budget,
        exchange: &dyn Exchange,
    ) -> Result<()> {
        let root = &self.graph.nodes[0];
        let cap = root.cap;
        if seed.len() <= cap || b.expired() {
            return Ok(());
        }
        let tensor = root.tensor.clone();
        let mut result = Ok(());
        feasible_orbit(&tensor, cap, seed, b, |axis, x, raw| {
            let previous = self.graph.nodes[0].edge(axis, x);
            let Some(edge) = previous.or_else(|| self.connect(0, axis, x)) else {
                // Storage for more hints is optional. Reconsider the parent
                // using the verified directions that did fit.
                self.schedule(0);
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

    /// A model can arrive directly from a quotient worker without a useful
    /// incumbent at the root. Close the feasible input span under the group
    /// before the next admission. Linear maps of a basis suffice for the
    /// span, and each orbit still produces individual verified witnesses.
    pub(super) fn extend_inputs(&mut self, b: &Budget, exchange: &dyn Exchange) -> Result<()> {
        let [a, b_rank, _] = self.graph.metrics.feasible_rank;
        if self.transported == Some([a, b_rank]) {
            return Ok(());
        }
        let root = &self.graph.nodes[0];
        let full = root.tensor.dims[0] as u64;
        if [a, b_rank] == [full; 2] {
            self.transported = None;
            return Ok(());
        }
        let mut basis = [[0; 32]; 2];
        let inputs: Vec<_> = root
            .edges
            .iter()
            .copied()
            .filter(|e| {
                e.axis < 2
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
            if self.graph.metrics.feasible_rank[..2] == [full; 2] {
                break;
            }
        }
        let [a, b_rank, _] = self.graph.metrics.feasible_rank;
        self.transported = Some([a, b_rank]);
        Ok(())
    }

    /// Retire pending work for a disproven cover. Keep every settled edge,
    /// including the blocker. Other parents can still use a shared sibling.
    pub(super) fn invalidate_cover(&mut self, parent: Id, witness: Edge) {
        let (axis, h) = match self.graph.nodes[parent].phase {
            Phase::Generate { axis, h, .. } => (axis, h),
            _ => match self.links[parent].cursor {
                Some((axis, h, _)) => (axis, h),
                None => return,
            },
        };
        if witness.axis != axis || parity(h, witness.x) == 0 {
            return;
        }
        self.links[parent].cursor = None;
        self.graph.nodes[parent].phase = Phase::Revisit;
        let mut edges = std::mem::take(&mut self.graph.nodes[parent].edges);
        let before = edges.len();
        edges.retain(|e| {
            if e.axis != axis || parity(h, e.x) == 0 || self.graph.nodes[e.to].closed() {
                return true;
            }
            self.links[e.to]
                .parents
                .retain(|&(p, link)| p != parent || link != *e);
            if self.links[parent].live > 0 {
                self.links[e.to].live -= 1;
                if self.links[e.to].live == 0 {
                    self.cancel(e.to);
                }
            }
            false
        });
        let dropped = before - edges.len();
        self.graph.nodes[parent].edges = edges;
        if dropped != 0 {
            self.obsolete_edges += dropped;
            self.graph.base.invalidate_from(parent);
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
