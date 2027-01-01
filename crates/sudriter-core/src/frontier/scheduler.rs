use super::{graph::*, *};
use anyhow::Context;
use std::{
    cmp::Reverse,
    collections::{BTreeSet, HashMap},
    hash::{DefaultHasher, Hash, Hasher},
    sync::{Arc, atomic::AtomicBool, mpsc},
    time::Duration,
};

/// An input and cap have a single monotone set of *proved* exclusions.
/// A memoized result never assumes an exclusion supplied by a caller.
fn key(t: &TensorF2, cap: usize) -> u64 {
    let mut h = DefaultHasher::new();
    (t.dims, &t.bits, cap).hash(&mut h);
    h.finish()
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
struct Priority {
    normal: bool,
    gap: usize,
    volume: usize,
    density: Reverse<usize>,
    age: u64,
    id: Id,
}

#[derive(Default)]
struct Links {
    parents: Vec<(Id, Edge)>,
    live: usize,
    queued: Option<Priority>,
    running: bool,
    retry: bool,
    restored_closed: bool,
    cancel: Arc<AtomicBool>,
}

pub(super) struct Scheduler<'a> {
    pub graph: Snapshot,
    links: Vec<Links>,
    index: HashMap<u64, Vec<Id>>,
    ready: BTreeSet<Priority>,
    fifo: BTreeSet<(u64, Id)>,
    limit: usize,
    // Nodes unable to grow keep their cursor in the graph. Retry only when
    // enough space has been released, or after a resume with a larger limit.
    deferred: BTreeSet<(usize, Id)>,
    // At most one overflow alternative per edge. Stop accepting additional
    // device models while these slots are in use, including by in-flight jobs.
    overflow: usize,
    seed: Option<&'a [Term]>,
}

enum Work {
    Explore {
        revision: u64,
        fresh: bool,
        excluded: [Vec<u32>; 3],
        blocked: [Vec<u32>; 3],
        bans: Vec<(u8, u32, Step)>,
    },
    Lift(LiftJob),
}
enum Update {
    Local(u64, RuleOutcome, Option<(usize, u32)>, bool),
    Lift(LiftJob, lifting::Chunk),
}
struct Completion {
    id: Id,
    update: Update,
    stats: Arc<Counters>,
}

impl Work {
    fn perform(self, id: Id, mut s: NodeState, b: Budget, exchange: &dyn Exchange) -> Completion {
        let start = Instant::now();
        let update = match self {
            Self::Explore {
                revision,
                fresh,
                excluded,
                blocked,
                bans,
            } => {
                let result = if fresh {
                    rules::solve(&mut s, &b)
                } else {
                    rules::revisit(&s, &b, EventMask::EXCLUSION_ADDED, &bans)
                };
                let cover = if matches!(result, RuleOutcome::Open) && s.cap() > 0 {
                    geometry::choose_cover(s.tensor(), &excluded, &blocked)
                } else {
                    None
                };
                Update::Local(revision, result, cover, b.expired())
            }
            Self::Lift(job) => {
                let chunk = measured(
                    &b,
                    RuleId::Lift,
                    || {
                        lifting::lift_chunk(
                            s.tensor(),
                            job.edge.axis,
                            job.edge.x,
                            &job.terms,
                            s.cap(),
                            job.offset,
                            &b,
                        )
                    },
                    |_| false,
                );
                Update::Lift(job, chunk)
            }
        };
        let calls = b.stats.calls.iter().map(|x| x.load(Relaxed)).sum();
        exchange.observe(
            start,
            Instant::now(),
            u64::from(matches!(update, Update::Local(..))),
            calls,
        );
        Completion {
            id,
            update,
            stats: b.stats,
        }
    }
}

impl<'a> Scheduler<'a> {
    pub(super) fn new(graph: Snapshot, limit: usize, seed: Option<&'a [Term]>) -> Self {
        let mut s = Self {
            overflow: graph
                .lifts
                .iter()
                .filter(|j| j.slot == Some(LiftSlot::Alternate))
                .count(),
            graph,
            limit,
            seed,
            deferred: Default::default(),
            links: vec![],
            index: HashMap::new(),
            ready: BTreeSet::new(),
            fifo: BTreeSet::new(),
        };
        for (id, node) in s.graph.nodes.iter_mut().enumerate() {
            // Waiting is local to one invocation. A resumed leaf may have
            // missed its entire pass, and a parent must re-evaluate its cuts.
            if matches!(node.phase, Phase::Waiting) {
                node.phase = if node.edges.is_empty() {
                    Phase::Fresh
                } else {
                    Phase::Revisit
                };
            }
            s.index
                .entry(key(&node.tensor, node.cap))
                .or_default()
                .push(id);
            s.links.push(Links {
                restored_closed: node.closed(),
                ..Default::default()
            });
        }
        for (parent, node) in s.graph.nodes.iter().enumerate() {
            for &edge in &node.edges {
                s.links[edge.to].parents.push((parent, edge));
            }
        }
        s.attach(0);
        while let Some((parent, edge)) = s.graph.deferred.pop_front() {
            if let Phase::Witness(w, origin) = &s.graph.nodes[edge.to].phase {
                s.enqueue_lift(parent, edge, w.clone(), *origin, LiftSlot::Primary);
            }
        }
        s
    }
    fn attach(&mut self, id: Id) {
        self.links[id].live += 1;
        if self.links[id].live > 1 || self.graph.nodes[id].closed() {
            return;
        }
        let link = &mut self.links[id];
        if link.cancel.load(Relaxed) {
            link.cancel = Arc::default()
        }
        self.schedule(id);
        for i in 0..self.graph.nodes[id].edges.len() {
            self.attach(self.graph.nodes[id].edges[i].to);
        }
    }
    fn cancel(&mut self, id: Id) {
        self.links[id].cancel.store(true, Relaxed);
        self.remove(id);
        for i in 0..self.graph.nodes[id].edges.len() {
            let child = self.graph.nodes[id].edges[i].to;
            self.links[child].live -= 1;
            if self.links[child].live == 0 && !self.graph.nodes[child].closed() {
                self.cancel(child);
            }
        }
    }
    fn remove(&mut self, id: Id) {
        if let Some(p) = self.links[id].queued.take() {
            self.graph.nodes[id].queued_at = None;
            self.fifo.remove(&(p.age, id));
            self.ready.remove(&p);
        }
    }
    fn schedule(&mut self, id: Id) {
        self.remove(id);
        let node = &self.graph.nodes[id];
        if self.links[id].live == 0
            || self.links[id].running
            || node.closed()
            || matches!(node.phase, Phase::Waiting)
        {
            return;
        }
        let d = node.tensor.dims;
        let cuts = node
            .edges
            .iter()
            .filter(|e| self.graph.nodes[e.to].refuted())
            .count();
        let p = Priority {
            normal: !matches!(node.phase, Phase::Revisit),
            gap: node.cap.saturating_sub(*d.iter().max().unwrap()),
            volume: d.iter().product(),
            density: Reverse(1024 * cuts / node.edges.len().max(1)),
            age: node.queued_at.unwrap_or(self.graph.sequence),
            id,
        };
        if node.queued_at.is_none() {
            self.graph.nodes[id].queued_at = Some(p.age);
            self.graph.sequence += 1;
        }
        self.links[id].queued = Some(p);
        self.ready.insert(p);
        self.fifo.insert((p.age, id));
    }
    fn room(&mut self, bytes: usize) -> bool {
        if bytes <= self.limit.saturating_sub(self.graph.metrics.bytes as usize) {
            true
        } else {
            self.graph.metrics.limited += 1;
            false
        }
    }

    fn postpone(&mut self, id: Id, bytes: usize) {
        self.remove(id);
        self.deferred.insert((bytes, id));
    }
    fn release(&mut self, bytes: usize) {
        self.graph.metrics.bytes -= bytes as u64;
        while let Some(&(cost, id)) = self.deferred.first() {
            if cost > self.limit.saturating_sub(self.graph.metrics.bytes as usize) {
                break;
            }
            self.deferred.pop_first();
            self.schedule(id);
        }
    }

    /// The hash is only a bucket selector. Full bits must agree, including
    /// on a cache hit that will be used to construct a certificate.
    pub(super) fn connect(&mut self, parent: Id, axis: usize, x: u32) -> Option<Edge> {
        let node = &self.graph.nodes[parent];
        let cap = node.cap - 1;
        let (tensor, _) = geometry::child(&node.tensor, axis, x);
        let edge_bytes = Node::edge_bytes(cap);
        let hash = key(&tensor, cap);
        let found = self
            .index
            .get(&hash)
            .and_then(|bucket| {
                bucket.iter().find(|&&id| {
                    self.graph.nodes[id].cap == cap && self.graph.nodes[id].tensor == tensor
                })
            })
            .copied();
        let to = if let Some(id) = found {
            if !self.room(edge_bytes) {
                self.postpone(parent, edge_bytes);
                return None;
            }
            self.graph.metrics.cache_hits += 1;
            id
        } else {
            let child = Node::new(tensor, cap);
            let charge = child.bytes() + edge_bytes;
            // Keep some additional space for local proof recipes.
            let reserve = (self.limit / 32).min(1 << 20);
            if !self.room(charge + reserve) {
                self.postpone(parent, charge + reserve);
                return None;
            }
            let id = self.graph.nodes.len();
            self.index.entry(hash).or_default().push(id);
            self.graph.metrics.open += 1;
            self.graph.metrics.bytes += child.bytes() as u64;
            self.graph.metrics.max_depth = self
                .graph
                .metrics
                .max_depth
                .max((self.graph.nodes[0].cap - cap) as u64);
            self.graph.nodes.push(child);
            self.links.push(Links::default());
            id
        };
        let e = Edge { axis, x, to };
        self.graph.metrics.bytes += edge_bytes as u64;
        self.graph.nodes[parent].edges.push(e);
        self.links[to].parents.push((parent, e));
        self.attach(to);
        if self.graph.nodes[to].closed() {
            self.propagate(parent, e)
        }
        Some(e)
    }

    fn enqueue_lift(
        &mut self,
        parent: Id,
        edge: Edge,
        mut terms: Vec<Term>,
        origin: Origin,
        kind: LiftSlot,
    ) {
        if self.graph.nodes[parent].closed() || self.links[parent].live == 0 {
            return;
        }
        let (_, transform) = geometry::child(&self.graph.nodes[parent].tensor, edge.axis, edge.x);
        transform.restore(&mut terms);
        let slot = match kind {
            LiftSlot::Primary => Some(LiftSlot::Primary),
            LiftSlot::Alternate if self.room(LiftJob::charge(terms.len())) => None,
            LiftSlot::Alternate => {
                self.overflow += 1;
                Some(LiftSlot::Alternate)
            }
        };
        let job = LiftJob {
            parent,
            edge,
            terms,
            offset: 0,
            origin,
            slot,
        };
        self.graph.metrics.bytes += job.bytes() as u64;
        self.graph.lifts.push_back(job);
    }
    fn release_lift(&mut self, job: &LiftJob) {
        if job.slot == Some(LiftSlot::Alternate) {
            self.overflow -= 1;
        }
        self.release(job.bytes());
    }
    fn propagate(&mut self, parent: Id, e: Edge) {
        if self.graph.nodes[e.to].refuted() {
            self.graph.metrics.exclusions += 1
        }
        if self.graph.nodes[parent].closed() {
            return;
        }
        if let Phase::Witness(w, origin) = &self.graph.nodes[e.to].phase {
            self.enqueue_lift(parent, e, w.clone(), *origin, LiftSlot::Primary);
        }
        let p = &mut self.graph.nodes[parent];
        p.revision = p.revision.wrapping_add(1);
        p.phase = Phase::Revisit;
        self.schedule(parent);
    }
    pub(super) fn settle(&mut self, id: Id, phase: Phase) {
        if self.graph.nodes[id].closed() || self.links[id].live == 0 {
            return;
        }
        let old = self.graph.nodes[id].bytes();
        let previous = std::mem::replace(&mut self.graph.nodes[id].phase, phase);
        let delta = self.graph.nodes[id].bytes() - old;
        // A terminal answer is returned directly, never checkpointed.
        if id != 0 && !self.room(delta) {
            self.graph.nodes[id].phase = previous;
            self.postpone(id, delta);
            return;
        }
        self.graph.metrics.bytes += delta as u64;
        self.graph.metrics.closed += 1;
        self.graph.metrics.open -= 1;
        if id == 0 {
            self.remove(id);
            // The common stop token cancels the entire graph in constant time.
            return;
        }
        self.cancel(id);
        for i in 0..self.links[id].parents.len() {
            let (parent, e) = self.links[id].parents[i];
            self.propagate(parent, e);
        }
    }

    /// Project a verified root seed through exactly the maps on a live path.
    /// No restriction inferred at a parent is imposed on the child.
    fn projected(&self, id: Id) -> Option<Vec<Term>> {
        if id == 0 {
            return self.seed.map(|v| v.to_vec());
        }
        let &(p, e) = self.links[id]
            .parents
            .iter()
            .find(|(p, _)| self.links[*p].live > 0 && !self.graph.nodes[*p].closed())?;
        let t = &self.graph.nodes[p].tensor;
        let mut terms = self.projected(p)?;
        let rows = sudriter_cert::quotient_map(t.dims[e.axis], e.x);
        for term in &mut terms {
            term[e.axis] = sudriter_cert::image(&rows, term[e.axis])
        }
        terms.retain(|v| !v.contains(&0));
        Some(geometry::child(t, e.axis, e.x).1.project(terms))
    }
    fn send(&mut self, id: Id, exchange: &dyn Exchange) {
        if !exchange.enabled() {
            return;
        }
        let node = &self.graph.nodes[id];
        let mut seed = node.tensor.terms();
        if let Some(projected) = self.projected(id)
            && projected.len() < seed.len()
            && node.tensor.verified(&projected)
        {
            seed = projected;
        }
        if exchange.send(id, &node.tensor, node.cap, seed) {
            self.graph.metrics.dispatched += 1;
        }
    }

    /// Generate just one missing edge. Previously closed edges are reused
    /// even if a different hyperplane has become cheaper.
    fn generate(&mut self, id: Id, axis: usize, h: u32, mut next: u32, exchange: &dyn Exchange) {
        let n = self.graph.nodes[id].tensor.dims[axis];
        while next < 1 << n {
            if parity(next, h) == 1 && self.graph.nodes[id].edge(axis, next).is_none() {
                let Some(e) = self.connect(id, axis, next) else {
                    return;
                };
                if !self.graph.nodes[e.to].closed()
                    && (self.graph.metrics.expanded < 16
                        || self.graph.metrics.expanded.is_multiple_of(16))
                {
                    self.send(e.to, exchange)
                }
                // Cache hits on a solved child have already queued a revisit.
                if matches!(self.graph.nodes[id].phase, Phase::Generate { .. }) {
                    self.graph.nodes[id].phase = Phase::Generate {
                        axis,
                        h,
                        next: next + 1,
                    };
                    self.schedule(id);
                }
                return;
            }
            next += 1;
        }
        let node = &self.graph.nodes[id];
        if directions(n, h).iter().all(|&x| {
            node.edge(axis, x)
                .is_some_and(|e| self.graph.nodes[e.to].refuted())
        }) {
            if id == 0 && !self.graph.cover_fits(id, axis, h) {
                self.graph.metrics.proof_limits += 1;
                self.graph.nodes[id].phase = Phase::Waiting;
                return;
            }
            self.settle(id, Phase::Refuted(Recipe::Cover(axis, h)));
        } else {
            self.graph.nodes[id].phase = Phase::Waiting;
        }
    }

    fn work(&mut self, turn: u64, exchange: &dyn Exchange) -> Result<Option<(Id, Work)>> {
        if turn.is_multiple_of(4) || self.ready.is_empty() {
            while let Some(job) = self.graph.lifts.pop_front() {
                if self.links[job.parent].live > 0 && !self.graph.nodes[job.parent].closed() {
                    return Ok(Some((job.parent, Work::Lift(job))));
                }
                self.release_lift(&job);
            }
        }
        let Some(p) = self.ready.first().copied() else {
            return Ok(None);
        };
        let id = if p.normal && turn % 16 == 15 {
            self.fifo.first().unwrap().1
        } else {
            p.id
        };
        self.remove(id);
        if self.links[id].restored_closed {
            self.graph.metrics.reopened += 1;
            anyhow::bail!("restored closed node was readmitted");
        }
        let node = &self.graph.nodes[id];
        if let Phase::Generate { axis, h, next } = node.phase {
            self.generate(id, axis, h, next, exchange);
            return Ok(None);
        }
        debug_assert!(!node.closed());
        let fresh = matches!(node.phase, Phase::Fresh);
        let (excluded, blocked) = self.graph.masks(id);
        if id == 0 && exchange.enabled() {
            exchange.exclude(excluded.clone())
        }
        let mut bans = Vec::new();
        if !fresh && sudriter_cert::valid_classes(&node.tensor) && node.cap < node.tensor.bits.len()
        {
            let mut fuel = ProofBudget::default();
            for &e in &node.edges {
                if e.axis < 2 && self.graph.nodes[e.to].refuted() {
                    let Ok(p) = self.graph.premise(id, e, 0, &mut fuel) else {
                        break;
                    };
                    bans.push((e.axis as u8, e.x, p));
                }
            }
        }
        self.links[id].running = true;
        Ok(Some((
            id,
            Work::Explore {
                revision: node.revision,
                fresh,
                excluded,
                blocked,
                bans,
            },
        )))
    }
    fn candidate(&mut self, id: Id, mut w: Vec<Term>, origin: Origin) -> Result<()> {
        let Some(node) = self.graph.nodes.get(id) else {
            return Ok(());
        };
        if self.links[id].live == 0 || w.len() > node.cap || !node.tensor.verified(&w) {
            return Ok(());
        }
        ensure!(!node.refuted(), "conflicting model for a refuted quotient");
        w.sort_unstable();
        w.shrink_to_fit();
        if let Phase::Witness(old, _) = &node.phase {
            if *old != w {
                for i in 0..self.links[id].parents.len() {
                    let (p, edge) = self.links[id].parents[i];
                    self.enqueue_lift(p, edge, w.clone(), origin, LiftSlot::Alternate);
                }
            }
        } else {
            self.settle(id, Phase::Witness(w, origin));
        }
        Ok(())
    }
    fn finish(&mut self, c: Completion, exchange: &dyn Exchange, expired: bool) -> Result<()> {
        let id = c.id;
        self.graph.totals.include(&c.stats);
        let skip = self.links[id].live == 0 || self.graph.nodes[id].closed();
        match c.update {
            Update::Lift(mut job, chunk) => {
                let origin = job.origin;
                if chunk.residual != usize::MAX {
                    self.graph.metrics.lifted += 1;
                    exchange.lift(chunk.residual);
                    if job.offset == 0 && origin == Origin::Device {
                        self.graph.metrics.gpu_lifts += 1;
                    }
                    if chunk.model.is_some() {
                        self.graph.metrics.lift_hits += 1;
                    }
                }
                if let Some(offset) = chunk.next
                    && !skip
                {
                    job.offset = offset;
                    self.graph.lifts.push_back(job);
                } else {
                    self.release_lift(&job);
                }
                if let Some(model) = chunk.model
                    && !skip
                {
                    self.candidate(id, model, origin)?
                }
            }
            Update::Local(revision, outcome, cover, timed_out) => {
                self.links[id].running = false;
                if skip {
                    return Ok(());
                }
                self.graph.metrics.expanded += 1;
                let node = &self.graph.nodes[id];
                match outcome {
                    RuleOutcome::Open => {
                        if !expired && node.revision == revision {
                            if timed_out && !self.links[id].retry {
                                // Give a slow pass one longer slice. Never
                                // loop on an exhausted local allocation.
                                self.links[id].retry = true;
                                self.schedule(id);
                                return Ok(());
                            }
                            self.links[id].retry = false;
                            if timed_out && cover.is_none() {
                                // Keep Fresh/Revisit for the next invocation.
                                // A new child result can also wake this node.
                                return Ok(());
                            }
                            self.graph.nodes[id].phase =
                                cover.map_or(Phase::Waiting, |(axis, h)| Phase::Generate {
                                    axis,
                                    h,
                                    next: 1,
                                });
                        }
                        self.schedule(id)
                    }
                    RuleOutcome::Excluded(p) => {
                        if let Some(recipe) = Recipe::local(&node.tensor, node.cap, &p) {
                            self.settle(id, Phase::Refuted(recipe));
                        } else {
                            self.graph.metrics.proof_limits += 1;
                            self.graph.nodes[id].phase = Phase::Waiting;
                        }
                    }
                    RuleOutcome::Model(w) => self.candidate(id, w, Origin::Local)?,
                }
            }
        }
        Ok(())
    }

    pub(super) fn run(
        &mut self,
        state: &FrontierState,
        b: &Budget,
        pool: &rayon::ThreadPool,
        exchange: &dyn Exchange,
    ) -> Result<()> {
        self.graph.metrics.idle = false;
        if let Some((dims, actions)) = self.graph.root_pass {
            let _ = b.stats.root_pass.set(rules::RootPass::from_saved(
                dims,
                self.graph.nodes[0].cap,
                actions,
            ));
        }
        let root = &self.graph.nodes[0];
        if matches!(root.phase, Phase::Fresh) {
            let start = Instant::now();
            let mut s = NodeState::new(root.tensor.clone(), root.cap);
            let result = pool.install(|| rules::solve(&mut s, b));
            exchange.observe(
                start,
                Instant::now(),
                1,
                b.stats.calls.iter().map(|n| n.load(Relaxed)).sum(),
            );
            self.graph.metrics.expanded += 1;
            self.graph.root_pass = b.stats.root_pass.get().map(rules::RootPass::saved);
            if !matches!(result, RuleOutcome::Open) {
                self.graph.metrics.closed = 1;
                self.graph.metrics.open = 0;
                return exchange.decide(result);
            }
            if b.expired() {
                return Ok(());
            }
            if let Some(lower) = pool.install(move || s.checked_root_lower()) {
                b.stats.root_lower.fetch_max(lower as u64, Relaxed);
            }
            self.graph.nodes[0].phase = Phase::Revisit;
            self.schedule(0);
        } else {
            // Recompute the root flattening bound in the caller's coordinates
            // without re-running a solved quotient or its proof search.
            let ranks = measured(
                b,
                RuleId::Concision,
                || root.tensor.ranks(),
                |r| r.iter().any(|&v| v > root.cap),
            );
            if let Some(axis) = ranks.iter().position(|&n| n > root.cap) {
                return exchange.decide(RuleOutcome::Excluded(Step::Flat(axis as u8)));
            }
            b.stats
                .root_lower
                .fetch_max(*ranks.iter().max().unwrap() as u64, Relaxed);
        }
        if exchange.enabled() {
            exchange.exclude(self.graph.masks(0).0);
            self.send(0, exchange);
        }
        state.publish(&self.graph);
        let workers = pool.current_num_threads();
        let mut active = 0;
        let mut last_update = Instant::now();
        let (tx, rx) = mpsc::channel();
        pool.in_place_scope(|scope| -> Result<()> {
            loop {
                let expired = b.expired();
                if !expired && !self.graph.nodes[0].closed() {
                    if exchange.enabled() {
                        for _ in 0..8 {
                            if self.overflow != 0 {
                                break;
                            }
                            let Some(Incoming { id, terms, posted }) = exchange.receive() else {
                                break;
                            };
                            self.graph.metrics.candidates += 1;
                            self.graph.metrics.dispatched += posted;
                            self.candidate(id, terms, Origin::Device)?;
                        }
                    }
                    // Bound outstanding tasks and return to promotion after
                    // each small set of admissions. No GPU event gates a job.
                    for _ in 0..workers * 2 {
                        if active >= workers || self.graph.nodes[0].closed() || b.expired() {
                            break;
                        }
                        self.graph.turn += 1;
                        let Some((id, work)) = self.work(self.graph.turn, exchange)? else {
                            if self.ready.is_empty() && self.graph.lifts.is_empty() {
                                break;
                            }
                            continue;
                        };
                        let node = &self.graph.nodes[id];
                        let s = NodeState::new(node.tensor.clone(), node.cap);
                        let mut local = b.clone();
                        local.stats = Arc::default();
                        local.branch_stop = Some(self.links[id].cancel.clone());
                        let gap = node
                            .cap
                            .saturating_sub(*node.tensor.dims.iter().max().unwrap());
                        // A bounded pass lets other leaves advance even if
                        // a nested exact search consumes its entire slice.
                        let scale = if gap <= 5 { 4 } else { 1 };
                        local.nodes = if matches!(work, Work::Lift(_)) {
                            local.nodes.clamp(1, 16384)
                        } else {
                            local.nodes.min(8192 * scale)
                        };
                        let millis = if self.links[id].retry { 128 } else { 32 };
                        let slice = Duration::from_millis(millis * scale as u64);
                        let sender = tx.clone();
                        active += 1;
                        scope.spawn(move |_| {
                            let result =
                                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                                    // Queueing time belongs only to the global budget.
                                    local.until = local.until.min(Instant::now() + slice);
                                    work.perform(id, s, local, exchange)
                                }));
                            let _ = sender.send(result);
                        });
                    }
                }
                // The winner asks both engines to stop before the scope
                // waits for in-flight subproblems to notice cancellation.
                match &self.graph.nodes[0].phase {
                    Phase::Witness(w, _) => return exchange.decide(RuleOutcome::Model(w.clone())),
                    Phase::Refuted(_) => {
                        return exchange.decide(RuleOutcome::Excluded(self.graph.evidence(0)?));
                    }
                    _ => (),
                }
                self.graph.metrics.idle =
                    active == 0 && self.ready.is_empty() && self.graph.lifts.is_empty();
                if last_update.elapsed() >= Duration::from_millis(100) {
                    state.publish(&self.graph);
                    last_update = Instant::now();
                }
                if active == 0 {
                    if expired {
                        break;
                    }
                    if self.ready.is_empty() && self.graph.lifts.is_empty() {
                        let _ = b.stats.reduction_open.set(Instant::now());
                        if !exchange.enabled() {
                            break;
                        }
                        // A finite search can exhaust all covers. Leave room
                        // for further models without spinning an idle core.
                        std::thread::park_timeout(Duration::from_millis(1));
                    }
                    continue;
                }
                let done = rx
                    .recv()
                    .context("frontier worker disconnected")?
                    .map_err(|_| anyhow::anyhow!("frontier worker panicked"))?;
                active -= 1;
                self.finish(done, exchange, b.expired())?;
            }
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Offline;
    impl Exchange for Offline {
        fn decide(&self, _: RuleOutcome) -> Result<()> {
            unreachable!()
        }
        fn enabled(&self) -> bool {
            false
        }
        fn observe(&self, _: Instant, _: Instant, _: u64, _: u64) {}
        fn send(&self, _: usize, _: &TensorF2, _: usize, _: Vec<Term>) -> bool {
            false
        }
        fn receive(&self) -> Option<Incoming> {
            None
        }
        fn exclude(&self, _: [Vec<u32>; 3]) {}
        fn lift(&self, _: usize) {}
    }
    fn diagonal() -> TensorF2 {
        let mut t = TensorF2::zero([4; 3]);
        for i in 0..4 {
            t.add([1 << i; 3])
        }
        t
    }
    fn engine(t: &TensorF2, cap: usize) -> Scheduler<'static> {
        let mut s = Scheduler::new(Snapshot::new(t.clone(), cap), 1 << 20, None);
        s.graph.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 15,
            next: 1,
        };
        s
    }

    #[test]
    fn resumed_parent_uses_a_cached_exclusion_and_never_admits_the_closed_leaf() {
        let t = diagonal();
        let mut s = engine(&t, 3);
        let child = s.connect(0, 0, 1).unwrap().to;
        let q = &s.graph.nodes[child];
        let proof = Recipe::local(&q.tensor, q.cap, &Step::Flat(0)).unwrap();
        s.settle(child, Phase::Refuted(proof));
        assert!(matches!(s.graph.nodes[0].phase, Phase::Revisit));
        let state = FrontierState::default();
        state.restore(s.graph, &t, 3).unwrap();
        let saved = state.take_snapshot().unwrap();
        assert_eq!(saved.metrics.restored_closed, 1);
        assert_eq!(saved.metrics.restored_exclusions, 1);
        let mut s = Scheduler::new(saved, 1 << 20, None);
        let second = s.connect(0, 0, 2).unwrap();
        assert_eq!(second.to, child);
        assert_eq!(s.graph.metrics.cache_hits, 1);
        assert_eq!(s.graph.masks(0).0[0], [1, 2]);
        assert_eq!(s.ready.len(), 1);
        assert!(matches!(
            s.work(1, &Offline).unwrap(),
            Some((0, Work::Explore { fresh: false, .. }))
        ));
        assert!(s.work(2, &Offline).unwrap().is_none());
        assert_eq!(s.graph.metrics.reopened, 0);
        s.graph.validate(&t, 3, 1 << 20).unwrap();
    }

    #[test]
    fn device_candidate_reaches_the_root_through_two_queued_lifts() {
        let t = diagonal();
        let mut s = engine(&t, 4);
        let parent = s.connect(0, 0, 1).unwrap().to;
        let leaf = s.connect(parent, 1, 1).unwrap().to;
        s.graph.nodes[parent].phase = Phase::Waiting;
        let terms = s.graph.nodes[leaf].tensor.terms();
        s.candidate(leaf, terms, Origin::Device).unwrap();
        assert_eq!(s.graph.lifts.len(), 1);
        assert!(!s.graph.nodes[0].closed());
        for expected in [parent, 0] {
            let (id, work) = s.work(4, &Offline).unwrap().unwrap();
            assert!(matches!(work, Work::Lift(_)));
            assert_eq!(id, expected);
            let n = &s.graph.nodes[id];
            let local = NodeState::new(n.tensor.clone(), n.cap);
            let done = work.perform(
                id,
                local,
                Budget::new(64, Duration::from_secs(30)),
                &Offline,
            );
            s.finish(done, &Offline, false).unwrap();
        }
        let Phase::Witness(w, Origin::Device) = &s.graph.nodes[0].phase else {
            panic!("missing root model")
        };
        assert_eq!(w.len(), 4);
        assert!(t.verified(w));
        assert_eq!(s.graph.metrics.lift_hits, 2);
        assert_eq!(s.graph.metrics.gpu_lifts, 2);
        assert!(s.graph.lifts.is_empty());
    }

    #[test]
    fn denied_settlement_preserves_children_and_a_resumable_generator() {
        let t = diagonal();
        let mut s = engine(&t, 3);
        let parent = s.connect(0, 0, 1).unwrap().to;
        s.graph.nodes[parent].phase = Phase::Generate {
            axis: 0,
            h: 7,
            next: 1,
        };
        let leaf = s.connect(parent, 0, 1).unwrap().to;
        let n = &s.graph.nodes[parent];
        let proof = Recipe::local(&n.tensor, n.cap, &Step::Flat(0)).unwrap();
        s.limit = s.graph.metrics.bytes as usize;
        s.settle(parent, Phase::Refuted(proof));
        assert!(matches!(
            s.graph.nodes[parent].phase,
            Phase::Generate { next: 1, .. }
        ));
        assert_eq!(s.links[leaf].live, 1);
        assert_eq!(s.graph.metrics.closed, 0);
        assert!(s.connect(parent, 0, 2).is_none());
        s.graph.validate(&t, 3, s.limit).unwrap();
        let mut s = Scheduler::new(s.graph, 1 << 20, None);
        assert!(s.links[parent].queued.is_some());
        s.generate(parent, 0, 7, 1, &Offline);
        assert_eq!(s.graph.nodes[parent].edges.len(), 2);
        s.graph.validate(&t, 3, s.limit).unwrap();
    }

    #[test]
    fn a_full_graph_reserves_witness_and_lift_even_for_a_waiting_child() {
        let t = diagonal();
        let mut s = engine(&t, 4);
        let e = s.connect(0, 0, 1).unwrap();
        s.remove(e.to);
        s.graph.nodes[e.to].phase = Phase::Waiting;
        let terms = s.graph.nodes[e.to].tensor.terms();
        s.limit = s.graph.metrics.bytes as usize;
        s.candidate(e.to, terms, Origin::Device).unwrap();
        assert!(s.graph.nodes[e.to].closed());
        assert_eq!(s.graph.lifts[0].slot, Some(LiftSlot::Primary));
        s.graph.validate(&t, 4, s.limit).unwrap();
        let mut s = Scheduler::new(s.graph, s.limit, None);
        assert_eq!(s.graph.lifts.len(), 1);
        s.graph.validate(&t, 4, s.limit).unwrap();
        s.limit = s.graph.metrics.bytes as usize;
        s.candidate(0, t.terms(), Origin::Local).unwrap();
        assert!(matches!(s.graph.nodes[0].phase, Phase::Witness(..)));
    }

    #[test]
    fn alternate_identity_factorization_survives_full_graph_and_resume() {
        // A-slices are [I2 I2; 0 0] and I4. The diagonal decomposition
        // can only change diagonal entries of the first slice. Its upper
        // right I2 alone costs two terms when just one is available.
        let mut t = TensorF2::zero([2, 4, 4]);
        t.bits = vec![5, 10, 0, 0, 1, 2, 4, 8];
        let mut s = engine(&t, 5);
        s.graph.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 1,
        };
        let e = s.connect(0, 0, 1).unwrap();
        let primary = vec![[1, 1, 1], [1, 2, 2], [1, 4, 4], [1, 8, 8]];
        let other = vec![[1, 1, 5], [1, 2, 10], [1, 5, 4], [1, 10, 8]];
        s.limit = s.graph.metrics.bytes as usize;
        s.candidate(e.to, primary.clone(), Origin::Local).unwrap();
        s.candidate(e.to, other.clone(), Origin::Device).unwrap();
        assert_eq!(s.graph.lifts[0].terms, primary);
        assert_eq!(s.graph.lifts[1].terms, other);
        assert_eq!(s.graph.lifts[1].slot, Some(LiftSlot::Alternate));
        assert_eq!(s.overflow, 1);
        let mut bad = s.graph.clone();
        bad.lifts.push_back(bad.lifts[1].clone());
        assert!(bad.validate(&t, 5, s.limit).is_err());
        bad.lifts.pop_back();
        bad.lifts[1].terms[0][2] ^= 1;
        assert!(bad.validate(&t, 5, s.limit).is_err());
        let state = FrontierState::default();
        state.restore(s.graph, &t, 5).unwrap();
        let mut s = Scheduler::new(state.take_snapshot().unwrap(), s.limit, None);
        assert_eq!(s.overflow, 1);
        for expected in [false, true] {
            let (id, work) = s.work(4, &Offline).unwrap().unwrap();
            assert_eq!(id, 0);
            assert!(matches!(work, Work::Lift(_)));
            let done = work.perform(
                id,
                NodeState::new(t.clone(), 5),
                Budget::new(16, Duration::from_secs(30)),
                &Offline,
            );
            s.finish(done, &Offline, false).unwrap();
            assert_eq!(s.graph.nodes[0].closed(), expected);
        }
        assert_eq!(s.overflow, 0);
        let Phase::Witness(w, Origin::Device) = &s.graph.nodes[0].phase else {
            panic!("alternate model did not reach root")
        };
        assert!(w.len() <= 5 && t.verified(w));
    }

    #[test]
    fn interrupted_leaf_gets_one_retry_and_is_rearmed_on_resume() {
        let t = diagonal();
        let mut s = engine(&t, 1);
        let id = s.connect(0, 0, 1).unwrap().to;
        s.remove(0);
        s.graph.nodes[0].phase = Phase::Waiting;
        for _ in 0..2 {
            let (leaf, _) = s.work(1, &Offline).unwrap().unwrap();
            assert_eq!(leaf, id);
            s.finish(
                Completion {
                    id,
                    update: Update::Local(0, RuleOutcome::Open, None, true),
                    stats: Arc::default(),
                },
                &Offline,
                false,
            )
            .unwrap();
        }
        assert!(s.work(1, &Offline).unwrap().is_none());
        assert!(matches!(s.graph.nodes[id].phase, Phase::Fresh));
        // A legacy checkpoint could mark even an unvisited leaf Waiting.
        s.graph.nodes[id].phase = Phase::Waiting;
        s.graph.validate(&t, 1, s.limit).unwrap();
        let s = Scheduler::new(s.graph, s.limit, None);
        assert!(matches!(s.graph.nodes[0].phase, Phase::Revisit));
        assert!(matches!(s.graph.nodes[id].phase, Phase::Fresh));
        assert!(s.links[id].queued.is_some());
        assert!(s.links[0].queued.is_some());
    }
}
