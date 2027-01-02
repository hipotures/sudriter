use super::{graph::*, *};
use anyhow::Context;
mod coding;
mod reclaim;
mod seeding;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet, HashMap},
    hash::{DefaultHasher, Hash, Hasher},
    sync::{Arc, atomic::AtomicBool},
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
enum Tier {
    Revisit,
    RootSample,
    Explore,
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
struct Priority {
    tier: Tier,
    remaining_cap: usize,
    gap: usize,
    density: Reverse<usize>,
    shape: usize,
    age: u64,
    id: Id,
}

// On each factor a proper subspace contains at most half the vectors.
// Below this deletion threshold the remaining simple products span the
// entire ambient space. A projection on another axis preserves that fact.
// No rotation can then fit the five-generator trace at a higher cap.
fn restriction_can_fit(dims: [usize; 3], cap: usize, excluded: &[Vec<u32>; 3]) -> bool {
    cap <= dims.into_iter().max().unwrap() + 5
        || dims
            .into_iter()
            .zip(excluded)
            .any(|(n, xs)| xs.len() >= 1usize << (n - 1))
}

// A checkpoint can predate a stronger packing bound. Refresh only the
// original tensor, independently of the saved graph and probe decisions.
// Inconclusive or uncheckable hints leave all pending work untouched.
fn refresh_packing(root: &Node, b: &Budget) -> Option<(Step, Recipe)> {
    let mut state = NodeState::new(root.tensor.clone(), root.cap);
    match dispatch(&rules::packing::Packing, &mut state, EventMask::ROOT, b) {
        RuleOutcome::Excluded(p) => {
            sudriter_cert::verify(&root.tensor, root.cap, &p).ok()?;
            let recipe = Recipe::local(&root.tensor, root.cap, &p)?;
            Some((p, recipe))
        }
        RuleOutcome::Open => {
            if !b.expired()
                && let Some(lower) = state.checked_root_lower()
            {
                b.stats.root_lower.fetch_max(lower as u64, Relaxed);
            }
            None
        }
        RuleOutcome::Model(_) => None,
    }
}

// Try a low-cost basis of matrix slices in each mode. A basis H of
// contraction masks gives T = sum_i (H^-1 e_i) ⊗ (H_i T). Factor each
// matrix by eliminating a pivot column at a time. This gives only models.
// The coordinator checks every coefficient before accepting one.
fn slice_model(t: &TensorF2, cap: usize, b: &Budget) -> Option<Vec<Term>> {
    for (axis, n) in t.dims.into_iter().enumerate() {
        if b.expired() {
            return None;
        }
        // At most 1023 masks per mode, even at dimension 32. On larger
        // modes keep all units and pair sums, without an exponential table.
        let masks = if n <= 10 {
            (1..1u32 << n).take(b.nodes).collect::<Vec<_>>()
        } else {
            (0..n)
                .flat_map(|i| (0..=i).map(move |j| (1u32 << i) | (1u32 << j)))
                .take(b.nodes)
                .collect()
        };
        let mut costs = Vec::with_capacity(masks.len());
        for (i, h) in masks.into_iter().enumerate() {
            if i.is_multiple_of(32) && b.expired() {
                return None;
            }
            costs.push((rank(t.contraction(axis, h)), h));
        }
        costs.sort_unstable();
        let mut pivots = [0; 32];
        let mut basis = Vec::with_capacity(n);
        let mut size = 0;
        for (cost, h) in costs {
            if sudriter_cert::insert(&mut pivots, h) {
                size += cost;
                basis.push(h);
                if size > cap || basis.len() == n {
                    break;
                }
            }
        }
        if size > cap || basis.len() < n {
            continue;
        }
        let inverse = generate::inverse(&basis)?;
        let mut terms = Vec::with_capacity(size);
        for (i, h) in basis.into_iter().enumerate() {
            let x = sudriter_cert::image(&inverse, 1 << i);
            let mut rows = t.contraction(axis, h);
            while let Some(&v) = rows.iter().find(|&&v| v != 0) {
                let bit = v & v.wrapping_neg();
                let mut term = [0; 3];
                term[axis] = x;
                term[if axis == 2 { 1 } else { 2 }] = v;
                for (j, row) in rows.iter_mut().enumerate() {
                    if *row & bit != 0 {
                        *row ^= v;
                        term[usize::from(axis == 0)] |= 1 << j;
                    }
                }
                terms.push(term);
            }
        }
        return Some(terms);
    }
    None
}

#[cfg(test)]
mod orbit_tests;
#[cfg(test)]
mod overflow_tests;
#[cfg(test)]
mod split_tests;

// When the graph cannot admit a child, try to construct a parent model
// without retaining that child. No negative decision is possible here.
// A failed trial must leave the exact generator cursor unchanged.
fn projected_model(
    t: &TensorF2,
    cap: usize,
    axis: usize,
    xs: &[u32],
    b: &Budget,
) -> Option<Vec<Term>> {
    let child_cap = cap.checked_sub(1)?;
    if axis >= 3 || t.dims[axis] < 2 || xs.is_empty() || b.nodes == 0 {
        return None;
    }
    let per_child = b.limited((b.nodes / xs.len()).max(1));
    for &x in xs.iter().take(b.nodes) {
        if b.expired() {
            return None;
        }
        if !valid(x, t.dims[axis]) {
            continue;
        }
        let (q, transport) = geometry::child(t, axis, x);
        let Some(mut w) = slice_model(&q, child_cap, &per_child) else {
            continue;
        };
        transport.restore(&mut w);
        if let Some(model) = lifting::lift_chunk(t, axis, x, &w, cap, 0, &per_child).model {
            return Some(model);
        }
    }
    None
}

#[derive(Default)]
struct Links {
    packing_done: bool,
    parents: Vec<(Id, Edge)>,
    branch_parents: Option<Box<Vec<(Id, BranchKey)>>>,
    live: usize,
    // Both hints are derived from the graph and rebuilt on resume.
    cuts: usize,
    // At most one deferred allocation per node. Zero means runnable.
    memory_wait: usize,
    running: bool,
    retry: bool,
    restored_closed: bool,
    inherited_prefix: bool,
    task: Option<Box<Scheduling>>,
}

impl Links {
    fn push_branch_parent(&mut self, parent: Id, key: BranchKey) {
        self.branch_parents
            .get_or_insert_with(|| Box::new(Vec::new()))
            .push((parent, key));
    }
}

// Settled nodes dominate large frontiers. Only scheduled nodes need a
// priority key, an active cover cursor or a worker cancellation token.
#[derive(Default)]
struct Scheduling {
    cursor: Option<(usize, u32, u64)>,
    queued: Option<Priority>,
    cancel: Option<Arc<AtomicBool>>,
    /// Per-axis basis of witness directions already propagated by incremental
    /// orbit propagation on this node. Allocated lazily only when enabled.
    orbit_basis: Option<Box<[[u32; 32]; 3]>>,
}

impl Links {
    fn task_mut(&mut self) -> &mut Scheduling {
        self.task.get_or_insert_with(Default::default)
    }

    fn cursor(&self) -> Option<(usize, u32, u64)> {
        self.task.as_ref()?.cursor
    }

    fn queued(&self) -> Option<Priority> {
        self.task.as_ref()?.queued
    }
}

pub(super) struct Scheduler<'a> {
    pub graph: Snapshot,
    links: Vec<Links>,
    proof_batch: blocks::Batch,
    index: [Shard; SHARDS],
    ready: BTreeSet<Priority>,
    fifo: BTreeSet<(u64, Id)>,
    limit: usize,
    depth_first: bool,
    obsolete_edges: usize,
    next_collection: usize,
    drained_collection: bool,
    root_basis: [[u32; 32]; 3],
    seed_len: usize,
    // Feasible spans last closed under verified transports.
    transported: Option<[u64; 3]>,
    // Device tasks may outlive the CPU index that submitted them.
    device_base: usize,
    // Nodes unable to grow keep their cursor in the graph. Retry only when
    // enough space has been released, or after a resume with a larger limit.
    deferred: BTreeSet<(usize, Id)>,
    // At most one bounded scan of the existing DAG per invocation.
    sweep: Option<std::ops::Range<Id>>,
    trials: Option<std::ops::Range<Id>>,
    // At most one overflow alternative per edge. Stop accepting additional
    // device models while these slots are in use, including by in-flight jobs.
    overflow: usize,
    // Sample the top of a high-slack search before diving into it. This
    // is an ordering hint only and never limits the final cover width.
    root_sample: usize,
    seed: Option<&'a [Term]>,
    // Opt-in incremental worker-offloaded orbit propagation (local to this run).
    orbit_propagate: Option<OrbitPropagateConfig>,
    orbit_jobs: BTreeMap<(usize, u64), OrbitJob>,
    orbit_seq: u64,
    orbit_stats: OrbitPropagateStats,
    // Lightweight adaptive gating for unproductive expensive descendant rules.
    // Local to this run (zero Node/Links bloat, zero checkpoint change).
    descendant_gate: DescendantGate,
}

const GATE_BUCKETS: usize = 2;
const GATE_MISS_THRESHOLD: u64 = 16;
const GATE_MIN_STREAK_NS: u64 = 20_000_000;
const GATE_MIN_AVG_NS: u64 = 1_000_000;
const GATE_MAX_BACKOFF: u32 = 64;

#[derive(Clone, Copy, Default)]
struct RuleGateState {
    streak_misses: u64,
    streak_ns: u64,
    backoff: u32,
    cooldown: u32,
    skipped: u64,
}

impl RuleGateState {
    fn should_skip(&mut self) -> bool {
        if self.backoff == 0 {
            return false;
        }
        if self.cooldown > 0 {
            self.cooldown -= 1;
            self.skipped += 1;
            return true;
        }
        // Issue one probe call and hold off concurrent workers until it resolves.
        self.cooldown = self.backoff;
        false
    }

    fn record(&mut self, calls: u64, wins: u64, ns: u64) {
        if calls == 0 {
            return;
        }
        if wins > 0 {
            self.streak_misses = 0;
            self.streak_ns = 0;
            self.backoff = 0;
            self.cooldown = 0;
            return;
        }
        self.streak_misses = self.streak_misses.saturating_add(calls);
        self.streak_ns = self.streak_ns.saturating_add(ns);
        if self.streak_misses >= GATE_MISS_THRESHOLD
            && self.streak_ns >= GATE_MIN_STREAK_NS
            && self.streak_ns >= self.streak_misses.saturating_mul(GATE_MIN_AVG_NS)
        {
            self.backoff = if self.backoff == 0 {
                2
            } else {
                (self.backoff * 2).min(GATE_MAX_BACKOFF)
            };
            self.cooldown = self.backoff;
        }
    }
}

/// Tracks per-rule descendant productivity split by gap regime (`gap <= 4` vs
/// `gap >= 5`) so expensive zero-yield calls (e.g., high-gap RQ on MM tensors
/// or shallow WeightDistribution on MM 4x4x4) back off exponentially while
/// productive regimes (e.g., low-gap RQ on SS4) run at full rate.
struct DescendantGate {
    buckets: [[RuleGateState; N]; GATE_BUCKETS],
}

impl Default for DescendantGate {
    fn default() -> Self {
        Self {
            buckets: [[RuleGateState::default(); N]; GATE_BUCKETS],
        }
    }
}

impl DescendantGate {
    fn bucket(node: &Node) -> usize {
        let gap = node.cap.saturating_sub(*node.tensor.dims.iter().max().unwrap());
        usize::from(gap >= 5)
    }

    fn next_mask(&mut self, bucket: usize, fresh: bool) -> u64 {
        let mut mask = 0u64;
        if !fresh {
            let rq = RuleId::RestrictedRQ as usize;
            if self.buckets[bucket][rq].should_skip() {
                mask |= 1u64 << rq;
            }
            return mask;
        }
        for (i, state) in self.buckets[bucket].iter_mut().enumerate() {
            if state.should_skip() {
                mask |= 1u64 << i;
            }
        }
        mask
    }

    fn record(&mut self, bucket: usize, stats: &Counters) {
        for (i, state) in self.buckets[bucket].iter_mut().enumerate() {
            let calls = stats.calls[i].load(Relaxed);
            if calls == 0 {
                continue;
            }
            state.record(
                calls,
                stats.wins[i].load(Relaxed),
                stats.ns[i].load(Relaxed),
            );
        }
    }
}

const MAX_ORBIT_QUEUE: usize = 4096;

struct OrbitJob {
    parent: Id,
    axis: usize,
    x: u32,
    witness: Vec<Term>,
}

struct OrbitDirection {
    axis: usize,
    x: u32,
    tensor: TensorF2,
    hash: u64,
    model: Vec<Term>,
}

#[derive(Default)]
struct OrbitResult {
    worker_s: f64,
    parent_model: Option<Vec<Term>>,
    directions: Vec<OrbitDirection>,
}

// The coordinator owns all shards. Only prepared immutable keys cross the
// worker boundary. Shard-local growth does not rehash the rest of the DAG.
const SHARDS: usize = 32;
// Most hashes have exactly one entry. Allocate a list only on collision.
#[derive(Clone)]
enum Bucket {
    One(Id),
    Many(Vec<Id>),
}
impl Bucket {
    fn ids(&self) -> &[Id] {
        match self {
            Self::One(id) => std::slice::from_ref(id),
            Self::Many(ids) => ids,
        }
    }

    fn push(&mut self, id: Id) {
        match self {
            Self::One(first) => *self = Self::Many(vec![*first, id]),
            Self::Many(ids) => ids.push(id),
        }
    }
}
type Shard = HashMap<u64, Bucket>;

struct Proposal {
    axis: usize,
    x: u32,
    tensor: TensorF2,
    hash: u64,
}

enum Work {
    Explore {
        packing_done: bool,
        revision: u64,
        depth: usize,
        fresh: bool,
        excluded: [Vec<u32>; 3],
        feasible: [Vec<u32>; 3],
        blocked_branches: Vec<BranchKey>,
        refuted_branches: Vec<BranchKey>,
        bans: Vec<(Edge, Summary)>,
    },
    Pressure {
        leaf: bool,
    },
    Trial {
        axis: usize,
        xs: Vec<u32>,
    },
    Orbit {
        axis: usize,
        x: u32,
        witness: Vec<Term>,
    },
    Lift(LiftJob),
}
enum Refutation {
    Local(Option<(Recipe, Summary)>),
    Restricted(rules::Restriction),
}

fn prepare(s: &NodeState, result: RuleOutcome) -> RuleOutcome<Refutation> {
    match result {
        RuleOutcome::Open => RuleOutcome::Open,
        RuleOutcome::Model(w) => RuleOutcome::Model(w),
        RuleOutcome::Excluded(p) => {
            RuleOutcome::Excluded(Refutation::Local(Recipe::prepare(s.tensor(), s.cap(), &p)))
        }
    }
}

enum Update {
    Local(
        u64,
        RuleOutcome<Refutation>,
        Option<geometry::CoverChoice>,
        Option<SubspaceSplitState>,
        bool,
        Vec<Proposal>,
    ),
    Pressure(RuleOutcome<Refutation>),
    Orbit(OrbitResult),
    Lift(LiftJob, lifting::Chunk),
}
struct Completion {
    id: Id,
    update: Update,
    stats: Arc<Counters>,
}

type Task = (Work, Id, NodeState, Budget, Duration);
type Response = std::thread::Result<Vec<(Completion, Instant, Instant)>>;

fn submit<'s>(
    scope: &rayon::Scope<'s>,
    jobs: Vec<Task>,
    out: &'s crossbeam_queue::ArrayQueue<Response>,
    owner: &'s std::thread::Thread,
) {
    scope.spawn(move |_| {
        let response = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            jobs.into_iter()
                .map(|(work, id, state, mut b, slice)| {
                    let start = Instant::now();
                    b.until = b.until.min(start + slice);
                    let result = work.perform(id, state, b);
                    (result, start, Instant::now())
                })
                .collect()
        }));
        // One slot per outstanding task, at most one response per batch.
        assert!(out.push(response).is_ok());
        owner.unpark();
    });
}

impl Work {
    fn perform(self, id: Id, mut s: NodeState, b: Budget) -> Completion {
        let update = match self {
            Self::Explore {
                packing_done,
                revision,
                depth,
                fresh,
                excluded,
                feasible,
                blocked_branches,
                refuted_branches,
                bans,
            } => {
                let result = if fresh {
                    let result = rules::solve_after_scan(&mut s, &b, packing_done);
                    prepare(&s, result)
                } else {
                    let bans = ProofBudget::bans(s.tensor(), bans);
                    match rules::revisit(&s, &b, EventMask::EXCLUSION_ADDED, &bans) {
                        RuleOutcome::Open => RuleOutcome::Open,
                        RuleOutcome::Model(w) => RuleOutcome::Model(w),
                        RuleOutcome::Excluded(plan) => {
                            RuleOutcome::Excluded(Refutation::Restricted(plan))
                        }
                    }
                };
                let cover = if matches!(result, RuleOutcome::Open) && s.cap() > 0 {
                    geometry::choose_cover_or_orbit(
                        s.tensor(),
                        s.cap(),
                        depth,
                        &excluded,
                        &feasible,
                        &b,
                    )
                } else {
                    None
                };
                let want_split = matches!(result, RuleOutcome::Open)
                    && s.cap() >= 2
                    && (cover.is_none()
                        || (depth <= 2
                            && match &cover {
                                Some(geometry::CoverChoice::Plain(a, _)) => {
                                    s.tensor().dims[*a] >= 8
                                }
                                Some(geometry::CoverChoice::Orbit(plan)) => {
                                    plan.reps.len() > 8 && s.tensor().dims[plan.axis] >= 8
                                }
                                None => true,
                            }));
                let split = if want_split {
                    geometry::choose_subspace_split(
                        s.tensor(),
                        s.cap(),
                        depth,
                        cover.is_none(),
                        &feasible,
                        &blocked_branches,
                        &refuted_branches,
                        &b,
                    )
                } else {
                    None
                };
                // Canonicalize a small prefix in worker-local storage. Only
                // the coordinator can admit it, after checking the revision.
                let mut proposals = Vec::new();
                if fresh && split.is_none() {
                    match &cover {
                        Some(geometry::CoverChoice::Plain(axis, h)) => {
                            let mut next = 1;
                            while proposals.len() < 4 && !b.expired() {
                                let Some(x) =
                                    geometry::next_direction(s.tensor().dims[*axis], *h, next)
                                else {
                                    break;
                                };
                                let tensor = geometry::child(s.tensor(), *axis, x).0;
                                let hash = key(&tensor, s.cap() - 1);
                                proposals.push(Proposal {
                                    axis: *axis,
                                    x,
                                    tensor,
                                    hash,
                                });
                                next = u64::from(x) + 1;
                            }
                        }
                        Some(geometry::CoverChoice::Orbit(plan)) => {
                            for &(ra, rx) in plan.reps.iter().take(4) {
                                if b.expired() {
                                    break;
                                }
                                let tensor = geometry::child(s.tensor(), ra as usize, rx).0;
                                let hash = key(&tensor, s.cap() - 1);
                                proposals.push(Proposal {
                                    axis: ra as usize,
                                    x: rx,
                                    tensor,
                                    hash,
                                });
                            }
                        }
                        None => (),
                    }
                }
                Update::Local(revision, result, cover, split, b.expired(), proposals)
            }
            Self::Pressure { leaf } => {
                let result = if let Some(w) = slice_model(s.tensor(), s.cap(), &b) {
                    RuleOutcome::Model(w)
                } else if leaf && s.cap() <= s.tensor().dims.into_iter().max().unwrap() + 7 {
                    // Retry the finite rules with a larger allowance only
                    // on leaves. Never unfold a saved subtree in this pass.
                    rules::solve(&mut s, &b)
                } else {
                    RuleOutcome::Open
                };
                Update::Pressure(prepare(&s, result))
            }
            Self::Trial { axis, xs } => {
                let ticket = debug_samples::lift(&s, &b, "trial");
                let w = measured(
                    &b,
                    RuleId::Lift,
                    || projected_model(s.tensor(), s.cap(), axis, &xs, &b),
                    |_| false,
                );
                if let Some(t) = ticket {
                    t.finish(&b, if w.is_some() { "Model" } else { "Open" });
                }
                Update::Pressure(w.map_or(RuleOutcome::Open, RuleOutcome::Model))
            }
            Self::Orbit { axis, x, witness } => {
                let started = Instant::now();
                let t = s.tensor();
                let cap = s.cap();
                let mut result = OrbitResult::default();
                if cap != 0 && !b.expired() {
                    let mut raw = witness;
                    geometry::child(t, axis, x).1.restore(&mut raw);
                    if let Some(model) = lifting::orbit_parent(t, axis, x, &raw) {
                        if model.len() <= cap && t.verified(&model) {
                            result.parent_model = Some(model);
                        } else {
                            let actions = orbit::Actions::prepare(t, &b);
                            actions.visit(t, cap, &model, &b, |a, dir, raw_q| {
                                if a == axis && dir == x {
                                    return true;
                                }
                                let (child_tensor, transport) = geometry::child(t, a, dir);
                                let projected = transport.project(raw_q);
                                if projected.len() < cap && child_tensor.verified(&projected) {
                                    let hash = key(&child_tensor, cap - 1);
                                    result.directions.push(OrbitDirection {
                                        axis: a,
                                        x: dir,
                                        tensor: child_tensor,
                                        hash,
                                        model: projected,
                                    });
                                }
                                result.directions.len() < 256
                            });
                        }
                    }
                }
                result.worker_s = started.elapsed().as_secs_f64();
                Update::Orbit(result)
            }
            Self::Lift(job) => {
                let ticket = debug_samples::lift(&s, &b, "lift");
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
                if let Some(t) = ticket {
                    t.finish(&b, if chunk.model.is_some() { "Model" } else { "Open" });
                }
                Update::Lift(job, chunk)
            }
        };
        Completion {
            id,
            update,
            stats: b.stats,
        }
    }
}

impl<'a> Scheduler<'a> {
    pub(super) fn new(mut graph: Snapshot, limit: usize, seed: Option<&'a [Term]>) -> Self {
        let root = &graph.nodes[0];
        let root_sample = if root.cap > root.tensor.dims.into_iter().max().unwrap() + 5 {
            MAX_COVER_CHILDREN
        } else {
            0
        };
        let mut s = Self {
            root_sample,
            drained_collection: false,
            transported: Some([0; 3]),
            root_basis: graph.rebuild_root_progress(),
            seed_len: usize::MAX,
            overflow: graph
                .lifts
                .iter()
                .filter(|j| j.slot == Some(LiftSlot::Alternate))
                .count(),
            limit,
            depth_first: false,
            obsolete_edges: 0,
            next_collection: limit - limit / 8,
            device_base: 0,
            seed,
            orbit_propagate: None,
            orbit_jobs: BTreeMap::new(),
            orbit_seq: 0,
            orbit_stats: OrbitPropagateStats::default(),
            descendant_gate: DescendantGate::default(),
            deferred: Default::default(),
            sweep: None,
            trials: None,
            links: Vec::with_capacity(graph.nodes.len()),
            proof_batch: Default::default(),
            index: std::array::from_fn(|_| HashMap::with_capacity(graph.nodes.len() / SHARDS)),
            graph,
            ready: BTreeSet::new(),
            fifo: BTreeSet::new(),
        };
        s.graph.metrics.memory_pending = 0;
        s.graph.metrics.live_open = 0;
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
            let hash = key(&node.tensor, node.cap);
            s.index[hash as usize % SHARDS]
                .entry(hash)
                .and_modify(|b| b.push(id))
                .or_insert(Bucket::One(id));
            s.links.push(Links {
                restored_closed: node.closed(),
                inherited_prefix: matches!(node.phase, Phase::Revisit) && !node.edges.is_empty(),
                ..Default::default()
            });
        }
        for (parent, node) in s.graph.nodes.iter().enumerate() {
            s.obsolete_edges += Self::obsolete(node);
            for &edge in &node.edges {
                if !node.closed() && !s.graph.nodes[edge.to].refuted() {
                    s.links[edge.to].parents.push((parent, edge));
                }
                if s.graph.nodes[edge.to].refuted() {
                    s.links[parent].cuts += 1;
                    if !s.graph.release_refuted_slots {
                        let credit = Node::lift_reserve(node.cap - 1) as u64;
                        s.graph.metrics.bytes -= credit;
                        s.graph.metrics.reclaimed_bytes =
                            s.graph.metrics.reclaimed_bytes.saturating_add(credit);
                    }
                }
            }
            for b in node.branch_edges() {
                if !node.closed() && !s.graph.nodes[b.to].refuted() {
                    s.links[b.to].push_branch_parent(parent, b.key.clone());
                }
                if s.graph.nodes[b.to].refuted() {
                    s.links[parent].cuts += 1;
                }
            }
        }
        s.graph.release_refuted_slots = true;
        s.update_order();
        s.attach(0);
        // Never continue a saved cursor through an already feasible child.
        for id in 0..s.graph.nodes.len() {
            if let Phase::Generate { axis, h, next } = s.graph.nodes[id].phase {
                s.links[id].task_mut().cursor = Some((axis, h, next));
                if let Some(e) = s.graph.nodes[id].edges.iter().copied().find(|e| {
                    e.axis == axis
                        && parity(e.x, h) == 1
                        && matches!(s.graph.nodes[e.to].phase, Phase::Witness(..))
                }) {
                    s.invalidate_cover(id, e);
                    s.schedule(id);
                }
            } else if let Phase::GenerateOrbit(ref data) = s.graph.nodes[id].phase {
                let hit = s.graph.nodes[id].edges.iter().copied().find(|e| {
                    matches!(s.graph.nodes[e.to].phase, Phase::Witness(..))
                        && (data.reps.contains(&(e.axis as u8, e.x))
                            || (e.axis == data.axis && parity(e.x, data.h) != 0))
                });
                if let Some(e) = hit {
                    s.invalidate_cover(id, e);
                    s.schedule(id);
                }
            }
        }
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
        self.graph.metrics.live_open += 1;
        self.schedule(id);
        for i in 0..self.graph.nodes[id].edges.len() {
            self.attach(self.graph.nodes[id].edges[i].to);
        }
        for i in 0..self.graph.nodes[id].branch_edges().len() {
            self.attach(self.graph.nodes[id].branch_edges()[i].to);
        }
    }
    fn cancel(&mut self, id: Id) {
        if let Some(cancel) = self.links[id].task.as_mut().and_then(|t| t.cancel.take()) {
            cancel.store(true, Relaxed);
        }
        self.remove(id);
        for i in 0..self.graph.nodes[id].edges.len() {
            let child = self.graph.nodes[id].edges[i].to;
            self.links[child].live -= 1;
            if self.links[child].live == 0 && !self.graph.nodes[child].closed() {
                self.graph.metrics.live_open -= 1;
                self.cancel(child);
            }
        }
        for i in 0..self.graph.nodes[id].branch_edges().len() {
            let child = self.graph.nodes[id].branch_edges()[i].to;
            self.links[child].live -= 1;
            if self.links[child].live == 0 && !self.graph.nodes[child].closed() {
                self.graph.metrics.live_open -= 1;
                self.cancel(child);
            }
        }
    }
    fn remove(&mut self, id: Id) {
        let cost = std::mem::take(&mut self.links[id].memory_wait);
        if cost != 0 {
            self.deferred.remove(&(cost, id));
            self.graph.metrics.memory_pending -= 1;
        }
        if let Some(p) = self.links[id].task.as_mut().and_then(|t| t.queued.take()) {
            self.graph.nodes[id].queued_at = None;
            self.fifo.remove(&(p.age, id));
            self.ready.remove(&p);
        }
    }
    // Each edge spends a term and projects away one dimension. Additional
    // support loss makes a quotient easier to model. Above the finite-rule
    // range, favor generators which retained the most support. Always run
    // a fresh child and any new exclusions at the unmodified gap.
    fn queue_gap(root: &Node, node: &Node) -> usize {
        let dims = node.tensor.dims;
        let gap = node.cap.saturating_sub(dims.into_iter().max().unwrap());
        if gap <= 5
            || !matches!(
                node.phase,
                Phase::Generate { .. } | Phase::GenerateOrbit(_) | Phase::GenerateSplit(_)
            )
        {
            return gap;
        }
        let depth = root.cap.saturating_sub(node.cap);
        let loss = root
            .tensor
            .dims
            .iter()
            .sum::<usize>()
            .saturating_sub(dims.iter().sum::<usize>() + depth);
        gap.saturating_add(loss)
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
        let cuts = self.links[id].cuts;
        let tier = if matches!(node.phase, Phase::Revisit) {
            Tier::Revisit
        } else if self.root_sample > 0
            && ((id == 0 && node.edges.len() < self.root_sample)
                || (matches!(node.phase, Phase::Fresh) && node.cap + 1 == self.graph.nodes[0].cap))
        {
            Tier::RootSample
        } else {
            Tier::Explore
        };
        let volume = d.iter().product::<usize>();
        let p = Priority {
            tier,
            remaining_cap: if self.depth_first { node.cap } else { 0 },
            gap: Self::queue_gap(&self.graph.nodes[0], node),
            density: Reverse(
                1024 * cuts / (node.edges.len() + node.branch_edges().len()).max(1),
            ),
            // If quotienting lowered the flattening too, the gap did not
            // change. Run the smaller child before the parent generates
            // hundreds more siblings which a witness may then cancel.
            shape: volume,
            age: node.queued_at.unwrap_or(self.graph.sequence),
            id,
        };
        if node.queued_at.is_none() {
            self.graph.nodes[id].queued_at = Some(p.age);
            self.graph.sequence += 1;
        }
        self.links[id].task_mut().queued = Some(p);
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
        self.links[id].memory_wait = bytes;
        self.graph.metrics.memory_pending += 1;
        self.deferred.insert((bytes, id));
    }
    fn release(&mut self, bytes: usize) {
        self.graph.metrics.bytes -= bytes as u64;
        // A single released edge must not wake thousands of generators
        // competing for the same space. Drain further fits on demand.
        if let Some(&(cost, id)) = self.deferred.first()
            && cost <= self.limit.saturating_sub(self.graph.metrics.bytes as usize)
        {
            self.schedule(id);
        }
    }

    // Keep room for local proof recipes across all optional allocations.
    fn proof_reserve(&self) -> usize {
        (self.limit / 32).min(1 << 20)
    }

    pub(super) fn set_phase(&mut self, id: Id, phase: Phase) {
        let old = self.graph.nodes[id].bytes();
        self.graph.nodes[id].phase = phase;
        let new = self.graph.nodes[id].bytes();
        if new > old {
            self.graph.metrics.bytes += (new - old) as u64;
        } else if old > new {
            self.release(old - new);
        }
    }

    /// The hash is only a bucket selector. Full bits must agree, including
    /// on a cache hit that will be used to construct a certificate.
    pub(super) fn connect(&mut self, parent: Id, axis: usize, x: u32) -> Option<Edge> {
        let node = &self.graph.nodes[parent];
        let cap = node.cap - 1;
        let (tensor, _) = geometry::child(&node.tensor, axis, x);
        let hash = key(&tensor, cap);
        self.admit(
            parent,
            Proposal {
                axis,
                x,
                tensor,
                hash,
            },
        )
    }

    fn admit(&mut self, parent: Id, proposal: Proposal) -> Option<Edge> {
        let Proposal {
            axis,
            x,
            tensor,
            hash,
        } = proposal;
        let cap = self.graph.nodes[parent].cap - 1;
        let edge_bytes = Node::edge_bytes(cap);
        let found = self.index[hash as usize % SHARDS]
            .get(&hash)
            .and_then(|bucket| {
                bucket.ids().iter().find(|&&id| {
                    self.graph.nodes[id].cap == cap && self.graph.nodes[id].tensor == tensor
                })
            })
            .copied();
        let reserve = self.proof_reserve();
        let to = if let Some(id) = found {
            let credit = if self.graph.nodes[id].refuted() {
                Node::lift_reserve(cap)
            } else {
                0
            };
            let needed = edge_bytes - credit + reserve;
            if !self.room(needed) {
                self.postpone(parent, needed);
                return None;
            }
            self.graph.metrics.cache_hits += 1;
            id
        } else {
            let child = Node::new(tensor, cap);
            let charge = child.bytes() + edge_bytes;
            if !self.room(charge + reserve) {
                self.postpone(parent, charge + reserve);
                return None;
            }
            let id = self.graph.nodes.len();
            self.index[hash as usize % SHARDS]
                .entry(hash)
                .and_modify(|b| b.push(id))
                .or_insert(Bucket::One(id));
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
        self.graph.nodes[parent].insert_edge(e);
        if !self.graph.nodes[to].refuted() {
            self.links[to].parents.push((parent, e));
        }
        self.attach(to);
        if self.graph.nodes[to].closed() {
            self.propagate(parent, e)
        }
        Some(e)
    }

    pub(super) fn connect_branch(&mut self, parent: Id, key_in: BranchKey) -> Option<Id> {
        if let Some(existing) = self.graph.nodes[parent].branch(&key_in) {
            return Some(existing.to);
        }
        let delta = match &key_in {
            BranchKey::Subspace { delta, .. } => usize::from(*delta),
        };
        let node = &self.graph.nodes[parent];
        let cap = node.cap.checked_sub(delta)?;
        let (tensor, _) = geometry::branch_child(&node.tensor, &key_in);
        let hash = key(&tensor, cap);
        let old_parent_bytes = node.bytes();
        let header = if node.branch_edges().is_empty() { 24 } else { 0 };
        let edge_bytes = header + Node::branch_edge_bytes(&key_in);
        let found = self.index[hash as usize % SHARDS]
            .get(&hash)
            .and_then(|bucket| {
                bucket.ids().iter().find(|&&id| {
                    self.graph.nodes[id].cap == cap && self.graph.nodes[id].tensor == tensor
                })
            })
            .copied();
        let reserve = self.proof_reserve();
        let to = if let Some(id) = found {
            let needed = edge_bytes + reserve;
            if !self.room(needed) {
                self.postpone(parent, needed);
                return None;
            }
            self.graph.metrics.cache_hits += 1;
            id
        } else {
            let child = Node::new(tensor, cap);
            let charge = child.bytes() + edge_bytes;
            if !self.room(charge + reserve) {
                self.postpone(parent, charge + reserve);
                return None;
            }
            let id = self.graph.nodes.len();
            self.index[hash as usize % SHARDS]
                .entry(hash)
                .and_modify(|b| b.push(id))
                .or_insert(Bucket::One(id));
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
        self.graph.nodes[parent].insert_branch(BranchEdge {
            key: key_in.clone(),
            to,
        });
        let new_parent_bytes = self.graph.nodes[parent].bytes();
        debug_assert_eq!(new_parent_bytes - old_parent_bytes, edge_bytes);
        self.graph.metrics.bytes += (new_parent_bytes - old_parent_bytes) as u64;
        if !self.graph.nodes[to].refuted() {
            self.links[to].push_branch_parent(parent, key_in.clone());
        }
        self.attach(to);
        if self.graph.nodes[to].closed() {
            self.propagate_branch(parent, key_in, to);
        }
        Some(to)
    }

    fn discard_open_branches(&mut self, parent: Id, stale: impl Fn(&BranchEdge) -> bool) {
        self.graph.metrics.invalidated_covers += 1;
        self.graph.nodes[parent].revision = self.graph.nodes[parent].revision.wrapping_add(1);
        let old_bytes = self.graph.nodes[parent].bytes();
        let mut dropped = 0usize;
        if let Some(mut branches) = self.graph.nodes[parent].branches.take() {
            branches.retain(|b| {
                if !stale(b) || self.graph.nodes[b.to].closed() {
                    return true;
                }
                if let Some(bp) = self.links[b.to].branch_parents.as_mut() {
                    bp.retain(|(p, k)| *p != parent || k != &b.key);
                    if bp.is_empty() {
                        self.links[b.to].branch_parents = None;
                    }
                }
                if self.links[parent].live > 0 {
                    self.links[b.to].live -= 1;
                    if self.links[b.to].live == 0 {
                        self.graph.metrics.live_open -= 1;
                        self.cancel(b.to);
                    }
                }
                dropped += 1;
                false
            });
            if !branches.is_empty() {
                self.graph.nodes[parent].branches = Some(branches);
            }
        }
        self.graph.nodes[parent].phase = Phase::Revisit;
        let new_bytes = self.graph.nodes[parent].bytes();
        if new_bytes > old_bytes {
            self.graph.metrics.bytes += (new_bytes - old_bytes) as u64;
        } else if old_bytes > new_bytes {
            self.release(old_bytes - new_bytes);
        }
        if dropped != 0 {
            self.obsolete_edges += dropped;
        }
    }

    fn propagate_branch(&mut self, parent: Id, key_in: BranchKey, to: Id) {
        let child_refuted = self.graph.nodes[to].refuted();
        if child_refuted {
            self.graph.metrics.cumulative_exclusions += 1;
            self.links[parent].cuts += 1;
            self.graph.metrics.exclusions += 1;
            if self.graph.nodes[parent].closed() {
                return;
            }
            if matches!(self.graph.nodes[parent].phase, Phase::GenerateSplit(_)) {
                self.schedule(parent);
                return;
            }
            self.graph.nodes[parent].revision = self.graph.nodes[parent].revision.wrapping_add(1);
            self.set_phase(parent, Phase::Revisit);
            self.schedule(parent);
            return;
        }
        if self.graph.nodes[parent].closed() {
            return;
        }
        if matches!(self.graph.nodes[to].phase, Phase::Witness(..)) {
            let invalidate = match &self.graph.nodes[parent].phase {
                Phase::GenerateSplit(d) if d.candidates.contains(&key_in) => {
                    let keep = if let Some(ref phi) = d.phi {
                        let node = &self.graph.nodes[parent];
                        let remaining: Vec<_> = d
                            .candidates
                            .iter()
                            .filter(|k| {
                                *k != &key_in
                                    && node
                                        .branch(k)
                                        .is_none_or(|b| !matches!(self.graph.nodes[b.to].phase, Phase::Witness(..)))
                            })
                            .filter_map(|k| k.rep_meta(node.cap).ok())
                            .collect();
                        rules::subspace_conflict::can_close_mode_b_optimistic(
                            &node.tensor,
                            node.cap,
                            d.axis as usize,
                            &d.actions,
                            &phi.to_cert(),
                            &remaining,
                        )
                    } else {
                        false
                    };
                    if !keep {
                        Some(d.candidates.clone())
                    } else {
                        None
                    }
                }
                Phase::GenerateSplit(_) => None,
                _ => {
                    self.graph.nodes[parent].revision =
                        self.graph.nodes[parent].revision.wrapping_add(1);
                    self.set_phase(parent, Phase::Revisit);
                    self.schedule(parent);
                    None
                }
            };
            if let Some(cands) = invalidate {
                self.discard_open_branches(parent, |b| cands.contains(&b.key));
                self.schedule(parent);
            } else if matches!(self.graph.nodes[parent].phase, Phase::GenerateSplit(_)) {
                self.schedule(parent);
            }
        }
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
        let reserve = self.proof_reserve();
        let slot = match kind {
            LiftSlot::Primary => Some(LiftSlot::Primary),
            LiftSlot::Alternate if self.room(LiftJob::charge(terms.len()) + reserve) => None,
            LiftSlot::Alternate
                if parent == 0
                    && self.graph.retired_slots.contains(&(
                        edge.axis,
                        edge.x,
                        LiftSlot::Alternate,
                    )) =>
            {
                // Already used the emergency slot for this direction.
                // A new alternative must fit without evicting evidence.
                if !self.room(LiftJob::charge(terms.len())) {
                    return;
                }
                None
            }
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
        if parent == 0 {
            self.graph.root_progress(&mut self.root_basis, e);
        }
        if self.graph.nodes[e.to].refuted() {
            self.graph.metrics.cumulative_exclusions += 1;
            self.links[parent].cuts += 1;
            self.graph.metrics.exclusions += 1;
            let credit = Node::lift_reserve(self.graph.nodes[e.to].cap);
            self.graph.metrics.reclaimed_bytes = self
                .graph
                .metrics
                .reclaimed_bytes
                .saturating_add(credit as u64);
            self.release(credit);
        }
        if self.graph.nodes[parent].closed() {
            return;
        }
        if let Phase::Witness(w, origin) = &self.graph.nodes[e.to].phase {
            let witness = w.clone();
            let origin = *origin;
            self.enqueue_lift(parent, e, witness.clone(), origin, LiftSlot::Primary);
            self.invalidate_cover(parent, e);
            self.enqueue_orbit(parent, e, witness);
        }
        self.graph.nodes[parent].revision = self.graph.nodes[parent].revision.wrapping_add(1);
        self.set_phase(parent, Phase::Revisit);
        self.schedule(parent);
    }
    pub(super) fn settle(&mut self, id: Id, phase: Phase) {
        if self.graph.nodes[id].closed() || self.links[id].live == 0 {
            return;
        }
        let old = self.graph.nodes[id].bytes();
        let previous = std::mem::replace(&mut self.graph.nodes[id].phase, phase);
        let new = self.graph.nodes[id].bytes();
        let delta = new.saturating_sub(old);
        // A terminal answer is returned directly, never checkpointed.
        if id != 0 && !self.room(delta) {
            self.graph.nodes[id].phase = previous;
            self.postpone(id, delta);
            return;
        }
        self.graph.metrics.bytes += delta as u64;
        if new < old {
            self.release(old - new);
        }
        self.graph.metrics.live_open -= 1;
        self.graph.metrics.close(self.graph.nodes[id].refuted());
        if id == 0 {
            self.remove(id);
            self.graph.metrics.live_open = 0;
            // The common stop token cancels the entire graph in constant time.
            return;
        }
        self.obsolete_edges += Self::obsolete(&self.graph.nodes[id]);
        self.cancel(id);
        self.links[id].task = None;
        self.graph.nodes[id].blockers = None;
        for i in 0..self.links[id].parents.len() {
            let (parent, e) = self.links[id].parents[i];
            self.propagate(parent, e);
        }
        if let Some(bp) = self.links[id].branch_parents.clone() {
            for (parent, key_in) in *bp {
                self.propagate_branch(parent, key_in, id);
            }
        }
        if self.graph.nodes[id].refuted() {
            // A refutation can never issue alternate models.
            self.links[id].parents = Vec::new();
            self.links[id].branch_parents = None;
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
        let token = if id == 0 { 0 } else { self.device_base + id };
        if exchange.send(token, &node.tensor, node.cap, seed) {
            self.graph.metrics.dispatched += 1;
        }
    }

    /// Generate just one missing edge. Previously closed edges are reused
    /// even if a different hyperplane has become cheaper.
    fn generate(&mut self, id: Id, axis: usize, h: u32, mut next: u64, exchange: &dyn Exchange) {
        let n = self.graph.nodes[id].tensor.dims[axis];
        // Inspect at most a small chunk of already-admitted edges per turn.
        // Each stored cursor covers a prefix of immutable graph edges.
        for _ in 0..64 {
            let Some(x) = geometry::next_direction(n, h, next) else {
                if self.graph.cover_refuted(id, axis, h) {
                    if self.graph.cover_fits(id, axis, h) {
                        self.settle(id, Phase::Refuted(Recipe::Cover(axis, h)));
                        return;
                    }
                    // Search can reach wider covers than the SDT v2 opcode
                    // can express. Such a cover cannot be used as evidence.
                    self.graph.metrics.proof_limits += 1;
                }
                self.graph.nodes[id].phase = Phase::Waiting;
                return;
            };
            next = u64::from(x) + 1;
            if self.graph.nodes[id].edge(axis, x).is_some() {
                continue;
            }
            let Some(e) = self.connect(id, axis, x) else {
                // Allocation failed. The saved cursor still includes x.
                return;
            };
            self.inspect_child(e, exchange);
            break;
        }
        // A cache hit on a solved child already queued a revisit.
        if matches!(self.graph.nodes[id].phase, Phase::Generate { .. }) {
            self.links[id].task_mut().cursor = Some((axis, h, next));
            self.graph.nodes[id].phase = Phase::Generate { axis, h, next };
            self.schedule(id);
        }
    }

    fn generate_orbit(&mut self, id: Id, exchange: &dyn Exchange) {
        let mut next_edge = None;
        let mut finished = false;
        {
            let node = &self.graph.nodes[id];
            let Phase::GenerateOrbit(ref data) = node.phase else {
                return;
            };
            let mut next = data.next;
            for _ in 0..64 {
                let Some(&(ra, rx)) = data.reps.get(next) else {
                    finished = true;
                    break;
                };
                if node.edge(ra as usize, rx).is_some() {
                    next += 1;
                    continue;
                }
                next_edge = Some((ra as usize, rx, next));
                break;
            }
            if next_edge.is_none() && !finished {
                if let Phase::GenerateOrbit(ref mut data) = self.graph.nodes[id].phase {
                    data.next = next;
                }
                self.schedule(id);
                return;
            }
        }
        if let Some((ra, rx, next)) = next_edge {
            if let Phase::GenerateOrbit(ref mut data) = self.graph.nodes[id].phase {
                data.next = next;
            }
            let Some(e) = self.connect(id, ra, rx) else {
                return;
            };
            self.inspect_child(e, exchange);
            if let Phase::GenerateOrbit(ref mut data) = self.graph.nodes[id].phase {
                data.next = next + 1;
            }
            if matches!(self.graph.nodes[id].phase, Phase::GenerateOrbit(_)) {
                self.schedule(id);
            }
            return;
        }
        if finished {
            let data = match &self.graph.nodes[id].phase {
                Phase::GenerateOrbit(d) => OrbitCoverData {
                    axis: d.axis,
                    h: d.h,
                    actions: d.actions.clone(),
                    reps: d.reps.clone(),
                },
                _ => return,
            };
            if self.graph.orbit_cover_refuted(id, &data.reps) {
                if self.graph.orbit_cover_fits(id, &data) {
                    self.settle(id, Phase::Refuted(Recipe::OrbitCover(Box::new(data))));
                    return;
                }
                self.graph.metrics.proof_limits += 1;
            }
            self.set_phase(id, Phase::Waiting);
        }
    }

    pub(super) fn try_close_split(&mut self, id: Id) -> bool {
        let (axis, actions, phi, candidates) = {
            let Phase::GenerateSplit(ref d) = self.graph.nodes[id].phase else {
                return false;
            };
            (
                d.axis,
                d.actions.clone(),
                d.phi.as_ref().map(BlockMapWire::to_cert),
                d.candidates.clone(),
            )
        };
        let node = &self.graph.nodes[id];
        let mut refuted_keys: Vec<BranchKey> = Vec::new();
        let mut refuted_metas = Vec::new();
        for key_in in &candidates {
            if let Some(b) = node.branch(key_in)
                && self.graph.nodes[b.to].refuted()
                && let Ok(meta) = key_in.rep_meta(node.cap)
            {
                refuted_keys.push(key_in.clone());
                refuted_metas.push(meta);
            }
        }
        if refuted_metas.is_empty() {
            return false;
        }
        let close_b = Budget::new(100_000, Duration::from_millis(100));
        let Some((chosen, conclusion_bytes)) = rules::subspace_conflict::try_close_split_meta(
            &node.tensor,
            node.cap,
            axis as usize,
            &actions,
            phi.as_ref(),
            &refuted_metas,
            &close_b,
        ) else {
            return false;
        };
        let reps: Vec<BranchKey> = chosen.into_iter().map(|i| refuted_keys[i].clone()).collect();
        let recipe = SubspaceConflictRecipe {
            axis,
            actions,
            reps,
            conclusion_bytes,
        };
        if self.graph.split_fits(id, &recipe) {
            self.settle(id, Phase::Refuted(Recipe::Split(Box::new(recipe))));
            true
        } else {
            self.graph.metrics.proof_limits += 1;
            false
        }
    }

    fn generate_split(&mut self, id: Id, exchange: &dyn Exchange) {
        if self.try_close_split(id) {
            return;
        }
        let mut next_key = None;
        let mut finished = false;
        {
            let node = &self.graph.nodes[id];
            let Phase::GenerateSplit(ref data) = node.phase else {
                return;
            };
            let mut next = data.next;
            for _ in 0..64 {
                let Some(key_in) = data.candidates.get(next) else {
                    finished = true;
                    break;
                };
                if node.branch(key_in).is_some() {
                    next += 1;
                    continue;
                }
                next_key = Some((key_in.clone(), next));
                break;
            }
            if next_key.is_none() && !finished {
                if let Phase::GenerateSplit(ref mut data) = self.graph.nodes[id].phase {
                    data.next = next;
                }
                self.schedule(id);
                return;
            }
        }
        if let Some((key_in, next)) = next_key {
            if let Phase::GenerateSplit(ref mut data) = self.graph.nodes[id].phase {
                data.next = next;
            }
            let Some(to) = self.connect_branch(id, key_in) else {
                return;
            };
            self.inspect_branch_child(to, exchange);
            if let Phase::GenerateSplit(ref mut data) = self.graph.nodes[id].phase {
                data.next = next + 1;
            }
            if matches!(self.graph.nodes[id].phase, Phase::GenerateSplit(_)) {
                self.schedule(id);
            }
            return;
        }
        if finished {
            if self.try_close_split(id) {
                return;
            }
            let any_open = {
                let node = &self.graph.nodes[id];
                let Phase::GenerateSplit(ref data) = node.phase else {
                    return;
                };
                data.candidates.iter().any(|k| {
                    node.branch(k)
                        .is_some_and(|b| !self.graph.nodes[b.to].closed())
                })
            };
            if !any_open {
                self.set_phase(id, Phase::Waiting);
            }
        }
    }

    fn inspect_branch_child(&mut self, to: Id, exchange: &dyn Exchange) {
        let child = &self.graph.nodes[to];
        if matches!(child.phase, Phase::Fresh)
            && !self.links[to].running
            && child.cap >= child.tensor.bits.len()
        {
            let terms = child.tensor.terms();
            if child.tensor.verified(&terms) {
                self.settle(to, Phase::Witness(terms, Origin::Local));
            }
        } else if !child.closed()
            && (self.graph.metrics.expanded < 16 || self.graph.metrics.expanded.is_multiple_of(16))
        {
            self.send(to, exchange)
        }
    }

    fn inspect_child(&mut self, e: Edge, exchange: &dyn Exchange) {
        let child = &self.graph.nodes[e.to];
        if matches!(child.phase, Phase::Fresh)
            && !self.links[e.to].running
            && child.cap >= child.tensor.bits.len()
        {
            // This entire cover is already blocked by a coordinate
            // model. Return it before spawning more siblings, with the
            // same parent notification and lifting as a worker model.
            let terms = child.tensor.terms();
            if child.tensor.verified(&terms) {
                self.settle(e.to, Phase::Witness(terms, Origin::Local));
            }
        } else if !child.closed()
            && (self.graph.metrics.expanded < 16 || self.graph.metrics.expanded.is_multiple_of(16))
        {
            self.send(e.to, exchange)
        }
    }

    fn idle(&self) -> bool {
        self.ready.is_empty()
            && self.orbit_jobs.is_empty()
            && self.graph.lifts.is_empty()
            && self.trials.as_ref().is_none_or(|ids| ids.is_empty())
            && (self.deferred.is_empty() || self.sweep.as_ref().is_some_and(|ids| ids.is_empty()))
    }

    // Only while the bridge would otherwise be parked. Allow one finite
    // batch per live, memory-blocked generator, after regular lifts and
    // the initial sweep are exhausted. Never alter the admitted prefix.
    fn trial(&mut self) -> Option<(Id, Work)> {
        let ids = self.trials.get_or_insert(0..self.graph.nodes.len());
        for id in ids.by_ref().take(128) {
            let link = &self.links[id];
            if link.memory_wait == 0 || link.live == 0 || link.running || link.queued().is_some() {
                continue;
            }
            let node = &self.graph.nodes[id];
            match &node.phase {
                Phase::Generate { axis, h, next } => {
                    let mut cursor = *next;
                    let mut xs = Vec::new();
                    for _ in 0..128 {
                        let Some(x) =
                            geometry::next_direction(node.tensor.dims[*axis], *h, cursor)
                        else {
                            break;
                        };
                        if node.edge(*axis, x).is_none() {
                            xs.push(x);
                        }
                        cursor = u64::from(x) + 1;
                    }
                    if !xs.is_empty() {
                        return Some((id, Work::Trial { axis: *axis, xs }));
                    }
                }
                Phase::GenerateOrbit(data) => {
                    let mut target_axis = data.axis;
                    let mut xs: Vec<u32> = data.reps[data.next..]
                        .iter()
                        .filter(|&&(ra, rx)| {
                            ra as usize == target_axis && node.edge(ra as usize, rx).is_none()
                        })
                        .take(128)
                        .map(|&(_, rx)| rx)
                        .collect();
                    if xs.is_empty()
                        && let Some(&(ra, _)) = data.reps[data.next..]
                            .iter()
                            .find(|&&(ra, rx)| node.edge(ra as usize, rx).is_none())
                    {
                        target_axis = ra as usize;
                        xs = data.reps[data.next..]
                            .iter()
                            .filter(|&&(a, rx)| {
                                a as usize == target_axis && node.edge(a as usize, rx).is_none()
                            })
                            .take(128)
                            .map(|&(_, rx)| rx)
                            .collect();
                    }
                    if !xs.is_empty() {
                        return Some((
                            id,
                            Work::Trial {
                                axis: target_axis,
                                xs,
                            },
                        ));
                    }
                }
                _ => continue,
            }
        }
        None
    }

    fn pressure(&mut self) -> Option<(Id, Work)> {
        if self.deferred.is_empty() {
            return None;
        }
        // Freeze the upper bound. Even if charged lift jobs release space,
        // newly admitted nodes cannot extend or restart this pass. Cap the
        // coordinator work between cancellation and device-queue checks.
        let ids = self.sweep.get_or_insert(0..self.graph.nodes.len());
        for id in ids.by_ref().take(128) {
            let link = &self.links[id];
            let node = &self.graph.nodes[id];
            if link.live == 0 || link.running || link.queued().is_some() || node.closed() {
                continue;
            }
            // Like Lift, this reads only the immutable tensor and cap. Do
            // not claim the generator or suppress a concurrent parent wake.
            let leaf = id != 0 && node.edges.is_empty();
            return Some((id, Work::Pressure { leaf }));
        }
        None
    }

    // A pressure pass can rescan 65,536 cells while a lift advances a
    // single Gray chunk. Give each sweep a share of the FIFO rotation,
    // with more frequent admissions as the lift backlog shrinks. Power
    // of two periods guarantee a turn even when the backlog fluctuates.
    fn sweep_period(backlog: usize) -> u64 {
        backlog.div_ceil(32).clamp(4, 256).next_power_of_two() as u64
    }

    fn work(&mut self, turn: u64, exchange: &dyn Exchange) -> Result<Option<(Id, Work)>> {
        if self.ready.is_empty() {
            self.release(0);
        }
        // A saturated graph may retain millions of Gray chunks. Share
        // admissions with FIFO lifts only once ordinary work is drained.
        if self.ready.is_empty()
            && (self.graph.lifts.is_empty()
                || turn.is_multiple_of(Self::sweep_period(self.graph.lifts.len())))
            && let Some(work) = self.pressure()
        {
            return Ok(Some(work));
        }
        // Dispatch incremental orbit propagation shallowest-first on a bounded
        // share of turns so workers never starve normal exploration or lifts.
        if !self.orbit_jobs.is_empty() && (turn.is_multiple_of(4) || self.ready.is_empty()) {
            while let Some((_, job)) = self.orbit_jobs.pop_first() {
                if self.links[job.parent].live > 0 && !self.graph.nodes[job.parent].closed() {
                    return Ok(Some((
                        job.parent,
                        Work::Orbit {
                            axis: job.axis,
                            x: job.x,
                            witness: job.witness,
                        },
                    )));
                }
                self.orbit_stats.skipped += 1;
            }
        }
        // Continue every fiber in FIFO order. While competing with active
        // high-slack reductions, reserve fewer turns for long Gray walks.
        let lift_period = if self.root_sample > 0 { 8 } else { 4 };
        if turn.is_multiple_of(lift_period) || self.ready.is_empty() {
            while let Some(job) = self.graph.lifts.pop_front() {
                if self.links[job.parent].live > 0 && !self.graph.nodes[job.parent].closed() {
                    return Ok(Some((job.parent, Work::Lift(job))));
                }
                self.release_lift(&job);
            }
        }
        if self.ready.is_empty() && self.trials.is_some() {
            return Ok(self.trial());
        }
        let Some(p) = self.ready.first().copied() else {
            return Ok(None);
        };
        let id = if turn % 16 == 15 {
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
        if matches!(node.phase, Phase::GenerateOrbit(_)) {
            self.generate_orbit(id, exchange);
            return Ok(None);
        }
        if matches!(node.phase, Phase::GenerateSplit(_)) {
            self.generate_split(id, exchange);
            return Ok(None);
        }
        debug_assert!(!node.closed());
        let fresh = matches!(node.phase, Phase::Fresh);
        let depth = self.graph.nodes[0].cap.saturating_sub(node.cap);
        let (excluded, feasible) = self.graph.masks(id);
        let (blocked_branches, refuted_branches) = if let Some(branches) = &node.branches {
            let mut blocked = Vec::new();
            let mut refuted = Vec::new();
            for b in branches.iter() {
                match self.graph.nodes[b.to].direction() {
                    Direction::Feasible => blocked.push(b.key.clone()),
                    Direction::Excluded => refuted.push(b.key.clone()),
                    Direction::Open => (),
                }
            }
            (blocked, refuted)
        } else {
            (Vec::new(), Vec::new())
        };
        if id == 0 && exchange.enabled() {
            exchange.exclude(excluded.clone())
        }
        let mut bans = Vec::new();
        if !fresh
            && self.links[id].cuts != 0
            && restriction_can_fit(node.tensor.dims, node.cap, &excluded)
        {
            let eligible: [bool; 3] = std::array::from_fn(|axis| {
                !excluded[axis].is_empty() && rules::can_revisit(&node.tensor, node.cap, axis)
            });
            // The checker accepts at most 65535 exclusions per Restricted
            // node. A subset remains sound. Keep the full geometric masks.
            for &e in &node.edges {
                if eligible[e.axis] && self.graph.nodes[e.to].refuted() {
                    let Ok(summary) = self.graph.summary(e.to, 0) else {
                        break;
                    };
                    bans.push((e, summary.clone()));
                    if bans.len() == u16::MAX as usize {
                        break;
                    }
                }
            }
        }
        self.links[id].running = true;
        Ok(Some((
            id,
            Work::Explore {
                packing_done: self.links[id].packing_done,
                revision: node.revision,
                depth,
                fresh,
                excluded,
                feasible,
                blocked_branches,
                refuted_branches,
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
    // A worker can finish after further children close. Replay exactly
    // the directions it used, in order, never the parent's current masks.
    fn refute(&mut self, id: Id, proof: Refutation, optional: bool) -> Result<()> {
        let node = &self.graph.nodes[id];
        let prepared = match proof {
            Refutation::Local(prepared) => prepared,
            Refutation::Restricted(plan) => {
                let mut fuel = ProofBudget::default();
                let p = plan.prove(|axis, x| {
                    let e = node
                        .edge(axis as usize, x)
                        .context("missing restriction edge")?;
                    self.graph.premise(id, e, 2, &mut fuel)
                })?;
                Recipe::prepare(&node.tensor, node.cap, &p)
            }
        };
        let Some((recipe, summary)) = prepared else {
            self.graph.metrics.proof_limits += 1;
            if !optional {
                self.set_phase(id, Phase::Waiting);
            }
            return Ok(());
        };
        // An optional pressure result must not postpone a new revisit.
        if optional && !self.room(recipe.charge().saturating_sub(node.witness_reserve())) {
            return Ok(());
        }
        self.settle(id, Phase::Refuted(recipe));
        if self.graph.nodes[id].refuted() {
            let _ = self.graph.nodes[id].summary.set(summary);
            let credit = self.proof_batch.add(&mut self.graph, id)?;
            if credit != 0 {
                self.release(credit);
            }
        }
        Ok(())
    }

    fn finish(&mut self, c: Completion, exchange: &dyn Exchange, expired: bool) -> Result<()> {
        let id = c.id;
        self.graph.totals.include(&c.stats);
        let skip = self.links[id].live == 0 || self.graph.nodes[id].closed();
        match c.update {
            Update::Orbit(result) => {
                self.orbit_stats.worker_s += result.worker_s;
                if skip {
                    self.orbit_stats.skipped += 1;
                    return Ok(());
                }
                self.apply_orbit(id, result)?;
            }
            Update::Pressure(outcome) => {
                if skip {
                    return Ok(());
                }
                self.graph.metrics.expanded += 1;
                match outcome {
                    RuleOutcome::Open => (),
                    RuleOutcome::Model(w) => self.candidate(id, w, Origin::Local)?,
                    RuleOutcome::Excluded(p) => self.refute(id, p, true)?,
                }
            }
            Update::Lift(mut job, chunk) => {
                let origin = job.origin;
                if !skip {
                    self.record_fiber(&job, &chunk);
                }
                if chunk.residual != usize::MAX || chunk.one_slot.is_some() {
                    self.graph.metrics.lifted += 1;
                    exchange.lift(chunk.residual);
                    if job.offset == 0 && origin == Origin::Device {
                        self.graph.metrics.gpu_lifts += 1;
                    }
                    if chunk.model.is_some() {
                        self.graph.metrics.lift_hits += 1;
                    }
                }
                let max_offset = match origin {
                    Origin::Device => 1u64 << 20,
                    Origin::Local => 1u64 << 16,
                };
                if let Some(offset) = chunk.next
                    && !skip
                    && offset < max_offset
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
            Update::Local(revision, outcome, cover, split, timed_out, proposals) => {
                self.links[id].running = false;
                if skip {
                    return Ok(());
                }
                if id != 0 {
                    let bucket = DescendantGate::bucket(&self.graph.nodes[id]);
                    self.descendant_gate.record(bucket, &c.stats);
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
                            if timed_out && cover.is_none() && split.is_none() {
                                // Keep Fresh/Revisit for the next invocation.
                                // A new child result can also wake this node.
                                return Ok(());
                            }
                            if let Some(split_state) = split {
                                let old_charge = match &self.graph.nodes[id].phase {
                                    Phase::GenerateSplit(d) => split_state_charge(d),
                                    Phase::GenerateOrbit(d) => orbit_charge(&d.actions, &d.reps),
                                    _ => 0,
                                };
                                let new_charge = split_state_charge(&split_state);
                                let delta = new_charge.saturating_sub(old_charge);
                                if !self.room(delta) {
                                    self.postpone(id, delta);
                                    return Ok(());
                                }
                                self.links[id].task_mut().cursor = None;
                                self.set_phase(id, Phase::GenerateSplit(Box::new(split_state)));
                                self.schedule(id);
                                return Ok(());
                            }
                            let cursor = self.links[id].cursor();
                            match cover {
                                None => {
                                    self.set_phase(id, Phase::Waiting);
                                }
                                Some(geometry::CoverChoice::Plain(axis, h)) => {
                                    let next = match cursor {
                                        Some((a, mask, offset)) if (axis, h) == (a, mask) => offset,
                                        _ => 1,
                                    };
                                    self.set_phase(id, Phase::Generate { axis, h, next });
                                    self.links[id].task_mut().cursor = Some((axis, h, next));
                                    for proposal in proposals {
                                        let x = proposal.x;
                                        if !matches!(
                                            self.graph.nodes[id].phase,
                                            Phase::Generate { .. }
                                        ) {
                                            break;
                                        }
                                        if self.graph.nodes[id].revision != revision
                                            || proposal.axis != axis
                                            || self.graph.nodes[id].edge(axis, x).is_some()
                                        {
                                            break;
                                        }
                                        let Some(edge) = self.admit(id, proposal) else {
                                            return Ok(());
                                        };
                                        self.inspect_child(edge, exchange);
                                        if !matches!(
                                            self.graph.nodes[id].phase,
                                            Phase::Generate { .. }
                                        ) {
                                            break;
                                        }
                                        let next = u64::from(x) + 1;
                                        self.links[id].task_mut().cursor = Some((axis, h, next));
                                        self.graph.nodes[id].phase =
                                            Phase::Generate { axis, h, next };
                                    }
                                }
                                Some(geometry::CoverChoice::Orbit(plan)) => {
                                    let old_charge = match &self.graph.nodes[id].phase {
                                        Phase::GenerateOrbit(d) => orbit_charge(&d.actions, &d.reps),
                                        _ => 0,
                                    };
                                    let new_charge = orbit_charge(&plan.actions, &plan.reps);
                                    let delta = new_charge.saturating_sub(old_charge);
                                    if !self.room(delta) {
                                        self.postpone(id, delta);
                                        return Ok(());
                                    }
                                    self.links[id].task_mut().cursor = None;
                                    self.set_phase(
                                        id,
                                        Phase::GenerateOrbit(Box::new(OrbitState {
                                            axis: plan.axis,
                                            h: plan.h,
                                            actions: plan.actions,
                                            reps: plan.reps,
                                            next: 0,
                                        })),
                                    );
                                    for (idx, proposal) in proposals.into_iter().enumerate() {
                                        let Phase::GenerateOrbit(ref data) =
                                            self.graph.nodes[id].phase
                                        else {
                                            break;
                                        };
                                        if self.graph.nodes[id].revision != revision
                                            || data.reps.get(idx)
                                                != Some(&(proposal.axis as u8, proposal.x))
                                            || self.graph.nodes[id]
                                                .edge(proposal.axis, proposal.x)
                                                .is_some()
                                        {
                                            break;
                                        }
                                        let Some(edge) = self.admit(id, proposal) else {
                                            return Ok(());
                                        };
                                        self.inspect_child(edge, exchange);
                                        if let Phase::GenerateOrbit(ref mut data) =
                                            self.graph.nodes[id].phase
                                        {
                                            data.next = idx + 1;
                                        } else {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        self.schedule(id)
                    }
                    RuleOutcome::Excluded(p) => self.refute(id, p, false)?,
                    RuleOutcome::Model(w) => self.candidate(id, w, Origin::Local)?,
                }
            }
        }
        Ok(())
    }

    // Freeze the chosen cover for one pass. No descendant can generate
    // grandchildren until the last batch has returned. Admission still
    // observes the normal memory limit and canonical sharing rules.
    fn scan_root(
        &mut self,
        b: &Budget,
        pool: &rayon::ThreadPool,
        exchange: &dyn Exchange,
    ) -> Result<()> {
        use rayon::prelude::*;
        let root = &self.graph.nodes[0];
        if root.cap == 0 || root.closed() || b.expired() {
            return Ok(());
        }
        let (cuts, models) = self.graph.masks(0);
        let cover = match &root.phase {
            Phase::Generate { axis, h, .. } => Some(geometry::CoverChoice::Plain(*axis, *h)),
            Phase::GenerateOrbit(d) => Some(geometry::CoverChoice::Orbit(geometry::OrbitPlan {
                axis: d.axis,
                h: d.h,
                actions: d.actions.clone(),
                reps: d.reps.clone(),
            })),
            Phase::GenerateSplit(_) => return Ok(()),
            _ => geometry::choose_cover_or_orbit(&root.tensor, root.cap, 0, &cuts, &models, b),
        };
        let Some(cover) = cover else {
            return Ok(());
        };
        let (targets, orbit_plan): (Vec<(usize, u32)>, Option<geometry::OrbitPlan>) = match cover {
            geometry::CoverChoice::Plain(axis, h) => {
                let n = root.tensor.dims[axis];
                if 1usize << (n - 1) > MAX_COVER_CHILDREN {
                    return Ok(());
                }
                (
                    sudriter_cert::directions(n, h)
                        .into_iter()
                        .map(|x| (axis, x))
                        .collect(),
                    None,
                )
            }
            geometry::CoverChoice::Orbit(plan) => {
                let targets = plan.reps.iter().map(|&(a, x)| (a as usize, x)).collect();
                (targets, Some(plan))
            }
        };
        let mut saw_witness = false;
        for batch in targets.chunks(32) {
            if b.expired() || self.graph.nodes[0].closed() || saw_witness {
                break;
            }
            let mut ids = BTreeSet::new();
            let mut full = false;
            for &(axis, x) in batch {
                let edge = self.graph.nodes[0]
                    .edge(axis, x)
                    .or_else(|| self.connect(0, axis, x));
                let Some(e) = edge else {
                    full = true;
                    break;
                };
                self.inspect_child(e, exchange);
                if matches!(self.graph.nodes[e.to].phase, Phase::Witness(..)) {
                    if let Some(ref plan) = orbit_plan {
                        let span = rules::orbit_transport::orbit_span(
                            self.graph.nodes[0].tensor.dims,
                            &plan.actions,
                            axis,
                            x,
                        );
                        for (oa, xs) in span.into_iter().enumerate() {
                            for ox in xs {
                                self.record_blocker(0, oa, ox);
                            }
                        }
                        saw_witness = true;
                        break;
                    }
                } else if matches!(self.graph.nodes[e.to].phase, Phase::Fresh)
                    && !self.links[e.to].packing_done
                {
                    ids.insert(e.to);
                }
            }
            let jobs: Vec<_> = ids
                .into_iter()
                .map(|id| {
                    let node = &self.graph.nodes[id];
                    (id, NodeState::new(node.tensor.clone(), node.cap))
                })
                .collect();
            let results = pool.install(|| {
                jobs.into_par_iter()
                    .map(|(id, mut state)| {
                        let mut local = b.clone();
                        local.stats = Arc::default();
                        local.frontier = true;
                        local.branch_stop = Some(Arc::default());
                        let mut answer = dispatch(
                            &rules::concision::Concision,
                            &mut state,
                            EventMask::ROOT,
                            &local,
                        );
                        if matches!(answer, RuleOutcome::Open) {
                            answer = dispatch(
                                &rules::packing::Packing,
                                &mut state,
                                EventMask::ROOT,
                                &local,
                            );
                        }
                        if matches!(answer, RuleOutcome::Open) {
                            answer = coding::scan(&mut state, &local);
                        }
                        (id, prepare(&state, answer), local.stats)
                    })
                    .collect::<Vec<_>>()
            });
            for (id, answer, stats) in results {
                self.graph.totals.include(&stats);
                match answer {
                    RuleOutcome::Open => self.links[id].packing_done = !b.expired(),
                    RuleOutcome::Excluded(p) => self.refute(id, p, false)?,
                    RuleOutcome::Model(w) => {
                        self.candidate(id, w, Origin::Local)?;
                        if let Some(ref plan) = orbit_plan
                            && self.graph.nodes[id].closed()
                        {
                            let dims = self.graph.nodes[0].tensor.dims;
                            let hits: Vec<(usize, u32)> = self.graph.nodes[0]
                                .edges
                                .iter()
                                .filter(|e| e.to == id)
                                .map(|e| (e.axis, e.x))
                                .collect();
                            for (a, x) in hits {
                                let span = rules::orbit_transport::orbit_span(
                                    dims,
                                    &plan.actions,
                                    a,
                                    x,
                                );
                                for (oa, xs) in span.into_iter().enumerate() {
                                    for ox in xs {
                                        self.record_blocker(0, oa, ox);
                                    }
                                }
                            }
                            saw_witness = true;
                        }
                    }
                }
            }
            if full {
                break;
            }
        }
        if !saw_witness
            && !self.graph.nodes[0].closed()
            && let Some(plan) = orbit_plan
            && self.graph.orbit_cover_refuted(0, &plan.reps)
        {
            let data = OrbitCoverData {
                axis: plan.axis,
                h: plan.h,
                actions: plan.actions,
                reps: plan.reps,
            };
            if self.graph.orbit_cover_fits(0, &data) {
                self.settle(0, Phase::Refuted(Recipe::OrbitCover(Box::new(data))));
            } else {
                self.graph.metrics.proof_limits += 1;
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
                self.graph.metrics.live_open = 0;
                self.graph
                    .metrics
                    .close(matches!(result, RuleOutcome::Excluded(_)));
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
                let proof = Step::Flat(axis as u8);
                let recipe = Recipe::local(&root.tensor, root.cap, &proof)
                    .context("cannot record root flattening proof")?;
                exchange.decide(RuleOutcome::Excluded(proof))?;
                self.settle(0, Phase::Refuted(recipe));
                return Ok(());
            }
            b.stats
                .root_lower
                .fetch_max(*ranks.iter().max().unwrap() as u64, Relaxed);
            if !b.expired() {
                let start = Instant::now();
                let calls = &b.stats.calls[RuleId::Packing as usize];
                let before = calls.load(Relaxed);
                let result = pool.install(|| refresh_packing(root, b));
                let result = result.or_else(|| pool.install(|| coding::refresh(root, b)));
                let ran = calls.load(Relaxed).saturating_sub(before);
                if ran != 0 {
                    exchange.observe(start, Instant::now(), 0, ran);
                }
                if let Some((proof, recipe)) = result {
                    exchange.decide(RuleOutcome::Excluded(proof))?;
                    self.settle(0, Phase::Refuted(recipe));
                    return Ok(());
                }
            }
        }
        if let Some(seed) = self.seed {
            self.seed_len = seed.len();
            self.seed_orbit(seed, b, exchange)?;
        }
        self.configure_orbit_propagate(state.orbit_propagate_config());
        self.scan_root(b, pool, exchange)?;
        if exchange.enabled() {
            exchange.exclude(self.graph.masks(0).0);
            self.send(0, exchange);
        }
        state.publish(&self.graph);
        state.publish_orbit_propagate(self.orbit_stats);
        let workers = pool.current_num_threads();
        let mut active = 0;
        let mut last_update = Instant::now();
        let mut revalidation = state.revalidation_timer();
        // Keep a second wave ready for thieves. A single-owner priority
        // queue supplies batches. Each task holds immutable tensors, its own
        // counters and cancellation token. No worker ever locks the DAG.
        const MAX_BATCH: usize = 4;
        let capacity = workers * MAX_BATCH * 2;
        let completed = crossbeam_queue::ArrayQueue::new(capacity);
        let coordinator = std::thread::current();
        let receiver = &completed;
        pool.in_place_scope(|scope| -> Result<()> {
            loop {
                let expired = b.expired();
                let mut revalidating = false;
                if !expired && !self.graph.nodes[0].closed() {
                    if let Some(seed) = exchange.improved_seed(self.seed_len) {
                        self.seed_len = seed.len();
                        if seed.len() <= self.graph.nodes[0].cap {
                            self.candidate(0, seed, Origin::Device)?;
                        } else {
                            self.seed_orbit(&seed, b, exchange)?;
                        }
                    }
                    if active == 0 && self.reclaim_paused() {
                        self.graph.metrics.idle = true;
                        state.publish(&self.graph);
                        break;
                    }
                    self.update_order();
                    // Drain CPU completions before moving IDs. The device
                    // continues independently and uses generation tokens.
                    let collecting = self.collection_due();
                    if collecting && active == 0 {
                        self.collect();
                        continue;
                    }
                    if let Some(timer) = &mut revalidation
                        && !collecting && !self.graph.nodes[0].closed() && timer.due()
                    {
                        if active == 0 {
                            let before = self.graph.metrics;
                            state.publish(&self.graph);
                            timer.begin(&before);
                            let result = pool.install(|| self.revalidate_with_budget(b));
                            timer.finish(&before, &self.graph.metrics, matches!(result, Ok(true)));
                            state.publish(&self.graph);
                            result?;
                            continue;
                        }
                        revalidating = true;
                    }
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
                            if let Some(id) = self.device_node(id) {
                                self.candidate(id, terms, Origin::Device)?;
                            }
                        }
                    }
                    if self.transported.is_some() && !self.graph.nodes[0].closed() {
                        self.extend_inputs(b, exchange)?;
                    }
                    // Bound outstanding tasks and return to promotion after
                    // each small set of admissions. No GPU event gates a job.
                    let mut batch = Vec::new();
                    for _ in 0..capacity * 2 {
                        if collecting
                            || revalidating
                            || active >= capacity
                            || self.graph.nodes[0].closed()
                            || b.expired()
                        {
                            break;
                        }
                        self.graph.turn += 1;
                        let Some((id, work)) = self.work(self.graph.turn, exchange)? else {
                            if self.ready.is_empty()
                                && self.graph.lifts.is_empty()
                                && self.orbit_jobs.is_empty()
                            {
                                break;
                            }
                            continue;
                        };
                        let node = &self.graph.nodes[id];
                        let s = NodeState::new(node.tensor.clone(), node.cap);
                        let mut local = b.clone();
                        local.stats = Arc::default();
                        local.branch_stop = Some(
                            self.links[id]
                                .task_mut()
                                .cancel
                                .get_or_insert_with(Default::default)
                                .clone(),
                        );
                        local.frontier = id != 0;
                        if id != 0
                            && let Work::Explore { fresh, .. } = work
                        {
                            let bucket = DescendantGate::bucket(node);
                            local.skip_rules = self.descendant_gate.next_mask(bucket, fresh);
                        }
                        let gap = node
                            .cap
                            .saturating_sub(*node.tensor.dims.iter().max().unwrap());
                        // A bounded pass lets other leaves advance even if
                        // a nested exact search consumes its entire slice.
                        let scale = if gap <= 5 { 4 } else { 1 };
                        local.nodes = match work {
                            Work::Lift(_) => local.nodes.clamp(1, 16384),
                            Work::Orbit { .. } => local.nodes.clamp(1, 4096),
                            Work::Pressure { .. } | Work::Trial { .. } => {
                                // Full per-cell allowances only for grids
                                // with at most 64 cells. Otherwise preserve
                                // the shared frontier budget across cells.
                                let [a, b, _] = node.tensor.dims;
                                local.frontier = a + b > 8;
                                local.nodes.min(65536)
                            }
                            Work::Explore { .. } => local.nodes.min(8192 * scale),
                        };
                        let millis =
                            if self.links[id].retry || matches!(work, Work::Pressure { .. }) {
                                128
                            } else {
                                32
                            };
                        let slice = Duration::from_millis(millis * scale as u64);
                        batch.push((work, id, s, local, slice));
                        active += 1;
                        // Single jobs for shallow queues. Under load coalesce
                        // up to four adjacent admissions into a stealable job.
                        if batch.len() >= (self.ready.len() / workers).clamp(1, MAX_BATCH)
                            || active == capacity
                        {
                            submit(scope, std::mem::take(&mut batch), receiver, &coordinator);
                        }
                    }
                    if !batch.is_empty() {
                        submit(scope, batch, receiver, &coordinator);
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
                self.graph.metrics.idle = active == 0 && self.idle();
                if last_update.elapsed() >= Duration::from_millis(100) {
                    state.publish(&self.graph);
                    state.publish_orbit_propagate(self.orbit_stats);
                    last_update = Instant::now();
                }
                if active == 0 {
                    if expired {
                        break;
                    }
                    if self.idle() {
                        if self.collection_due() {
                            continue;
                        }
                        if exchange.enabled()
                            && self.graph.metrics.memory_pending > 0
                            && self.trials.is_none()
                        {
                            self.trials = Some(0..self.graph.nodes.len());
                            continue;
                        }
                        let _ = b.stats.reduction_open.set(Instant::now());
                        if !exchange.enabled() {
                            // Even a graph with no obsolete edges can be full.
                            // Count the exhausted pressure sweep before the CLI
                            // re-enters this same target with a fresh scheduler.
                            if self.graph.metrics.memory_pending != 0 {
                                self.observe_pressure();
                            }
                            break;
                        }
                        // A finite search can exhaust all covers. Leave room
                        // for further models without spinning an idle core.
                        std::thread::park_timeout(Duration::from_millis(1));
                    }
                    continue;
                }
                // Generating edges consumes admission turns without
                // launching work. Keep feeding free lanes in that case.
                let Some(first) = receiver.pop() else {
                    if active >= capacity
                        || expired
                        || revalidating
                        || (self.ready.is_empty() && self.orbit_jobs.is_empty())
                        || self.collection_due()
                    {
                        // Each completed batch deposits a wake token, even
                        // if it wins the race against this park.
                        std::thread::park();
                    }
                    continue;
                };
                for results in std::iter::once(first).chain(std::iter::from_fn(|| receiver.pop())) {
                    let batch = results.map_err(|_| anyhow::anyhow!("frontier worker panicked"))?;
                    active -= batch.len();
                    for (done, start, end) in batch {
                        if self.graph.nodes[0].closed() {
                            break;
                        }
                        let calls = done.stats.calls.iter().map(|x| x.load(Relaxed)).sum();
                        exchange.observe(
                            start,
                            end,
                            u64::from(!matches!(done.update, Update::Lift(..) | Update::Orbit(..))),
                            calls,
                        );
                        self.finish(done, exchange, b.expired())?;
                    }
                }
            }
            state.publish_orbit_propagate(self.orbit_stats);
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
    fn lost_support_only_delays_high_gap_generators() {
        let root = Node::new(TensorF2::zero([8, 8, 9]), 20);
        let mut child = Node::new(TensorF2::zero([4, 6, 8]), 15);
        assert_eq!(Scheduler::queue_gap(&root, &child), 7);
        child.phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 1,
        };
        assert_eq!(Scheduler::queue_gap(&root, &child), 9);
        child.tensor = TensorF2::zero([6, 6, 8]);
        assert_eq!(Scheduler::queue_gap(&root, &child), 7);
        child.tensor = TensorF2::zero([4, 6, 8]);
        child.phase = Phase::Revisit;
        assert_eq!(Scheduler::queue_gap(&root, &child), 7);
        child.phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 1,
        };
        child.tensor = TensorF2::zero([3, 5, 8]);
        child.cap = 13;
        assert_eq!(Scheduler::queue_gap(&root, &child), 5);
    }

    #[test]
    fn slice_models_restore_a_noncoordinate_basis_in_each_mode() {
        let b = Budget::new(3, Duration::from_secs(5));
        for axis in 0..3 {
            // Only the two-dimensional mode can fit a basis in three
            // masks. Its coordinate slices have total rank three.
            let mut dims = [4; 3];
            dims[axis] = 2;
            let mut t = TensorF2::zero(dims);
            let mut first = [1; 3];
            first[axis] = 3;
            t.add(first);
            t.add([2; 3]);
            let w = slice_model(&t, 2, &b).unwrap();
            assert_eq!(w.len(), 2);
            assert!(t.verified(&w));
            assert!(slice_model(&t, 1, &b).is_none());
        }
        let mut t = TensorF2::zero([32; 3]);
        t.add([1 << 31; 3]);
        let b = Budget::new(1024, Duration::from_secs(5));
        assert!(t.verified(&slice_model(&t, 1, &b).unwrap()));
    }

    #[test]
    fn saturated_sweep_is_finite_and_preserves_a_deferred_cursor() {
        let t = diagonal();
        let mut s = engine(&t, 3);
        assert!(s.pressure().is_none());
        let e = s.connect(0, 0, 1).unwrap();
        s.graph.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 15,
            next: 2,
        };
        s.graph.nodes[e.to].phase = Phase::Generate {
            axis: 0,
            h: 7,
            next: 1,
        };
        s.limit = s.graph.metrics.bytes as usize;
        assert!(s.connect(0, 0, 2).is_none());
        assert!(s.connect(e.to, 0, 1).is_none());
        let deferred = s.deferred.clone();
        for expected in [0, e.to] {
            assert!(!s.idle());
            let (id, work) = s.work(1, &Offline).unwrap().unwrap();
            assert_eq!(id, expected);
            assert!(matches!(work, Work::Pressure { .. }));
            let n = &s.graph.nodes[id];
            let done = work.perform(
                id,
                NodeState::new(n.tensor.clone(), n.cap),
                Budget::new(1024, Duration::from_secs(5)),
            );
            // The child has a flat proof but cannot store it at this cap.
            s.finish(done, &Offline, false).unwrap();
        }
        assert!(s.idle());
        assert!(s.work(1, &Offline).unwrap().is_none());
        assert_eq!(s.deferred, deferred);
        assert_eq!(s.graph.nodes[0].edges, [e]);
        assert!(matches!(
            s.graph.nodes[0].phase,
            Phase::Generate { next: 2, .. }
        ));
        assert!(matches!(
            s.graph.nodes[e.to].phase,
            Phase::Generate { next: 1, .. }
        ));
        s.graph.validate(&t, 3, s.limit).unwrap();
    }

    #[test]
    fn saturated_sweep_promotes_models_and_proofs_without_losing_parent_wakes() {
        let t = diagonal();
        for cap in [3, 4] {
            let mut s = engine(&t, cap);
            let e = s.connect(0, 0, 1).unwrap();
            s.graph.nodes[e.to].phase = Phase::Generate {
                axis: 0,
                h: 7,
                next: 1,
            };
            // Room for a local proof but not another edge.
            s.limit = s.graph.metrics.bytes as usize + if cap == 3 { 128 } else { 0 };
            assert!(s.connect(0, 0, 2).is_none());
            assert!(s.connect(e.to, 0, 1).is_none());
            assert!(matches!(
                s.work(1, &Offline).unwrap(),
                Some((0, Work::Pressure { .. }))
            ));
            let (id, work) = s.work(2, &Offline).unwrap().unwrap();
            assert_eq!(id, e.to);
            let n = &s.graph.nodes[id];
            let done = work.perform(
                id,
                NodeState::new(n.tensor.clone(), n.cap),
                Budget::new(1024, Duration::from_secs(5)),
            );
            s.finish(done, &Offline, false).unwrap();
            assert!(s.graph.nodes[id].closed());
            assert_eq!(s.graph.nodes[id].refuted(), cap == 3);
            assert_eq!(s.graph.lifts.len(), usize::from(cap == 4));
            s.finish(
                Completion {
                    id: 0,
                    update: Update::Pressure(RuleOutcome::Open),
                    stats: Arc::default(),
                },
                &Offline,
                false,
            )
            .unwrap();
            assert!(matches!(s.graph.nodes[0].phase, Phase::Revisit));
            assert!(s.links[0].queued().is_some());
            s.graph.validate(&t, cap, s.limit).unwrap();
        }
    }

    #[test]
    fn large_lift_queues_keep_both_sweeps_and_lifts_eligible() {
        for backlog in [1, 128, 256, 4096, 65536, usize::MAX] {
            let period = Scheduler::sweep_period(backlog);
            assert!((4..=256).contains(&period));
            assert_eq!(256 % period, 0);
        }
        assert!(Scheduler::sweep_period(4096) > Scheduler::sweep_period(128));
    }

    #[test]
    fn pressure_shares_with_lifts_and_skips_closed_nodes() {
        let t = diagonal();
        let mut s = engine(&t, 4);
        let e = s.connect(0, 0, 1).unwrap();
        let w = s.graph.nodes[e.to].tensor.terms();
        s.candidate(e.to, w, Origin::Device).unwrap();
        s.limit = s.graph.metrics.bytes as usize;
        assert!(s.connect(0, 0, 2).is_none());
        assert!(matches!(
            s.work(4, &Offline).unwrap(),
            Some((0, Work::Pressure { .. }))
        ));
        assert!(matches!(
            s.work(5, &Offline).unwrap(),
            Some((0, Work::Lift(_)))
        ));
        assert!(s.work(6, &Offline).unwrap().is_none());
        assert!(s.idle());
    }

    #[test]
    fn descendant_gate_backs_off_on_unproductive_streaks_and_resets_on_prune() {
        let mut gate = DescendantGate::default();
        let rq = RuleId::RestrictedRQ as usize;
        let wd = RuleId::WeightDistribution as usize;

        // Cheap misses (< 1ms avg or < 20ms total) never trigger backoff.
        let cheap = Counters::default();
        cheap.calls[rq].store(GATE_MISS_THRESHOLD, Relaxed);
        cheap.ns[rq].store(5_000_000, Relaxed);
        gate.record(1, &cheap);
        assert_eq!(gate.next_mask(1, false), 0);

        // Reset via a fresh gate and hit the expensive zero-prune threshold in bucket 1 (gap >= 5).
        let mut gate = DescendantGate::default();
        let miss = Counters::default();
        miss.calls[rq].store(1, Relaxed);
        miss.ns[rq].store(5_000_000, Relaxed);
        for _ in 0..GATE_MISS_THRESHOLD - 1 {
            gate.record(1, &miss);
            assert_eq!(gate.next_mask(1, false) & (1u64 << rq), 0);
        }
        gate.record(1, &miss);
        assert_eq!(gate.buckets[1][rq].backoff, 2);
        // Low-gap bucket (gap <= 4) remains completely unaffected.
        assert_eq!(gate.next_mask(0, false), 0);
        assert_eq!(gate.next_mask(0, true), 0);
        // High-gap bucket skips exactly 2 calls before issuing 1 probe call.
        assert_ne!(gate.next_mask(1, false) & (1u64 << rq), 0);
        assert_ne!(gate.next_mask(1, false) & (1u64 << rq), 0);
        assert_eq!(gate.next_mask(1, false) & (1u64 << rq), 0);
        assert_eq!(gate.buckets[1][rq].skipped, 2);
        // Unproductive probe doubles backoff (2 -> 4 -> ... -> GATE_MAX_BACKOFF).
        gate.record(1, &miss);
        assert_eq!(gate.buckets[1][rq].backoff, 4);
        for expected in [8, 16, 32, 64, 64] {
            gate.record(1, &miss);
            assert_eq!(gate.buckets[1][rq].backoff, expected);
        }
        // WeightDistribution only ticks on fresh==true calls, not revisit (fresh==false).
        let wd_miss = Counters::default();
        wd_miss.calls[wd].store(GATE_MISS_THRESHOLD, Relaxed);
        wd_miss.ns[wd].store(GATE_MIN_STREAK_NS, Relaxed);
        gate.record(1, &wd_miss);
        assert_eq!(gate.buckets[1][wd].backoff, 2);
        assert_eq!(gate.next_mask(1, false) & (1u64 << wd), 0);
        assert_eq!(gate.buckets[1][wd].skipped, 0);
        assert_ne!(gate.next_mask(1, true) & (1u64 << wd), 0);
        assert_eq!(gate.buckets[1][wd].skipped, 1);

        // A single prune resets backoff, cooldown, and miss streak immediately.
        let win = Counters::default();
        win.calls[rq].store(1, Relaxed);
        win.wins[rq].store(1, Relaxed);
        win.ns[rq].store(1_000_000, Relaxed);
        gate.record(1, &win);
        assert_eq!(gate.buckets[1][rq].backoff, 0);
        assert_eq!(gate.buckets[1][rq].cooldown, 0);
        assert_eq!(gate.buckets[1][rq].streak_misses, 0);
        assert_eq!(gate.next_mask(1, false) & (1u64 << rq), 0);
    }

    #[test]
    fn resumed_packing_refresh_checks_the_original_root_and_preserves_pending_lifts() {
        let mut t = TensorF2::zero([2, 4, 4]);
        t.bits = vec![1, 2, 4, 8, 2, 3, 8, 12];
        for cap in [5, 6] {
            let mut s = Scheduler::new(Snapshot::new(t.clone(), cap), 1 << 20, None);
            s.graph.nodes[0].phase = Phase::Revisit;
            let e = s.connect(0, 0, 1).unwrap();
            let witness = s.graph.nodes[e.to].tensor.terms();
            s.candidate(e.to, witness, Origin::Device).unwrap();
            s.graph.validate(&t, cap, s.limit).unwrap();
            let b = Budget::new(1_000, Duration::from_secs(5));
            let result = refresh_packing(&s.graph.nodes[0], &b);
            assert_eq!(b.stats.calls[RuleId::Packing as usize].load(Relaxed), 1);
            if cap == 5 {
                let (proof, _) = result.expect("checked root refutation");
                sudriter_cert::verify(&t, cap, &proof).unwrap();
            } else {
                assert!(result.is_none());
                assert_eq!(b.stats.root_lower.load(Relaxed), 6);
            }
            assert_eq!(s.graph.lifts.len(), 1);
            assert_eq!(s.graph.lifts[0].edge, e);
            assert!(s.graph.nodes[e.to].closed());
            s.graph.validate(&t, cap, s.limit).unwrap();
        }
    }

    #[test]
    fn sparse_exclusions_at_large_gap_skip_only_unusable_restriction_evidence() {
        let mut excluded = [vec![], vec![], (1..32).collect()];
        assert!(restriction_can_fit([7, 9, 6], 14, &excluded));
        assert!(!restriction_can_fit([7, 9, 6], 15, &excluded));
        excluded[2].push(32);
        assert!(restriction_can_fit([7, 9, 6], 15, &excluded));
    }

    #[test]
    fn ss_seed_marks_both_input_spans_and_counts_distinct_completed_fibers() {
        let t = generate::ss(4).unwrap();
        let seed: Vec<Term> =
            serde_json::from_str(include_str!("../../../../tests/ss4-model.json")).unwrap();
        let b = Budget::new(1 << 16, Duration::from_secs(10));
        let mut s = Scheduler::new(Snapshot::new(t.clone(), 31), 1 << 22, Some(&seed));
        s.graph.nodes[0].phase = Phase::Revisit;
        s.seed_orbit(&seed, &b, &Offline).unwrap();
        let (cuts, feasible) = s.graph.masks(0);
        assert!(cuts.iter().all(Vec::is_empty));
        assert!(feasible[0].contains(&108));
        assert_eq!(s.graph.metrics.root_settled, 210);
        assert_eq!(s.graph.metrics.root_feasible, [105, 105, 0]);
        assert_eq!(s.graph.metrics.feasible_rank, [10, 10, 0]);
        assert_eq!(s.graph.metrics.exclusions, 0);
        assert_eq!(s.graph.lifts.len(), 210);
        assert!(geometry::choose_cover(&t, 31, &cuts, &feasible).is_none_or(|(a, _)| a == 2));
        s.seed_orbit(&seed, &b, &Offline).unwrap();
        assert_eq!(s.graph.lifts.len(), 210);
        while let Some(job) = s.graph.lifts.pop_front() {
            let chunk = lift_chunk(&t, job.edge.axis, job.edge.x, &job.terms, 31, 0, &b);
            assert_eq!(chunk.one_slot, Some(FiberDecision::Minor));
            s.record_fiber(&job, &chunk);
            let result = Work::Lift(job).perform(0, NodeState::new(t.clone(), 31), b.clone());
            s.finish(result, &Offline, false).unwrap();
        }
        assert_eq!(s.graph.metrics.root_fibers, 210);
        assert_eq!(s.graph.metrics.lifted, 210);
        assert_eq!(s.graph.metrics.exclusions, 0);
        let state = FrontierState::default();
        state.restore(s.into_checkpoint(), &t, 31).unwrap();
        assert_eq!(state.metrics().root_settled, 210);
        assert_eq!(state.metrics().root_fibers, 210);
        assert_eq!(state.metrics().feasible_rank, [10, 10, 0]);
    }

    #[test]
    fn quotient_only_arrival_blocks_both_input_axes_without_a_parent_seed() {
        let t = generate::ss(4).unwrap();
        let seed: Vec<Term> =
            serde_json::from_str(include_str!("../../../../tests/ss4-model.json")).unwrap();
        let mut s = Scheduler::new(Snapshot::new(t.clone(), 31), 1 << 20, None);
        s.graph.nodes[0].phase = Phase::Revisit;
        let edge = s.connect(0, 0, 108).unwrap();
        let rows = sudriter_cert::quotient_map(10, 108);
        let q = seed
            .into_iter()
            .filter_map(|mut v| {
                v[0] = sudriter_cert::image(&rows, v[0]);
                (v[0] != 0).then_some(v)
            })
            .collect();
        let w = geometry::child(&t, 0, 108).1.project(q);
        s.candidate(edge.to, w, Origin::Device).unwrap();
        assert_eq!(s.graph.metrics.root_settled, 1);
        s.extend_inputs(&Budget::new(1 << 15, Duration::from_secs(10)), &Offline)
            .unwrap();
        assert_eq!(s.graph.metrics.root_feasible, [105, 105, 0]);
        assert_eq!(s.graph.metrics.feasible_rank, [10, 10, 0]);
        assert_eq!(s.graph.metrics.exclusions, 0);
        assert!(s.graph.masks(0).1[0].contains(&8));
        assert_eq!(s.graph.metrics.expanded, 0);
        s.graph.validate(&t, 31, s.limit).unwrap();
    }

    #[test]
    fn feasible_child_cancels_only_open_siblings_in_its_cover() {
        let t = diagonal();
        let mut s = engine(&t, 4);
        s.graph.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 3,
            next: 1,
        };
        let sibling = s.connect(0, 0, 5).unwrap();
        let other = s.connect(0, 0, 3).unwrap();
        let model = s.connect(0, 0, 1).unwrap();
        let w = s.graph.nodes[model.to].tensor.terms();
        s.candidate(model.to, w, Origin::Local).unwrap();
        assert!(matches!(s.graph.nodes[0].phase, Phase::Revisit));
        assert!(s.graph.nodes[0].edge(0, 5).is_none());
        assert_eq!(s.links[sibling.to].live, 0);
        assert_eq!(s.links[other.to].live, 1);
        assert_eq!(s.graph.masks(0).1[0], [1]);
        assert_eq!(s.graph.metrics.exclusions, 0);
        let saved = s.into_checkpoint();
        saved.validate(&t, 4, 1 << 20).unwrap();
        assert_eq!(saved.metrics.root_settled, 1);
        assert_eq!(saved.nodes.len(), 3);
    }

    #[test]
    fn saturated_hint_prevents_readmission_without_a_new_edge() {
        let t = diagonal();
        let cap = t.dims[0];
        let mut s = engine(&t, cap);
        s.connect(0, 0, 3).unwrap();
        s.graph.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 1,
        };
        s.limit = s.graph.metrics.bytes as usize;
        s.seed_orbit(
            &t.terms(),
            &Budget::new(1024, Duration::from_secs(5)),
            &Offline,
        )
        .unwrap();
        let (cuts, feasible) = s.graph.masks(0);
        assert!(cuts.iter().all(Vec::is_empty));
        assert_eq!(s.graph.metrics.blocked_axes, [true; 3]);
        assert!(s.graph.nodes[0].edge(0, 3).is_none());
        assert!(geometry::choose_cover(&t, cap, &cuts, &feasible).is_none());
        assert_eq!(s.graph.metrics.invalidated_covers, 1);
    }

    #[test]
    fn resume_rechecks_each_cover_before_first_admission() {
        for axis in 0..3 {
            let t = diagonal();
            let cap = t.dims[axis];
            let mut s = engine(&t, cap);
            // The old graph knows one unit direction but its cover does
            // not contain that unit. An equivalent unit will block it.
            s.graph.nodes[0].phase = Phase::Revisit;
            let unit = s.connect(0, axis, 1).unwrap();
            let w = s.graph.nodes[unit.to].tensor.terms();
            s.candidate(unit.to, w, Origin::Local).unwrap();
            let cut = s.connect(0, axis, 7).unwrap();
            let n = &s.graph.nodes[cut.to];
            let step = Step::Flat(1);
            sudriter_cert::verify(&n.tensor, n.cap, &step).unwrap();
            let recipe = Recipe::local(&n.tensor, n.cap, &step).unwrap();
            s.settle(cut.to, Phase::Refuted(recipe));
            let stale = s.connect(0, axis, 3).unwrap();
            s.graph.nodes[stale.to].phase = Phase::Revisit;
            s.connect(stale.to, 0, 1).unwrap();
            s.graph.nodes[0].phase = Phase::Generate {
                axis,
                h: 2,
                next: 1,
            };
            let mut bytes = Vec::new();
            let mut saved = s
                .into_checkpoint()
                .pack("abababababababababababababababab", |chunk| {
                    bytes.extend_from_slice(chunk);
                    Ok(())
                })
                .unwrap();
            saved
                .unpack(1 << 20, |_, start, n| {
                    Ok(bytes[start as usize..][..n].to_vec())
                })
                .unwrap();
            let state = FrontierState::default();
            state.restore(saved, &t, cap).unwrap();
            let g = state.take_snapshot().unwrap();
            g.validate(&t, cap, 1 << 20).unwrap();
            assert_eq!(g.metrics.expanded, 0);
            assert_eq!(g.metrics.open, 1);
            assert_eq!(g.metrics.refuted, 1);
            assert_eq!(g.metrics.invalidated_covers, 1);
            assert!(g.metrics.collected_nodes >= 2);
            let (cuts, feasible) = g.masks(0);
            assert_eq!(cuts[axis], [7]);
            assert!(feasible[axis].contains(&1) && feasible[axis].contains(&2));
            assert!(g.nodes[0].edge(axis, 3).is_none());
            assert!(g.metrics.blocked_axes[axis]);
            assert!(geometry::choose_cover(&t, cap, &cuts, &feasible).is_none());
        }
    }

    #[test]
    fn resume_checks_an_active_descendant_even_when_the_root_has_no_seed() {
        let t = diagonal();
        let mut s = engine(&t, 4);
        let id = s.connect(0, 0, 1).unwrap().to;
        s.graph.nodes[id].phase = Phase::Revisit;
        let known = s.connect(id, 1, 1).unwrap();
        let w = s.graph.nodes[known.to].tensor.terms();
        s.candidate(known.to, w, Origin::Local).unwrap();
        s.connect(id, 1, 3).unwrap();
        s.graph.nodes[id].phase = Phase::Generate {
            axis: 1,
            h: 2,
            next: 1,
        };
        let state = FrontierState::default();
        state.restore(s.into_checkpoint(), &t, 4).unwrap();
        let g = state.take_snapshot().unwrap();
        g.validate(&t, 4, 1 << 20).unwrap();
        let parent = g.nodes[0].edge(0, 1).unwrap().to;
        assert!(g.nodes[parent].edge(1, 3).is_none());
        assert!(g.masks(parent).1[1].contains(&2));
        assert_eq!(g.metrics.expanded, 0);
        assert_eq!(g.metrics.open, 2);
    }

    #[test]
    fn periodic_revalidation_respects_cancellation_and_checks_projected_models() {
        let mut t = TensorF2::zero([4, 5, 5]);
        for i in 0usize..5 {
            t.add([1 << i.saturating_sub(1), 1 << i, 1 << i]);
        }
        let seed = t.terms();
        let mut s = Scheduler::new(Snapshot::new(t.clone(), 4), 1 << 20, Some(&seed));
        s.graph.nodes[0].phase = Phase::Generate { axis: 0, h: 1, next: 1 };
        s.connect(0, 0, 3).unwrap();
        let b = Budget::new(1024, Duration::from_secs(10));
        b.interrupted.store(true, Relaxed);
        assert!(!s.revalidate_with_budget(&b).unwrap());
        assert!(!s.revalidate_with_budget(&Budget::new(1, Duration::ZERO)).unwrap());
        assert_eq!(s.graph.metrics.root_settled, 0);
        assert_eq!(s.graph.metrics.invalidated_covers, 0);

        b.interrupted.store(false, Relaxed);
        assert!(s.revalidate_with_budget(&b).unwrap());
        assert!(s.graph.masks(0).1[0].contains(&1));
        assert!(s.graph.metrics.invalidated_covers > 0);
        assert_eq!(s.graph.metrics.expanded, 0);
        assert_eq!(s.graph.metrics.cumulative_refuted, 0);
        assert_eq!(s.graph.metrics.cumulative_exclusions, 0);
        let state = FrontierState::default();
        state.restore_with_seed(s.into_checkpoint(), &t, 4, Some(&seed)).unwrap();
        state.take_snapshot().unwrap().validate(&t, 4, 1 << 20).unwrap();
    }

    #[test]
    fn legacy_waiting_prefix_uses_verified_incumbent_on_restore() {
        let mut t = TensorF2::zero([4, 5, 5]);
        for i in 0usize..5 {
            t.add([1 << i.saturating_sub(1), 1 << i, 1 << i]);
        }
        let mut s = engine(&t, 4);
        s.connect(0, 0, 3).unwrap();
        s.graph.nodes[0].phase = Phase::Waiting;
        let state = FrontierState::default();
        state
            .restore_with_seed(s.into_checkpoint(), &t, 4, Some(&t.terms()))
            .unwrap();
        let g = state.take_snapshot().unwrap();
        g.validate(&t, 4, 1 << 20).unwrap();
        assert!(g.masks(0).1[0].contains(&1));
        assert_eq!(g.metrics.expanded, 0);
        let (cuts, feasible) = g.masks(0);
        let (a, h) = geometry::choose_cover(&t, 4, &cuts, &feasible).unwrap();
        assert!(feasible[a].iter().all(|&x| parity(h, x) == 0));
        if a != 0 || parity(h, 3) == 0 {
            assert!(g.nodes[0].edge(0, 3).is_none());
        }
    }

    #[test]
    fn full_graph_without_dead_edges_parks_after_finite_offline_sweeps() {
        let t = crate::generate::ss(4).unwrap();
        let mut g = Snapshot::new(t.clone(), 27);
        g.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 1,
        };
        let limit = g.metrics.bytes as usize;
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .unwrap();
        let state = FrontierState::default();
        for sweep in 0..=3 {
            let mut s = Scheduler::new(g, limit, None);
            let budget = Budget::new(2048, Duration::from_secs(5));
            s.run(&state, &budget, &pool, &Offline).unwrap();
            g = s.into_checkpoint();
            assert_eq!(g.metrics.collections, 0);
            assert_eq!(g.metrics.memory_pending, 1);
            assert_eq!(g.metrics.reclaim_streak, sweep);
            assert_eq!(g.metrics.reclaim_stalled, sweep == 3);
            g.validate(&t, 27, limit).unwrap();
        }
    }

    #[test]
    fn memory_wait_counts_live_nodes_instead_of_retry_records() {
        let t = diagonal();
        let mut s = engine(&t, 3);
        let child = s.connect(0, 0, 1).unwrap().to;
        s.postpone(child, 100);
        s.postpone(child, 200);
        assert_eq!(s.graph.metrics.memory_pending, 1);
        s.schedule(child);
        assert_eq!(s.graph.metrics.memory_pending, 0);
        s.postpone(child, 200);
        s.cancel(child);
        assert_eq!(s.graph.metrics.memory_pending, 0);
    }

    #[test]
    fn coordinate_child_wakes_parent_and_keeps_its_lift() {
        let t = diagonal();
        let mut s = engine(&t, 10);
        s.generate(0, 0, 15, 1, &Offline);
        assert!(matches!(s.graph.nodes[0].phase, Phase::Revisit));
        assert_eq!(s.graph.nodes[0].edges.len(), 1);
        assert_eq!(s.graph.metrics.exclusions, 0);
        assert_eq!(s.graph.metrics.witnesses, 1);
        assert_eq!(s.graph.metrics.refuted, 0);
        assert_eq!(s.graph.masks(0).1[0], [1]);
        s.graph.validate(&t, 10, s.limit).unwrap();
        assert!(matches!(
            s.work(4, &Offline).unwrap(),
            Some((0, Work::Explore { .. }))
        ));
        assert!(matches!(
            s.work(8, &Offline).unwrap(),
            Some((0, Work::Lift(_)))
        ));
    }

    #[test]
    fn equal_gap_does_not_let_a_generator_flood_the_queue() {
        let t = diagonal();
        let mut s = engine(&t, 10);
        let id = s.connect(0, 0, 1).unwrap().to;
        s.graph.nodes[0].phase = Phase::Generate {
            axis: 0,
            h: 1,
            next: 2,
        };
        s.schedule(0);
        let parent = &s.graph.nodes[0];
        let child = &s.graph.nodes[id];
        assert_eq!(
            parent.cap - parent.tensor.dims[2],
            child.cap - child.tensor.dims[2]
        );
        assert_eq!(s.ready.first().unwrap().id, id);
    }

    #[test]
    fn retained_layout_fits_frontier_charges() {
        let base = size_of::<Node>() + size_of::<Links>() + 2 * size_of::<(u64, Bucket)>();
        let active =
            base + size_of::<Scheduling>() + 2 * (size_of::<Priority>() + size_of::<(u64, Id)>());
        let edge = 2 * (size_of::<Edge>() + size_of::<(Id, Edge)>());
        println!(
            "Node {} Links {} index {} Scheduling {} Priority {} Edge {} closed {base} active {active} edge {edge}",
            size_of::<Node>(),
            size_of::<Links>(),
            size_of::<(u64, Bucket)>(),
            size_of::<Scheduling>(),
            size_of::<Priority>(),
            size_of::<Edge>()
        );
        assert!(
            base * 6 <= CLOSED_BYTES * 5
                && active * 6 <= OPEN_BYTES * 5
                && edge * 6 <= EDGE_BYTES * 5
        );
    }
    #[test]
    fn root_scan_accounts_for_coding_once_before_descent() {
        let mut t = TensorF2::zero([5; 3]);
        for i in 0..5 {
            t.add([1 << i; 3]);
        }
        let mut s = engine(&t, 7);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
        let b = Budget::new(8192, Duration::from_secs(5));
        s.scan_root(&b, &pool, &Offline).unwrap();
        let ids = [RuleId::PuncturedCode, RuleId::MixedDistancePacking];
        let counts = ids.map(|id| s.graph.totals.calls[id as usize]);
        assert!(counts.iter().all(|&n| n > 0));
        s.scan_root(&b, &pool, &Offline).unwrap();
        assert_eq!(ids.map(|id| s.graph.totals.calls[id as usize]), counts);
        let id = s.graph.nodes[0].edges[0].to;
        let child = &s.graph.nodes[id];
        assert!(child.edges.is_empty() && s.links[id].packing_done);
        let mut state = NodeState::new(child.tensor.clone(), child.cap);
        rules::solve_after_scan(&mut state, &b, s.links[id].packing_done);
        for rule in ids {
            assert_eq!(b.stats.calls[rule as usize].load(Relaxed), 0);
        }
    }

    #[test]
    fn scan_covers_more_than_128_directions_before_descent() {
        let mut t = TensorF2::zero([9, 9, 9]);
        for i in 0..9 {
            t.add([1 << i; 3]);
        }
        let mut s = engine(&t, 16);
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .unwrap();
        s.scan_root(&Budget::new(8192, Duration::from_secs(5)), &pool, &Offline)
            .unwrap();
        assert_eq!(s.graph.nodes[0].edges.len(), 256);
        for e in &s.graph.nodes[0].edges {
            let node = &s.graph.nodes[e.to];
            assert!(node.closed() || s.links[e.to].packing_done);
            assert!(node.edges.is_empty());
        }
        s.graph.validate(&t, 16, s.limit).unwrap();
    }
    #[test]
    fn root_sampling_does_not_starve_older_jobs() {
        let t = diagonal();
        let mut s = engine(&t, 10);
        let id = s.connect(0, 0, 1).unwrap().to;
        s.graph.nodes[id].phase = Phase::Generate {
            axis: 0,
            h: 7,
            next: 1,
        };
        s.schedule(id);
        s.schedule(0);
        assert_eq!(s.ready.first().unwrap().id, 0);
        assert_eq!(s.fifo.first().unwrap().1, id);
        assert!(s.work(15, &Offline).unwrap().is_none());
        assert_eq!(s.graph.nodes[id].edges.len(), 1);
        assert_eq!(s.graph.nodes[0].edges.len(), 1);
    }

    #[test]
    fn third_axis_premise_reaches_revisit_in_original_coordinates() {
        let t = diagonal();
        let mut s = engine(&t, 3);
        let e = s.connect(0, 2, 1).unwrap();
        let q = &s.graph.nodes[e.to];
        let proof = Recipe::local(&q.tensor, q.cap, &Step::Flat(0)).unwrap();
        s.settle(e.to, Phase::Refuted(proof));
        assert_eq!(s.links[0].cuts, 1);
        assert_eq!(s.graph.metrics.witnesses, 0);
        assert_eq!(s.graph.metrics.refuted, 1);
        let Some((
            0,
            Work::Explore {
                fresh: false,
                excluded,
                bans,
                ..
            },
        )) = s.work(1, &Offline).unwrap()
        else {
            panic!("missing parent revisit")
        };
        assert_eq!(excluded[2], [1]);
        assert_eq!(bans.len(), 1);
        assert_eq!(bans[0].0, e);
        let bans = ProofBudget::bans(&t, bans);
        let proof = s
            .graph
            .premise(0, e, 2, &mut ProofBudget::default())
            .unwrap();
        sudriter_cert::verify(&t.quotient(2, 1), 2, &proof).unwrap();
        assert_eq!(
            bans[0].2,
            match proof {
                Step::Project(j, map, _) => Some((j, map)),
                _ => None,
            }
        );
    }

    #[test]
    fn restriction_replays_only_the_dispatched_directions_after_a_parent_wake() {
        let mut t = TensorF2::zero([2; 3]);
        for term in [[1, 1, 2], [1, 2, 1], [2, 1, 1]] {
            t.add(term);
        }
        for axis in 0..3 {
            let mut s = Scheduler::new(Snapshot::new(t.clone(), 2), 1 << 20, None);
            let exclude = |s: &mut Scheduler<'_>, a, x| {
                let id = s.connect(0, a, x).unwrap().to;
                let child = &s.graph.nodes[id];
                if !child.refuted() {
                    let p = Step::Flat(1);
                    sudriter_cert::verify(&child.tensor, 1, &p).unwrap();
                    let prepared = Recipe::prepare(&child.tensor, 1, &p).unwrap();
                    s.refute(id, Refutation::Local(Some(prepared)), false)
                        .unwrap();
                }
                assert!(s.graph.nodes[id].summary.get().is_some());
            };
            exclude(&mut s, axis, 2);
            exclude(&mut s, axis, 3);
            let (id, work) = s.work(1, &Offline).unwrap().unwrap();
            assert_eq!(id, 0);
            let done = work.perform(
                id,
                NodeState::new(t.clone(), 2),
                Budget::new(100_000, Duration::from_secs(5)),
            );
            // A sibling finishes before the coordinator consumes the result.
            exclude(&mut s, (axis + 1) % 3, 2);
            s.finish(done, &Offline, false).unwrap();
            let p = s.graph.evidence(0).unwrap();
            sudriter_cert::verify(&t, 2, &p).unwrap();
            let inner = match &p {
                Step::Swap(_, inner) => inner.as_ref(),
                other => other,
            };
            let Step::Restricted(xs, _) = inner else {
                panic!("expected restriction")
            };
            assert_eq!(xs.iter().map(|x| x.1).collect::<Vec<_>>(), [2, 3]);
        }
    }

    #[test]
    fn wide_generation_continues_after_checkpoint() {
        for n in [12, 16, 32] {
            let mut t = TensorF2::zero([n; 3]);
            for i in 0..n {
                t.add([1 << i; 3]);
            }
            let mut s = engine(&t, n);
            let h = 1u32 << (n - 1);
            s.graph.nodes[0].phase = Phase::Generate {
                axis: 2,
                h,
                next: 1,
            };
            s.generate(0, 2, h, 1, &Offline);
            assert_eq!(s.graph.nodes[0].edges.len(), 1);
            assert_eq!(s.graph.nodes[0].edges[0].x, h);
            let state = FrontierState::default();
            state.restore(s.graph, &t, n).unwrap();
            let mut s = Scheduler::new(state.take_snapshot().unwrap(), 1 << 20, None);
            let Phase::Generate { axis, h, next } = s.graph.nodes[0].phase else {
                panic!("missing saved generator")
            };
            assert_eq!(next, u64::from(h) + 1);
            s.generate(0, axis, h, next, &Offline);
            assert_eq!(s.graph.nodes[0].edges.len(), 2);
            assert_eq!(s.graph.nodes[0].edges[1].x, h + 1);
            s.graph.validate(&t, n, 1 << 20).unwrap();
        }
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
            let done = work.perform(id, local, Budget::new(64, Duration::from_secs(30)));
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
        let proof = Recipe::Local(vec![0; OPEN_BYTES - CLOSED_BYTES + n.witness_reserve() + 1]);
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
        assert!(s.links[parent].queued().is_some());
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
        s.limit = s.graph.metrics.bytes as usize;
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
            );
            s.finish(done, &Offline, false).unwrap();
            assert_eq!(s.graph.nodes[0].closed(), expected);
        }
        assert_eq!(s.overflow, 0);
        assert_eq!(s.graph.metrics.root_fibers, 2);
        assert_eq!(s.graph.retired_slots.len(), 2);
        assert!(s.graph.metrics.bytes <= s.limit as u64);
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
                    update: Update::Local(0, RuleOutcome::Open, None, None, true, vec![]),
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
        assert!(s.links[id].queued().is_some());
        assert!(s.links[0].queued().is_some());
    }

    #[test]
    fn incremental_orbit_propagation_blocks_covers_without_requeue_loop() {
        let root_t = generate::mm(2, 2, 2).unwrap();
        let mut s = engine(&root_t, 7);
        s.configure_orbit_propagate(Some(OrbitPropagateConfig { max_depth: Some(4) }));
        // Create a depth-1 node (cap = 6) with an active cover on axis 1, h = 1.
        let p = s.connect(0, 0, 1).unwrap().to;
        s.graph.nodes[p].phase = Phase::Generate {
            axis: 1,
            h: 1,
            next: 1,
        };
        s.links[p].task_mut().cursor = Some((1, 1, 1));
        let sibling = s.connect(p, 1, 1).unwrap().to;
        assert!(!s.graph.nodes[sibling].closed());
        // Add a witness on axis 0 of p so its orbit can block/close other directions.
        let w_edge = s.connect(p, 0, 1).unwrap();
        let child_t = s.graph.nodes[w_edge.to].tensor.clone();
        let model = child_t.terms();
        assert!(model.len() <= s.graph.nodes[w_edge.to].cap);
        s.candidate(w_edge.to, model, Origin::Local).unwrap();
        assert_eq!(s.orbit_stats.queued, 1);
        assert_eq!(s.orbit_jobs.len(), 1);
        // Dispatch and run the worker orbit job.
        let mut ran = false;
        for turn in 0..8 {
            if let Some((id, work @ Work::Orbit { .. })) = s.work(turn, &Offline).unwrap() {
                assert_eq!(id, p);
                let node = &s.graph.nodes[id];
                let done = work.perform(
                    id,
                    NodeState::new(node.tensor.clone(), node.cap),
                    Budget::new(4096, Duration::from_secs(5)),
                );
                let nodes_before = s.graph.nodes.len();
                s.finish(done, &Offline, false).unwrap();
                // Orbit propagation must not allocate brand-new nodes for unseen directions.
                assert_eq!(s.graph.nodes.len(), nodes_before);
                ran = true;
                break;
            }
        }
        assert!(ran);
        assert_eq!(s.orbit_stats.completed, 1);
        // Must not re-queue p for directions discovered by its own orbit pass.
        assert!(s.orbit_jobs.is_empty());
        assert!(
            s.orbit_stats.blockers > 0
                || s.orbit_stats.closed_open > 0
                || s.orbit_stats.parent_models > 0
        );
    }
}
