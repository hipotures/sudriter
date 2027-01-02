//! Persistent quotient DAG. Only the coordinator writes nodes. Rayon workers
//! own local rule state and return immutable answers tagged with a revision.
mod blocks;
mod compact;
mod fibers;
mod geometry;
mod graph;
pub(crate) mod orbit;
pub use fibers::fiber_id;
pub use orbit::feasible_orbit;
mod lifting;
mod scheduler;
mod propagation;
pub use propagation::{
    DEFAULT_ORBIT_PROPAGATE_DEPTH, OrbitPropagateConfig, OrbitPropagateStats,
};
mod revalidation;
pub use revalidation::RevalidationStats;
mod rule_slots;
#[cfg(feature = "replay-fixtures")]
pub mod testing;
use crate::*;
use anyhow::{Result, ensure};
pub use graph::Snapshot;
pub use lifting::{Chunk, FiberDecision, OneSlot, lift_chunk, one_slot};
use serde::{Deserialize, Serialize};
use std::sync::{
    Mutex,
    atomic::{AtomicUsize, Ordering::Relaxed},
};
use std::time::Instant;

#[derive(Default, Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Metrics {
    pub idle: bool,
    #[serde(default)]
    pub reclaim_progress: [u64; 4],
    #[serde(default)]
    pub reclaim_streak: u64,
    #[serde(default)]
    pub reclaim_limit: u64,
    #[serde(default)]
    pub reclaim_stalled: bool,
    #[serde(default)]
    pub invalidated_covers: u64,
    #[serde(default)]
    pub blocked_axes: [bool; 3],
    /// Edges with verified models or refutations, including shared children.
    #[serde(default)]
    pub root_settled: u64,
    #[serde(default)]
    pub root_feasible: [u64; 3],
    #[serde(default)]
    pub feasible_rank: [u64; 3],
    #[serde(default)]
    pub root_fibers: u64,
    #[serde(default)]
    pub cumulative_refuted: u64,
    #[serde(default)]
    pub cumulative_exclusions: u64,
    pub expanded: u64,
    pub open: u64,
    /// Open nodes currently reachable from the root (excluding uncollected dead subtrees).
    /// Recomputed on scheduler startup and maintained incrementally in O(1).
    #[serde(default)]
    pub live_open: u64,
    pub closed: u64,
    /// Counts distinct nodes, including closed nodes reused on several edges.
    /// Recomputed from saved phases for every checkpoint version.
    #[serde(default)]
    pub witnesses: u64,
    #[serde(default)]
    pub refuted: u64,
    /// Open nodes currently postponed for lack of space. The wait queue is
    /// rebuilt for each invocation, independently of cumulative `limited`.
    #[serde(default)]
    pub memory_pending: u64,
    pub max_depth: u64,
    pub cache_hits: u64,
    pub exclusions: u64,
    pub dispatched: u64,
    pub candidates: u64,
    pub lifted: u64,
    pub gpu_lifts: u64,
    pub lift_hits: u64,
    pub proof_limits: u64,
    #[serde(default)]
    pub proof_pages: u64,
    #[serde(default)]
    pub proof_page_bytes: u64,
    #[serde(default)]
    pub proof_resident_bytes: u64,
    #[serde(default)]
    pub proof_page_reads: u64,
    #[serde(default)]
    pub proof_read_bytes: u64,
    #[serde(default)]
    pub proof_cache_hits: u64,
    #[serde(default)]
    pub evicted_closed: u64,
    pub restored: u64,
    pub restored_closed: u64,
    pub restored_exclusions: u64,
    pub reopened: u64,
    pub bytes: u64,
    pub limited: u64,
    /// Cumulative budget credits, including reservations for impossible lifts.
    #[serde(default)]
    pub reclaimed_bytes: u64,
    #[serde(default)]
    pub collected_nodes: u64,
    #[serde(default)]
    pub collected_exclusions: u64,
    #[serde(default)]
    pub collections: u64,
}
impl Metrics {
    fn close(&mut self, refuted: bool) {
        self.open -= 1;
        self.closed += 1;
        if refuted {
            self.refuted += 1;
            self.cumulative_refuted += 1;
        } else {
            self.witnesses += 1;
        }
    }
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
struct Totals {
    #[serde(serialize_with = "rule_slots::save_counts", deserialize_with = "rule_slots::counts")]
    calls: [u64; N],
    #[serde(serialize_with = "rule_slots::save_counts", deserialize_with = "rule_slots::counts")]
    cuts: [u64; N],
    #[serde(serialize_with = "rule_slots::save_counts", deserialize_with = "rule_slots::counts")]
    ns: [u64; N],
}
impl Default for Totals {
    fn default() -> Self {
        Self { calls: [0; N], cuts: [0; N], ns: [0; N] }
    }
}
impl Totals {
    fn include(&mut self, c: &Counters) {
        for i in 0..N {
            self.calls[i] = self.calls[i].saturating_add(c.calls[i].load(Relaxed));
            self.cuts[i] = self.cuts[i].saturating_add(c.wins[i].load(Relaxed));
            self.ns[i] = self.ns[i].saturating_add(c.ns[i].load(Relaxed));
        }
    }
}
#[derive(Serialize)]
pub struct RuleRow {
    pub rule: &'static str,
    pub ran_count: u64,
    pub prunes: u64,
    pub time_ms: f64,
}

/// A candidate plus the number of new hints the CPU sent back during analysis.
pub struct Incoming {
    pub id: usize,
    pub terms: Vec<Term>,
    pub posted: u64,
}

/// All calls are scoped to one target, including the node numbers. Only a
/// checked model may enter the DAG. Task hints cannot exclude any factor.
pub trait Exchange: Sync {
    /// Validate and publish a terminal answer before joining cancelled tasks.
    fn decide(&self, answer: RuleOutcome) -> Result<()>;
    fn enabled(&self) -> bool;
    /// Return a new verified root incumbent only when its length improves.
    fn improved_seed(&self, _shorter_than: usize) -> Option<Vec<Term>> {
        None
    }
    fn observe(&self, start: Instant, end: Instant, nodes: u64, rules: u64);
    fn send(&self, id: usize, t: &TensorF2, cap: usize, seed: Vec<Term>) -> bool;
    fn receive(&self) -> Option<Incoming>;
    fn exclude(&self, masks: [Vec<u32>; 3]);
    fn lift(&self, residual: usize);
}
pub struct FrontierState {
    limit: AtomicUsize,
    saved: Mutex<Option<Snapshot>>,
    progress: Mutex<(Metrics, Totals)>,
    revalidation: Option<Mutex<RevalidationStats>>,
    orbit_propagate: Option<(OrbitPropagateConfig, Mutex<OrbitPropagateStats>)>,
}
impl Default for FrontierState {
    fn default() -> Self {
        Self {
            limit: AtomicUsize::new(1 << 30),
            saved: Mutex::default(),
            progress: Mutex::default(),
            revalidation: None,
            orbit_propagate: None,
        }
    }
}
impl FrontierState {
    pub fn configure(&self, mib: usize) {
        self.limit
            .store(mib.max(1).saturating_mul(1 << 20), Relaxed);
    }
    pub fn metrics(&self) -> Metrics {
        self.progress.lock().unwrap().0
    }
    pub fn rule_totals(&self) -> Vec<RuleRow> {
        let totals = self.progress.lock().unwrap().1;
        (0..N)
            .map(|i| RuleRow {
                rule: NAMES[i],
                ran_count: totals.calls[i],
                prunes: totals.cuts[i],
                time_ms: totals.ns[i] as f64 / 1e6,
            })
            .collect()
    }
    pub fn snapshot(&self) -> Option<Snapshot> {
        self.saved.lock().unwrap().clone()
    }
    pub fn take_snapshot(&self) -> Option<Snapshot> {
        self.saved.lock().unwrap().take()
    }
    pub fn reset(&self) {
        *self.saved.lock().unwrap() = None;
        *self.progress.lock().unwrap() = Default::default();
    }
    pub fn restore(&self, saved: Snapshot, t: &TensorF2, cap: usize) -> Result<()> {
        self.restore_with_seed(saved, t, cap, None)
    }

    pub fn restore_with_seed(
        &self,
        mut saved: Snapshot,
        t: &TensorF2,
        cap: usize,
        seed: Option<&[Term]>,
    ) -> Result<()> {
        ensure!(seed.is_none_or(|w| t.verified(w)), "invalid frontier seed");
        let limit = self.limit.load(Relaxed);
        let refuted = saved.validate(t, cap, limit)?;
        saved.upgrade(limit)?;
        saved.rebuild_root_progress();
        let m = &mut saved.metrics;
        m.cumulative_refuted = m.cumulative_refuted.max(refuted);
        m.cumulative_exclusions = m
            .cumulative_exclusions
            .max(m.exclusions.saturating_add(m.collected_exclusions));
        m.refuted = refuted;
        m.witnesses = m.closed - refuted;
        m.memory_pending = 0;
        m.restored = m.open + m.closed;
        m.restored_closed = m.closed;
        m.restored_exclusions = m.exclusions;
        scheduler::Scheduler::trim_restored(&mut saved, limit);
        let mut engine = scheduler::Scheduler::new(saved, limit, seed);
        engine.revalidate()?;
        let mut saved = engine.into_checkpoint();
        saved.page_inline_decisions()?;
        self.publish(&saved);
        *self.saved.lock().unwrap() = Some(saved);
        Ok(())
    }
    fn publish(&self, s: &Snapshot) {
        let mut m = s.metrics;
        s.pages.metrics(&mut m);
        *self.progress.lock().unwrap() = (m, s.totals);
    }
    pub fn run(
        &self,
        t: &TensorF2,
        cap: usize,
        b: &Budget,
        pool: &rayon::ThreadPool,
        exchange: &dyn Exchange,
        seed: Option<&[Term]>,
    ) -> Result<()> {
        let snapshot = self
            .take_snapshot()
            .unwrap_or_else(|| Snapshot::new(t.clone(), cap));
        ensure!(snapshot.matches(t, cap), "frontier target mismatch");
        let mut engine = scheduler::Scheduler::new(snapshot, self.limit.load(Relaxed), seed);
        engine.run(self, b, pool, exchange)?;
        if engine.graph.nodes[0].closed() {
            // Root closure cancels the entire graph without walking it.
            engine.graph.metrics.memory_pending = 0;
            engine.graph.metrics.live_open = 0;
        }
        if !engine.graph.nodes[0].closed() && engine.graph.metrics.open > 0 {
            let mut saved = engine.into_checkpoint();
            saved.pages.metrics(&mut saved.metrics);
            self.publish(&saved);
            *self.saved.lock().unwrap() = Some(saved);
        } else {
            self.publish(&engine.graph);
        }
        Ok(())
    }
}
