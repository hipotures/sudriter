//! Bounded, proof-producing binary tensor reduction.
pub use sudriter_cert::wide;
pub use sudriter_cert::{Grid, Step, TensorF2, Term, directions, ones, parity, rank, valid};
#[path = "bitops/mod.rs"]
pub mod bitops;
#[path = "coding.rs"]
mod coding;
#[path = "debug_samples.rs"]
pub mod debug_samples;
#[path = "generate.rs"]
pub mod generate;
#[path = "rules.rs"]
pub mod rules;
#[path = "timeline.rs"]
mod timeline;
use std::{
    cell::OnceCell,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicU64, Ordering::Relaxed},
    },
    time::{Duration, Instant},
};
pub use timeline::RuleTimeline;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(usize)]
pub enum RuleId {
    Concision,
    Contraction,
    Capacity,
    SpanCut,
    Weights1C,
    Labels2A,
    Q4,
    RestrictedRQ,
    Quotient,
    MixedGrid,
    Cross,
    Tight,
    Profile,
    Lift,
    Flag,
    Multiplicity,
    TightCover,
    Packing,
    PuncturedCode,
    MixedDistancePacking,
    BasisPricing,
    SubcodeSpectrum,
    HigherRankPricing,
    TriplePacking,
    MultiPuncture,
    SplitCompatibility,
    InverseTriple,
    FactorRankCoverage,
    KoszulPacking,
    DisjointSupport,
    WeightDistribution,
    IntegerCuts,
    SharedProducts,
    OrbitTransport,
    PencilDual,
    SubspaceConflict,
    SimultaneousLifts,
    HyperedgeConflict,
    OutputTransfer,
    SkewAugmentation,
    MovingSkew,
    MovingProducts,
    AnisotropicKrawtchouk,
    CoupledConductors,
    ProjectionMoments,
    OrbitResidual,
}
pub const N: usize = 46;
pub const NAMES: [&str; N] = [
    "Concision",
    "Contraction",
    "Capacity",
    "SpanCut",
    "1C",
    "Labels2A",
    "Q4",
    "RQ",
    "Quotient",
    "MixedGrid",
    "Cross",
    "Tight",
    "Profile",
    "Lift",
    "Flag",
    "Multiplicity",
    "TightCover",
    "Packing",
    "PuncturedCode",
    "MixedDistancePacking",
    "BasisPricing",
    "SubcodeSpectrum",
    "HigherRankPricing",
    "TriplePacking",
    "MultiPuncture",
    "SplitCompatibility",
    "InverseTriple",
    "FactorRankCoverage",
    "KoszulPacking",
    "DisjointSupport",
    "WeightDistribution",
    "IntegerCuts",
    "SharedProducts",
    "OrbitTransport",
    "PencilDual",
    "SubspaceConflict",
    "SimultaneousLifts",
    "HyperedgeConflict",
    "OutputTransfer",
    "SkewAugmentation",
    "MovingSkew",
    "MovingProducts",
    "AnisotropicKrawtchouk",
    "CoupledConductors",
    "ProjectionMoments",
    "OrbitResidual",
];
#[derive(Clone, Copy, Debug)]
pub struct EventMask(pub u8);
impl EventMask {
    pub const INPUT: Self = Self(1);
    pub const CAP: Self = Self(2);
    pub const GRID: Self = Self(4);
    pub const MODEL: Self = Self(8);
    pub const EXCLUSION_ADDED: Self = Self(16);
    pub const ROOT: Self = Self(3);
    pub fn has(self, ev: Self) -> bool {
        self.0 & ev.0 != 0
    }
}
#[derive(PartialEq, Eq, Debug)]
pub enum Applicability {
    Skip,
    Run,
}
pub enum RuleOutcome<P = Step> {
    Open,
    Excluded(P),
    Model(Vec<Term>),
}
pub trait Rule: Sync {
    fn id(&self) -> RuleId;
    fn probe(&self, state: &NodeState, events: EventMask) -> Applicability;
    /// Scheduling may defer an applicable rule without deriving a bound.
    fn probe_with_budget(
        &self,
        state: &NodeState,
        events: EventMask,
        _budget: &Budget,
    ) -> Applicability {
        self.probe(state, events)
    }
    fn apply(&self, state: &mut NodeState, budget: Budget) -> RuleOutcome;
}
pub struct Counters {
    pub timeline: std::sync::OnceLock<RuleTimeline>,
    pub reduction_open: std::sync::OnceLock<Instant>,
    pub root_pass: std::sync::OnceLock<rules::RootPass>,
    /// Checked only on the original input, never on a projected child.
    pub root_lower: AtomicU64,
    pub calls: [AtomicU64; N],
    pub wins: [AtomicU64; N],
    pub ns: [AtomicU64; N],
    pub visited: AtomicU64,
    pub cells: AtomicU64,
    pub excluded: AtomicU64,
    pub planned: AtomicU64,
    pub cell_rules: [AtomicU64; N],
    pub masks: [AtomicU64; 3],
}
impl Default for Counters {
    fn default() -> Self {
        Self {
            timeline: Default::default(),
            reduction_open: Default::default(),
            root_pass: Default::default(),
            root_lower: AtomicU64::new(0),
            calls: [const { AtomicU64::new(0) }; N],
            wins: [const { AtomicU64::new(0) }; N],
            ns: [const { AtomicU64::new(0) }; N],
            visited: AtomicU64::new(0),
            cells: AtomicU64::new(0),
            excluded: AtomicU64::new(0),
            planned: AtomicU64::new(0),
            cell_rules: [const { AtomicU64::new(0) }; N],
            masks: Default::default(),
        }
    }
}
#[derive(Clone)]
pub struct Budget {
    pub interrupted: Arc<AtomicBool>,
    pub paused: Arc<AtomicBool>,
    pub nodes: usize,
    pub stop: Arc<AtomicBool>,
    pub(crate) branch_stop: Option<Arc<AtomicBool>>,
    /// This pass competes with other quotient nodes for worker time.
    pub(crate) frontier: bool,
    /// Per-rule adaptive skip bitmask used only on frontier descendants.
    /// Skipping a rule is strictly sound (yields `Open`).
    pub(crate) skip_rules: u64,
    pub until: Instant,
    pub stats: Arc<Counters>,
    pub optimized: bool,
    pub axes: [usize; 3],
    pub walk_cpus: Arc<Vec<usize>>,
}
impl Budget {
    pub fn new(nodes: usize, limit: Duration) -> Self {
        Self {
            interrupted: Default::default(),
            paused: Default::default(),
            nodes,
            stop: Arc::default(),
            branch_stop: None,
            frontier: false,
            skip_rules: 0,
            until: Instant::now() + limit,
            stats: Arc::default(),
            optimized: true,
            axes: [0, 1, 2],
            walk_cpus: Default::default(),
        }
    }
    pub fn expired(&self) -> bool {
        loop {
            if self.stop.load(std::sync::atomic::Ordering::Acquire)
                || self.branch_stop.as_ref().is_some_and(|s| s.load(Relaxed))
                || self.interrupted.load(Relaxed)
                || Instant::now() >= self.until
            {
                return true;
            }
            if !self.paused.load(Relaxed) {
                return false;
            }
            std::thread::park_timeout(Duration::from_millis(100));
        }
    }
    pub fn limited(&self, n: usize) -> Self {
        let mut b = self.clone();
        b.nodes = b.nodes.min(n);
        b
    }
    #[inline]
    pub(crate) fn skips(&self, id: RuleId) -> bool {
        self.frontier && (self.skip_rules & (1u64 << (id as usize))) != 0
    }
}
pub struct NodeState {
    tensor: TensorF2,
    cap: usize,
    ranks: OnceCell<[usize; 3]>,
    classes: OnceCell<ClassLease>,
    // (proposed lower bound, axis) for this tensor's uniform capacity dual.
    capacity_hint: Option<(usize, usize)>,
    packing_hint: Option<(usize, usize, rules::packing::PackingKind)>,
    pub(crate) grid: Option<Grid>,
    pub(crate) lifted: Option<(u32, Vec<Term>)>,
}
// A class table belongs to exactly one unchanged tensor. Retain at most one
// empty workspace per worker. The verifier has separate storage.
use sudriter_cert::classes::Classes;
thread_local! {
    static TABLE: std::cell::RefCell<Classes> = std::cell::RefCell::default();
}
struct ClassLease(Classes);
impl Drop for ClassLease {
    fn drop(&mut self) {
        TABLE.with_borrow_mut(|free| *free = std::mem::take(&mut self.0));
    }
}
impl NodeState {
    pub fn new(t: TensorF2, cap: usize) -> Self {
        Self {
            tensor: t,
            cap,
            ranks: OnceCell::new(),
            classes: OnceCell::new(),
            capacity_hint: None,
            packing_hint: None,
            grid: None,
            lifted: None,
        }
    }
    pub fn tensor(&self) -> &TensorF2 {
        &self.tensor
    }
    pub fn cap(&self) -> usize {
        self.cap
    }
    fn classes<T>(&self, cache: bool, deny: &[Vec<u32>; 2], f: impl FnOnce(&Classes) -> T) -> T {
        if !cache || deny.iter().any(|v| !v.is_empty()) {
            return sudriter_cert::classes::with_classes(&self.tensor, deny, f);
        }
        let c = self.classes.get_or_init(|| {
            let mut table = TABLE.with_borrow_mut(std::mem::take);
            table.build(&self.tensor, deny);
            ClassLease(table)
        });
        f(&c.0)
    }
    pub fn ranks(&self) -> [usize; 3] {
        *self.ranks.get_or_init(|| {
            [
                self.tensor.support(0).len(),
                self.tensor.support(1).len(),
                bitops::output_rank(&self.tensor),
            ]
        })
    }
    pub fn reset(&mut self, t: TensorF2, cap: usize) -> EventMask {
        let change = if t != self.tensor {
            self.tensor = t;
            self.ranks.take();
            self.classes.take();
            self.capacity_hint = None;
            self.packing_hint = None;
            EventMask::ROOT
        } else {
            EventMask::CAP
        };
        self.cap = cap;
        self.grid = None;
        self.lifted = None;
        change
    }
    pub fn set_lift(&mut self, x: u32, w: Vec<Term>) -> EventMask {
        self.lifted = Some((x, w));
        EventMask::MODEL
    }
}
pub fn dispatch(rule: &dyn Rule, state: &mut NodeState, ev: EventMask, b: &Budget) -> RuleOutcome {
    if b.expired()
        || b.skips(rule.id())
        || rule.probe_with_budget(state, ev, b) == Applicability::Skip
    {
        return RuleOutcome::Open;
    }
    run_rule(rule, state, b)
}
fn run_rule(rule: &dyn Rule, state: &mut NodeState, b: &Budget) -> RuleOutcome {
    if debug_samples::enabled() {
        return debug_samples::observe(rule, state, b);
    }
    apply_rule(rule, state, b)
}
#[inline]
fn apply_rule(rule: &dyn Rule, state: &mut NodeState, b: &Budget) -> RuleOutcome {
    measured(
        b,
        rule.id(),
        || rule.apply(state, b.clone()),
        |ans| matches!(ans, RuleOutcome::Excluded(_)),
    )
}
pub fn measured<T>(
    b: &Budget,
    rule: RuleId,
    work: impl FnOnce() -> T,
    cut: impl FnOnce(&T) -> bool,
) -> T {
    let i = rule as usize;
    let trace = b.stats.timeline.get();
    if let Some(trace) = trace {
        trace.record(i, false, Instant::now());
    }
    let start = Instant::now();
    let ans = work();
    let finish = Instant::now();
    b.stats.calls[i].fetch_add(1, Relaxed);
    b.stats.ns[i].fetch_add((finish - start).as_nanos() as u64, Relaxed);
    if cut(&ans) {
        if let Some(trace) = trace {
            trace.record(i, true, finish);
        }
        b.stats.wins[i].fetch_add(1, Relaxed);
    }
    ans
}
