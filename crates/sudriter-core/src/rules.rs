use super::*;
use RuleOutcome::*;
fn app(ok: bool) -> Applicability {
    if ok {
        Applicability::Run
    } else {
        Applicability::Skip
    }
}
fn fits(s: &NodeState) -> bool {
    sudriter_cert::valid_classes(&s.tensor) && s.cap < s.tensor.bits.len()
}
#[path = "rules/capacity.rs"]
pub mod capacity;
#[path = "rules/concision.rs"]
pub mod concision;
#[path = "rules/contraction.rs"]
pub mod contraction;
#[path = "rules/cross.rs"]
pub mod cross;
#[path = "rules/flag.rs"]
pub mod flag;
#[path = "rules/labels_2a.rs"]
pub mod labels_2a;
#[path = "rules/lift.rs"]
pub mod lift;
#[path = "rules/mixed_grid.rs"]
pub mod mixed_grid;
#[path = "rules/multiplicity.rs"]
pub mod multiplicity;
#[path = "rules/packing.rs"]
pub mod packing;
#[path = "rules/profile.rs"]
pub mod profile;
#[path = "rules/q4.rs"]
pub mod q4;
#[path = "rules/quotient.rs"]
pub mod quotient;
#[path = "rules/restricted_rq.rs"]
pub mod restricted_rq;
#[path = "rules/span_cut.rs"]
pub mod span_cut;
#[path = "rules/tight.rs"]
pub mod tight;
#[path = "rules/tight_cover.rs"]
pub mod tight_cover;
#[path = "rules/weights_1c.rs"]
pub mod weights_1c;

const ROOTS: [&dyn Rule; 13] = [
    &concision::Concision,
    &contraction::Contraction,
    &capacity::Capacity,
    &span_cut::SpanCut,
    &multiplicity::Multiplicity,
    &tight_cover::TightCover,
    &mixed_grid::MixedGrid,
    &weights_1c::Weights1C,
    &q4::Q4,
    &labels_2a::Labels2A,
    &quotient::Quotient,
    &restricted_rq::RestrictedRQ,
    &packing::Packing,
];

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum RootAction {
    Entered,
    Filtered,
    CoveredByQ4,
    WideUnsupported,
}

/// One observation per root rule and target. Child dispatches and previous
/// budgets must never turn a skipped root probe into a successful call.
pub struct RootPass {
    pub dims: [usize; 3],
    pub cap: usize,
    actions: [std::sync::OnceLock<RootAction>; N],
}
impl RootPass {
    fn new(dims: [usize; 3], cap: usize) -> Self {
        Self {
            dims,
            cap,
            actions: Default::default(),
        }
    }
    fn record(&self, id: RuleId, action: RootAction) {
        let _ = self.actions[id as usize].set(action);
    }
    pub fn observations(&self) -> impl Iterator<Item = (RuleId, Option<RootAction>)> + '_ {
        ROOTS.into_iter().map(|rule| {
            let id = rule.id();
            (id, self.actions[id as usize].get().copied())
        })
    }
}

pub fn leaf(s: &mut NodeState, b: &Budget) -> RuleOutcome {
    for rule in [
        &concision::Concision as &dyn Rule,
        &span_cut::SpanCut,
        &weights_1c::Weights1C,
        &q4::Q4,
        &labels_2a::Labels2A,
    ] {
        let result = dispatch(rule, s, EventMask::ROOT, b);
        if !matches!(result, Open) {
            return result;
        }
        if rule.id() == RuleId::Q4
            && s.cap == s.tensor.dims[2] + 4
            && s.ranks()[2] == s.tensor.dims[2]
        {
            return Open;
        }
    }
    Open
}
pub fn solve(s: &mut NodeState, b: &Budget) -> RuleOutcome {
    // Use the two shortest axes for packed slices. The witness stores the
    // involution so that the checker always starts in the caller's coordinates.
    let d = s.tensor.dims;
    let axis = usize::from(d[1] > d[0]);
    if d[axis] > d[2] {
        let mut order = [0, 1, 2];
        order.swap(2, axis);
        let mut node = NodeState::new(s.tensor.permute(order), s.cap);
        let mut child = b.clone();
        child.axes = order;
        let result = solve(&mut node, &child);
        s.capacity_hint = node.capacity_hint.map(|(bound, a)| (bound, order[a]));
        s.packing_hint = node.packing_hint.map(|(bound, a, k)| (bound, order[a], k));
        return match result {
            Excluded(p) => Excluded(Step::Swap(axis as u8, Box::new(p))),
            Model(mut v) => {
                for w in &mut v {
                    w.swap(2, axis)
                }
                Model(v)
            }
            Open => Open,
        };
    }
    let pass = b.stats.root_pass.get_or_init(|| RootPass::new(d, s.cap));
    for rule in ROOTS {
        if b.expired() {
            return Open;
        }
        if rule.id() == RuleId::Labels2A
            && fits(s)
            && s.cap == s.tensor.dims[2] + 4
            && s.ranks()[2] == s.tensor.dims[2]
        {
            // The four-generator partition already spent its budget here.
            pass.record(rule.id(), RootAction::CoveredByQ4);
            continue;
        }
        if rule.probe(s, EventMask::ROOT) == Applicability::Skip {
            pass.record(rule.id(), RootAction::Filtered);
            continue;
        }
        pass.record(rule.id(), RootAction::Entered);
        let result = run_rule(rule, s, b);
        if !matches!(result, Open) {
            return result;
        }
    }
    Open
}

/// Large modes retain flattening and contraction capacity. Never pass a
/// truncated word to a small-mode proof rule.
pub fn solve_wide(t: &wide::Tensor, cap: usize, b: &Budget) -> Option<Step> {
    let pass = b.stats.root_pass.get_or_init(|| RootPass::new(t.dims, cap));
    for rule in ROOTS {
        if !matches!(rule.id(), RuleId::Concision | RuleId::Capacity) {
            pass.record(rule.id(), RootAction::WideUnsupported);
        }
    }
    pass.record(RuleId::Concision, RootAction::Entered);
    let ranks = measured(
        b,
        RuleId::Concision,
        || t.ranks(),
        |r| r.iter().any(|&v| v > cap),
    );
    if let Some(i) = ranks.iter().position(|&n| n > cap) {
        return Some(Step::Flat(i as u8));
    }
    let mut best = *ranks.iter().max().unwrap();
    for axis in 0..3 {
        if b.expired() {
            break;
        }
        pass.record(RuleId::Capacity, RootAction::Entered);
        if let Some((lower, proof)) = measured(
            b,
            RuleId::Capacity,
            || capacity::Capacity::projected(t, axis),
            |result| result.as_ref().is_some_and(|(v, _)| *v > cap),
        ) {
            if lower > cap {
                return Some(proof);
            }
            if lower > best && wide::verify(t, lower - 1, &proof).is_ok() {
                best = lower;
                b.stats.root_lower.fetch_max(lower as u64, Relaxed);
            }
        }
    }
    None
}

impl RootPass {
    pub(crate) fn saved(&self) -> ([usize; 3], [Option<RootAction>; N]) {
        (self.dims, self.actions.each_ref().map(|a| a.get().copied()))
    }
    pub(crate) fn from_saved(
        dims: [usize; 3],
        cap: usize,
        actions: [Option<RootAction>; N],
    ) -> Self {
        Self {
            dims,
            cap,
            actions: actions.map(|x| {
                let cell = std::sync::OnceLock::new();
                if let Some(action) = x {
                    let _ = cell.set(action);
                }
                cell
            }),
        }
    }
}

/// Replay the exclusion-dependent part of the local fixpoint. Each ban
/// carries a complete proof in this node's own quotient coordinates.
pub(crate) fn revisit(
    node: &NodeState,
    budget: &Budget,
    events: EventMask,
    bans: &[(u8, u32, Step)],
) -> RuleOutcome {
    if !events.has(EventMask::EXCLUSION_ADDED)
        || bans.is_empty()
        || !fits(node)
        || node.cap == 0
        || budget.expired()
    {
        return Open;
    }
    measured(
        budget,
        RuleId::RestrictedRQ,
        || labels_2a::decide(node, budget, bans, RuleId::RestrictedRQ),
        |p| matches!(p, Excluded(_)),
    )
}
