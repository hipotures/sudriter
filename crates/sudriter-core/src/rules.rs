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
#[path = "tight_cover_filter.rs"]
pub mod tight_cover_filter;
#[path = "rules/weights_1c.rs"]
pub mod weights_1c;
#[path = "rules/punctured_code.rs"]
pub mod punctured_code;
#[path = "rules/mixed_distance_packing.rs"]
pub mod mixed_distance_packing;
#[path = "rules/basis_pricing.rs"]
pub mod basis_pricing;
#[path = "rules/subcode_spectrum.rs"]
pub mod subcode_spectrum;
#[path = "rules/higher_rank_pricing.rs"]
pub mod higher_rank_pricing;
#[path = "rules/triple_packing.rs"]
pub mod triple_packing;
#[path = "rules/multi_puncture.rs"]
pub mod multi_puncture;
#[path = "rules/split_compatibility.rs"]
pub mod split_compatibility;
#[path = "rules/inverse_triple.rs"]
pub mod inverse_triple;
#[path = "rules/factor_rank_coverage.rs"]
pub mod factor_rank_coverage;
#[path = "rules/koszul_packing.rs"]
pub mod koszul_packing;
#[path = "rules/disjoint_support.rs"]
pub mod disjoint_support;
#[path = "rules/weight_distribution.rs"]
pub mod weight_distribution;
#[path = "rules/integer_cuts.rs"]
pub mod integer_cuts;
#[path = "rules/shared_products.rs"]
pub mod shared_products;
#[path = "rules/orbit_transport.rs"]
pub mod orbit_transport;
#[path = "rules/pencil_dual.rs"]
pub mod pencil_dual;
#[path = "rules/subspace_conflict.rs"]
pub mod subspace_conflict;
#[path = "rules/simultaneous_lifts.rs"]
pub mod simultaneous_lifts;
#[path = "rules/hyperedge_conflict.rs"]
pub mod hyperedge_conflict;
#[path = "rules/output_transfer.rs"]
pub mod output_transfer;
#[path = "rules/skew_augmentation.rs"]
pub mod skew_augmentation;
#[path = "rules/moving_skew.rs"]
pub mod moving_skew;
#[path = "rules/moving_products.rs"]
pub mod moving_products;
#[path = "rules/anisotropic_krawtchouk.rs"]
pub mod anisotropic_krawtchouk;
#[path = "rules/coupled_conductors.rs"]
pub mod coupled_conductors;
#[path = "rules/projection_moments.rs"]
pub mod projection_moments;
#[path = "rules/orbit_residual.rs"]
pub mod orbit_residual;

// Ordered in three cost tiers while keeping RuleId discriminants 0..37 and
// rule_slots untouched for checkpoint compatibility:
//   Tier 0: fast leaf / algebraic / coding / LP rules
//   Tier 1: bounded combinatorial / symmetry reducers
//   Tier 2: heavy grid search
const TIER0_ROOTS: [&dyn Rule; 21] = [
    &concision::Concision,
    &contraction::Contraction,
    &capacity::Capacity,
    &pencil_dual::PencilDual,
    &span_cut::SpanCut,
    &weights_1c::Weights1C,
    &packing::Packing,
    &punctured_code::PuncturedCode,
    &mixed_distance_packing::MixedDistancePacking,
    &basis_pricing::BasisPricing,
    &subcode_spectrum::SubcodeSpectrum,
    &higher_rank_pricing::HigherRankPricing,
    &triple_packing::TriplePacking,
    &multi_puncture::MultiPuncture,
    &split_compatibility::SplitCompatibility,
    &inverse_triple::InverseTriple,
    &koszul_packing::KoszulPacking,
    &disjoint_support::DisjointSupport,
    &weight_distribution::WeightDistribution,
    &integer_cuts::IntegerCuts,
    &factor_rank_coverage::FactorRankCoverage,
];

const ROOTS: [&dyn Rule; 41] = [
    // Tier 0
    &concision::Concision,
    &contraction::Contraction,
    &capacity::Capacity,
    &pencil_dual::PencilDual,
    &span_cut::SpanCut,
    &weights_1c::Weights1C,
    &packing::Packing,
    &punctured_code::PuncturedCode,
    &mixed_distance_packing::MixedDistancePacking,
    &basis_pricing::BasisPricing,
    &subcode_spectrum::SubcodeSpectrum,
    &higher_rank_pricing::HigherRankPricing,
    &triple_packing::TriplePacking,
    &multi_puncture::MultiPuncture,
    &split_compatibility::SplitCompatibility,
    &inverse_triple::InverseTriple,
    &koszul_packing::KoszulPacking,
    &disjoint_support::DisjointSupport,
    &weight_distribution::WeightDistribution,
    &integer_cuts::IntegerCuts,
    &factor_rank_coverage::FactorRankCoverage,
    // Tier 1
    &simultaneous_lifts::SimultaneousLifts,
    &skew_augmentation::SkewAugmentation,
    &moving_skew::MovingSkew,
    &moving_products::MovingProducts,
    &anisotropic_krawtchouk::AnisotropicKrawtchouk,
    &multiplicity::Multiplicity,
    &tight_cover::TightCover,
    &q4::Q4,
    &labels_2a::Labels2A,
    &quotient::Quotient,
    &restricted_rq::RestrictedRQ,
    &shared_products::SharedProducts,
    &output_transfer::OutputTransfer,
    &coupled_conductors::CoupledConductors,
    &projection_moments::ProjectionMoments,
    &orbit_transport::OrbitTransport,
    &subspace_conflict::SubspaceConflict,
    &hyperedge_conflict::HyperedgeConflict,
    // Tier 2
    &mixed_grid::MixedGrid,
    &orbit_residual::OrbitResidual,
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum RuleTier {
    Zero,
    One,
    Two,
}

fn rule_tier(id: RuleId) -> RuleTier {
    match id {
        RuleId::Concision
        | RuleId::Contraction
        | RuleId::Capacity
        | RuleId::PencilDual
        | RuleId::SpanCut
        | RuleId::Weights1C
        | RuleId::Packing
        | RuleId::PuncturedCode
        | RuleId::MixedDistancePacking
        | RuleId::BasisPricing
        | RuleId::SubcodeSpectrum
        | RuleId::HigherRankPricing
        | RuleId::TriplePacking
        | RuleId::MultiPuncture
        | RuleId::SplitCompatibility
        | RuleId::InverseTriple
        | RuleId::KoszulPacking
        | RuleId::DisjointSupport
        | RuleId::WeightDistribution
        | RuleId::IntegerCuts
        | RuleId::FactorRankCoverage
        | RuleId::SkewAugmentation
        | RuleId::MovingSkew
        | RuleId::MovingProducts
        | RuleId::AnisotropicKrawtchouk => RuleTier::Zero,
        RuleId::Multiplicity
        | RuleId::SimultaneousLifts
        | RuleId::TightCover
        | RuleId::Q4
        | RuleId::Labels2A
        | RuleId::Quotient
        | RuleId::RestrictedRQ
        | RuleId::SharedProducts
        | RuleId::OrbitTransport
        | RuleId::SubspaceConflict
        | RuleId::HyperedgeConflict
        | RuleId::OutputTransfer
        | RuleId::CoupledConductors
        | RuleId::ProjectionMoments => RuleTier::One,
        RuleId::MixedGrid | RuleId::OrbitResidual => RuleTier::Two,
        _ => RuleTier::One,
    }
}

/// Rules already executed (or intentionally deferred) during the root packing+coding scan.
fn skip_when_packing_done(id: RuleId) -> bool {
    matches!(
        id,
        RuleId::Packing
            | RuleId::PuncturedCode
            | RuleId::MixedDistancePacking
            | RuleId::BasisPricing
            | RuleId::SubcodeSpectrum
            | RuleId::HigherRankPricing
            | RuleId::TriplePacking
            | RuleId::MultiPuncture
            | RuleId::SplitCompatibility
            | RuleId::InverseTriple
            | RuleId::FactorRankCoverage
            | RuleId::KoszulPacking
            | RuleId::DisjointSupport
            | RuleId::WeightDistribution
            | RuleId::IntegerCuts
            | RuleId::OrbitTransport
            | RuleId::SubspaceConflict
            | RuleId::HyperedgeConflict
    )
}

/// Bound initial root-pass time for Tier 1 and Tier 2 rules so no single slow
/// rule can starve downstream root checks or the frontier DAG.
fn root_slice(id: RuleId, b: &Budget) -> Budget {
    if b.frontier {
        return b.clone();
    }
    let remaining = b.until.saturating_duration_since(Instant::now());
    let cap = match rule_tier(id) {
        RuleTier::Zero
            if id == RuleId::SkewAugmentation
                || id == RuleId::MovingSkew
                || id == RuleId::MovingProducts =>
        {
            (remaining / 4).min(Duration::from_millis(500))
        }
        RuleTier::Zero if id == RuleId::AnisotropicKrawtchouk => {
            (remaining / 4).min(Duration::from_millis(250))
        }
        RuleTier::Zero => return b.clone(),
        // SharedProducts is only eligible on structured plane-grid shapes and
        // takes ~2.2s on MM 3x3x3 cap=19; give it a generous but bounded share.
        RuleTier::One if id == RuleId::SharedProducts => {
            (remaining / 2).min(Duration::from_secs(10))
        }
        RuleTier::One if id == RuleId::SubspaceConflict || id == RuleId::HyperedgeConflict => {
            (remaining / 2).min(Duration::from_secs(3))
        }
        RuleTier::One if id == RuleId::OutputTransfer => {
            (remaining / 2).min(Duration::from_secs(2))
        }
        RuleTier::One if id == RuleId::CoupledConductors => {
            (remaining / 4).min(Duration::from_millis(400))
        }
        RuleTier::One if id == RuleId::ProjectionMoments => {
            (remaining / 4).min(Duration::from_millis(250))
        }
        RuleTier::Two if id == RuleId::OrbitResidual => {
            if remaining >= Duration::from_secs(30) {
                (remaining * 3 / 4).min(Duration::from_secs(300))
            } else {
                (remaining / 6).min(Duration::from_millis(250))
            }
        }
        RuleTier::One | RuleTier::Two => (remaining / 6).min(Duration::from_millis(500)),
    };
    let mut sliced = b.clone();
    sliced.until = sliced.until.min(Instant::now() + cap);
    sliced
}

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
            actions: std::array::from_fn(|_| Default::default()),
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
    solve_after_scan(s, b, false)
}
pub(crate) fn solve_after_scan(s: &mut NodeState, b: &Budget, packing_done: bool) -> RuleOutcome {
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
        let result = solve_after_scan(&mut node, &child, packing_done);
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
        if rule.id() == RuleId::TightCover && tight_cover_filter::shape_filter(d, s.cap).is_some() {
            pass.record(rule.id(), RootAction::Filtered);
            continue;
        }
        if packing_done && skip_when_packing_done(rule.id()) {
            continue;
        }
        if b.skips(rule.id()) {
            continue;
        }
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
        let sliced = root_slice(rule.id(), b);
        if rule.probe_with_budget(s, EventMask::ROOT, &sliced) == Applicability::Skip {
            pass.record(rule.id(), RootAction::Filtered);
            continue;
        }
        pass.record(rule.id(), RootAction::Entered);
        let result = run_rule(rule, s, &sliced);
        if !matches!(result, Open) {
            return result;
        }
    }
    Open
}

fn fast_lower_exclude(t: &TensorF2, cap: usize, b: &Budget) -> Option<Step> {
    let d = t.dims;
    let axis = usize::from(d[1] > d[0]);
    if d[axis] > d[2] {
        let mut order = [0, 1, 2];
        order.swap(2, axis);
        let mut child = b.clone();
        child.axes = order;
        let step = fast_lower_exclude(&t.permute(order), cap, &child)?;
        return Some(Step::Swap(axis as u8, Box::new(step)));
    }
    let mut node = NodeState::new(t.clone(), cap);
    for rule in TIER0_ROOTS {
        if b.expired() {
            return None;
        }
        if let Excluded(step) = dispatch(rule, &mut node, EventMask::ROOT, b) {
            return Some(step);
        }
    }
    // Multiplicity runs on at most 15 directions and 105 pairs when a in 3..=4,
    // certifying tight bounds such as MM 2x2x5 >= 17 in under a millisecond.
    if !b.expired() && (3..=4).contains(&node.tensor.dims[0]) && node.cap >= 2 {
        let mut mb = b.limited(50_000);
        mb.until = mb.until.min(Instant::now() + Duration::from_millis(50));
        if let Excluded(step) = dispatch(&multiplicity::Multiplicity, &mut node, EventMask::ROOT, &mb) {
            return Some(step);
        }
    }
    None
}

/// Binary-search a certified root lower bound in `low..=high` using fast Tier-0
/// rules (plus `SharedProducts::partial` and tightly bounded `Multiplicity`).
/// Returns `Some((lower, step))` where `sudriter_cert::verify(t, lower - 1, &step)` succeeds.
pub fn probe_root_lower(t: &TensorF2, low: usize, high: usize, b: &Budget) -> Option<(usize, Step)> {
    if low > high || b.frontier || b.expired() {
        return None;
    }
    let remaining = b.until.saturating_duration_since(Instant::now());
    let total = (remaining / 10).min(Duration::from_secs(2));
    if total.is_zero() {
        return None;
    }
    let mut pb = b.clone();
    pb.frontier = false;
    pb.skip_rules = 0;
    pb.stats = Arc::default();
    pb.until = pb.until.min(Instant::now() + total);

    let mut best_lower = low;
    let mut best: Option<(usize, Step)> = None;

    // 1. Collect free numeric bounds from Capacity / Packing at `high` (single pass).
    {
        let mut state = NodeState::new(t.clone(), high);
        for rule in [&capacity::Capacity as &dyn Rule, &packing::Packing] {
            if pb.expired() {
                break;
            }
            if let Excluded(step) = dispatch(rule, &mut state, EventMask::ROOT, &pb)
                && sudriter_cert::verify(t, high, &step).is_ok()
            {
                return Some((high + 1, step));
            }
        }
        if let Some((lb, step)) = state.checked_root_lower_proof()
            && lb > best_lower
            && lb <= high + 1
        {
            best_lower = lb;
            best = Some((lb, step));
        }
    }

    // 1b. Certified PencilDual LP bound (closes all MM 2x2xn in a single shot).
    if best_lower <= high
        && !pb.expired()
        && let Some((lb, axis, w)) = pencil_dual::lower_bound_until(t, None, &pb)
        && lb > best_lower
        && lb <= high + 1
    {
        let step = Step::PencilDual(axis, w);
        if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
            best_lower = lb;
            best = Some((lb, step));
        }
    }

    // 1c. Certified SimultaneousLifts (Astra Rule A: closes MM 2x3x4 >= 20, MM 2x3x5 >= 25).
    if best_lower <= high
        && !pb.expired()
        && let Some((lb, step)) = simultaneous_lifts::probe_lower(t, best_lower, &pb)
        && lb > best_lower
        && sudriter_cert::verify(t, lb - 1, &step).is_ok()
    {
        best_lower = lb.min(high + 1);
        best = Some((best_lower, step));
        if best_lower > high {
            return best;
        }
    }

    // 1d. Certified SkewAugmentation (closes MM 2x3x6 = 30, MM 2x4x4 >= 25).
    if best_lower <= high
        && !pb.expired()
        && let Some((lb, step)) = skew_augmentation::probe_lower(t, best_lower, &pb)
        && lb > best_lower
        && sudriter_cert::verify(t, lb - 1, &step).is_ok()
    {
        best_lower = lb.min(high + 1);
        best = Some((best_lower, step));
        if best_lower > high {
            return best;
        }
    }

    // 1e. Certified MovingSkew (closes MM 2x4x4 = 26, MM 2x4x5 >= 31 in < 2 ms).
    if best_lower <= high
        && !pb.expired()
        && let Some((lb, step)) = moving_skew::probe_lower(t, best_lower, &pb)
        && lb > best_lower
        && sudriter_cert::verify(t, lb - 1, &step).is_ok()
    {
        best_lower = lb.min(high + 1);
        best = Some((best_lower, step));
        if best_lower > high {
            return best;
        }
    }

    // 1f. Certified MovingProducts (closes MM 4x4x4 >= 36, MM 3x4x4 >= 31,
    // MM 3x3x4 >= 26, MM 2x4x5 >= 32, MM 2x5x5 >= 38, MM 2x3x7..9 exact).
    if best_lower <= high
        && !pb.expired()
        && let Some((lb, step)) = moving_products::probe_lower(t, best_lower, &pb)
        && lb > best_lower
        && sudriter_cert::verify(t, lb - 1, &step).is_ok()
    {
        best_lower = lb.min(high + 1);
        best = Some((best_lower, step));
        if best_lower > high {
            return best;
        }
    }

    // 1e. Certified OutputTransfer (closes MM 3x3x3 >= 21 in ~150 ms) with a tight slice.
    let ot_rem = b.until.saturating_duration_since(Instant::now());
    let ot_slice = (ot_rem / 4).min(Duration::from_millis(500));
    if best_lower <= high && !ot_slice.is_zero() {
        let mut otb = b.clone();
        otb.frontier = false;
        otb.skip_rules = 0;
        otb.stats = Arc::default();
        otb.until = otb.until.min(Instant::now() + ot_slice);
        if let Some((lb, step)) = output_transfer::probe_lower(t, best_lower, high, &otb)
            && lb > best_lower
            && lb <= high + 1
            && sudriter_cert::verify(t, lb - 1, &step).is_ok()
        {
            best_lower = lb;
            best = Some((lb, step));
            if best_lower > high {
                return best;
            }
        }
    }

    // 1g. Certified AnisotropicKrawtchouk (CutParity + ETG-AK, budgeted <= 150ms).
    if best_lower <= high
        && !pb.expired()
        && let Some((lb, step)) = anisotropic_krawtchouk::probe_lower(t, best_lower, high, &pb)
        && lb > best_lower
        && lb <= high + 1
        && sudriter_cert::verify(t, lb - 1, &step).is_ok()
    {
        best_lower = lb;
        best = Some((lb, step));
        if best_lower > high {
            return best;
        }
    }

    // 1h. Certified CoupledConductors (SDT v2 opcode 44, budgeted <= 400ms).
    let cc_rem = b.until.saturating_duration_since(Instant::now());
    let cc_slice = (cc_rem / 4).min(Duration::from_millis(400));
    if best_lower <= high && !cc_slice.is_zero() {
        let mut ccb = b.clone();
        ccb.frontier = false;
        ccb.skip_rules = 0;
        ccb.stats = Arc::default();
        ccb.until = ccb.until.min(Instant::now() + cc_slice);
        if let Some((lb, step)) = coupled_conductors::probe_lower(t, best_lower, &ccb)
            && lb > best_lower
            && lb <= high + 1
            && sudriter_cert::verify(t, lb - 1, &step).is_ok()
        {
            best_lower = lb;
            best = Some((lb, step));
            if best_lower > high {
                return best;
            }
        }
    }

    // 1i. Certified ProjectionMoments (SDT v2 opcode 45, pure leaf, budgeted <= 250ms).
    let pm_rem = b.until.saturating_duration_since(Instant::now());
    let pm_slice = (pm_rem / 4).min(Duration::from_millis(250));
    if best_lower <= high && !pm_slice.is_zero() {
        let mut pmb = b.clone();
        pmb.frontier = false;
        pmb.skip_rules = 0;
        pmb.stats = Arc::default();
        pmb.until = pmb.until.min(Instant::now() + pm_slice);
        if let Some((lb, step)) = projection_moments::probe_lower(t, best_lower, &pmb) {
            let capped = lb.min(high + 1);
            if capped > best_lower && sudriter_cert::verify(t, capped - 1, &step).is_ok() {
                best_lower = capped;
                best = Some((capped, step));
                if best_lower > high {
                    return best;
                }
            }
        }
    }

    // 2. Include SharedProducts::partial when applicable within the probe budget.
    if best_lower <= high
        && !pb.expired()
        && let Some((lb, axis, w)) = shared_products::partial(t, high, best_lower, &pb)
        && lb > best_lower
        && lb <= high + 1
    {
        let step = Step::SharedProducts(axis, w);
        if sudriter_cert::verify(t, lb - 1, &step).is_ok() {
            best_lower = lb;
            best = Some((lb, step));
        }
    }

    // 3. Binary-search `best_lower..=high` using fast leaf rules.
    let mut lo = best_lower;
    let mut hi = high;
    while lo <= hi && !pb.expired() {
        let mid = lo + (hi - lo) / 2;
        if let Some(step) = fast_lower_exclude(t, mid, &pb)
            && sudriter_cert::verify(t, mid, &step).is_ok()
        {
            best = Some((mid + 1, step));
            best_lower = mid + 1;
            lo = mid + 1;
        } else {
            if mid == 0 {
                break;
            }
            hi = mid - 1;
        }
    }

    // 4. Bounded SubspaceConflict upward step (lifts MM 2x3x4 >= 19, MM 2x3x5 >= 23).
    // Give it its own proportional slice (up to 2.5s) since solve closes those in ~1.3-1.4s.
    let sc_rem = b.until.saturating_duration_since(Instant::now());
    let sc_slice = (sc_rem / 2).min(Duration::from_millis(2500));
    if best_lower <= high && !sc_slice.is_zero() {
        let mut scb = b.clone();
        scb.frontier = false;
        scb.skip_rules = 0;
        scb.stats = Arc::default();
        scb.until = scb.until.min(Instant::now() + sc_slice);
        if let Some((lb, step)) = subspace_conflict::probe_lower(t, high, best_lower, &scb)
            && lb > best_lower
            && lb <= high + 1
        {
            best = Some((lb, step));
        }
    }
    best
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

/// A packed restriction keeps the banned axis unchanged. Its partner can
/// be shorter if the quotient proof starts with a checked projection.
pub(crate) fn can_revisit(t: &TensorF2, cap: usize, axis: usize) -> bool {
    let Some(&n) = t.dims.get(axis) else {
        return false;
    };
    cap > 0
        && cap < t.bits.len()
        && (2..16).contains(&n)
        && t.dims.iter().enumerate().any(|(i, &m)| {
            let partner = m.min(16 - n);
            i != axis && n * partner > cap && (n - 1) * partner > cap - 1
        })
}

pub(crate) type Projection = (u8, Vec<u32>);
pub(crate) type Ban = (u8, u32, Option<Projection>);

/// A successful partition still needs the exact quotient proofs from the DAG.
/// Keep this distinct from a Step so an unresolved ban cannot be certified.
pub(crate) struct Restriction {
    swap: usize,
    projection: Option<Projection>,
    directions: Vec<(u8, u32)>,
    trace: Vec<u8>,
}

impl Restriction {
    pub(crate) fn prove(
        self,
        mut premise: impl FnMut(u8, u32) -> anyhow::Result<Step>,
    ) -> anyhow::Result<Step> {
        let wrap = |p| {
            if self.swap == 2 {
                p
            } else {
                Step::Swap(self.swap as u8, Box::new(p))
            }
        };
        let mut order = [0, 1, 2];
        order.swap(self.swap, 2);
        let mut proofs = Vec::with_capacity(self.directions.len());
        for (axis, x) in self.directions {
            let mut p = premise(axis, x)?;
            if let Some((j, map)) = &self.projection {
                let Step::Project(k, rows, child) = p else {
                    anyhow::bail!("missing quotient projection")
                };
                anyhow::ensure!(
                    *j == k && axis != k && *map == rows,
                    "quotient projection mismatch"
                );
                p = *child;
            }
            proofs.push((order[axis as usize] as u8, x, wrap(p)));
        }
        let p = wrap(Step::Restricted(proofs, self.trace));
        Ok(match self.projection {
            Some((j, map)) => Step::Project(j, map, Box::new(p)),
            None => p,
        })
    }
}

/// The class checker works on axes 0 and 1. Each unordered pair is
/// reachable by one involution. A swap commutes with the quotient when
/// the direction retains its bits and the axis index follows the swap.
fn revisit_pairs(
    node: &NodeState,
    budget: &Budget,
    bans: &[(u8, u32)],
) -> RuleOutcome<Restriction> {
    for swap in [2, 0, 1] {
        if budget.expired() {
            break;
        }
        let mut order = [0, 1, 2];
        order.swap(swap, 2);
        let [a, b, c] = order.map(|i| node.tensor.dims[i]);
        if a + b > 16 || a * b <= node.cap {
            continue;
        }
        let mut deny = [vec![], vec![]];
        for &(axis, x) in bans {
            let dest = order[axis as usize];
            if dest < 2 {
                deny[dest].push(x);
            }
        }
        if deny.iter().all(Vec::is_empty) {
            continue;
        }
        // Fewer than half the directions removed leaves a spanning set
        // on each factor. Its outer products still span the whole ambient
        // space, so the five-generator trace cannot handle a larger gap.
        if node.cap > c + 5 && deny[0].len() < 1 << (a - 1) && deny[1].len() < 1 << (b - 1) {
            continue;
        }
        let rotated;
        let local = if swap == 2 {
            node
        } else {
            rotated = NodeState::new(node.tensor.permute(order), node.cap);
            &rotated
        };
        let result = measured(
            budget,
            RuleId::RestrictedRQ,
            || labels_2a::decide_in(local, budget, &deny),
            |p| matches!(p, Excluded(_)),
        );
        match result {
            Excluded(trace) => {
                return Excluded(Restriction {
                    swap,
                    projection: None,
                    directions: bans
                        .iter()
                        .copied()
                        .filter(|&(axis, _)| order[axis as usize] < 2)
                        .collect(),
                    trace,
                });
            }
            Model(mut terms) => {
                for term in &mut terms {
                    term.swap(swap, 2);
                }
                if terms.len() <= node.cap && node.tensor.verified(&terms) {
                    return Model(terms);
                }
            }
            Open => {}
        }
    }
    Open
}

/// Replay the exclusion-dependent part of the local fixpoint. Each ban
/// describes a proved child direction in this node's quotient coordinates.
pub(crate) fn revisit(
    node: &NodeState,
    budget: &Budget,
    events: EventMask,
    bans: &[Ban],
) -> RuleOutcome<Restriction> {
    if !events.has(EventMask::EXCLUSION_ADDED)
        || bans.is_empty()
        || node.cap == 0
        || budget.skips(RuleId::RestrictedRQ)
        || budget.expired()
    {
        return Open;
    }
    let raw: Vec<_> = bans
        .iter()
        .filter_map(|(a, x, _)| {
            node.tensor
                .dims
                .get(*a as usize)
                .filter(|&&n| n > 1 && valid(*x, n))
                .map(|_| (*a, *x))
        })
        .collect();
    let result = revisit_pairs(node, budget, &raw);
    if !matches!(result, Open) || budget.expired() {
        return result;
    }
    // P_j Q_i = Q_i P_j for distinct modes. Hoist only the *identical*
    // leading map from each collected premise. A ban on an unprojected
    // quotient alone would imply nothing about a projected quotient.
    let mut groups = std::collections::BTreeMap::<(u8, &[u32]), Vec<(u8, u32)>>::new();
    for (axis, x, projection) in bans {
        if let Some((j, map)) = projection
            && j != axis
            && let Some(&n) = node.tensor.dims.get(*axis as usize)
            && n > 1
            && valid(*x, n)
            && n + map.len() <= 16
        {
            groups.entry((*j, map)).or_default().push((*axis, *x));
        }
    }
    for ((j, map), group) in groups {
        if budget.expired() {
            return Open;
        }
        let Some(&n) = node.tensor.dims.get(j as usize) else {
            continue;
        };
        if map.is_empty()
            || map.len() >= n
            || map.iter().any(|&v| !valid(v, n))
            || rank(map.iter().copied()) != map.len()
        {
            continue;
        }
        let t = node.tensor.map(j as usize, map);
        if node.cap >= t.bits.len() {
            continue;
        }
        let projected = NodeState::new(t, node.cap);
        // Projection only gives the implication needed for a lower bound.
        // A projected SAT model must never become a parent witness.
        if let Excluded(mut plan) = revisit_pairs(&projected, budget, &group) {
            plan.projection = Some((j, map.to_vec()));
            return Excluded(plan);
        }
    }
    Open
}

#[cfg(test)]
mod tests {
    use super::*;

    fn replay(node: &NodeState, bans: &[(u8, u32, Step)]) -> Step {
        let budget = Budget::new(100_000, Duration::from_secs(5));
        for (axis, x, proof) in bans {
            let q = node.tensor.quotient(*axis as usize, *x);
            sudriter_cert::verify(&q, node.cap - 1, proof).unwrap();
        }
        let summaries: Vec<_> = bans
            .iter()
            .map(|(a, x, p)| {
                (
                    *a,
                    *x,
                    match p {
                        Step::Project(j, map, _) => Some((*j, map.clone())),
                        _ => None,
                    },
                )
            })
            .collect();
        assert!(matches!(
            revisit(node, &budget, EventMask::ROOT, &summaries),
            Open
        ));
        let Excluded(plan) = revisit(node, &budget, EventMask::EXCLUSION_ADDED, &summaries) else {
            panic!("missing restriction proof")
        };
        let p = plan
            .prove(|a, x| {
                Ok(bans
                    .iter()
                    .find(|&&(axis, v, _)| axis == a && x == v)
                    .unwrap()
                    .2
                    .clone())
            })
            .unwrap();
        let (bytes, _) = sudriter_cert::encode(&node.tensor, node.cap, &p).unwrap();
        sudriter_cert::verify_bytes(&node.tensor, node.cap, &bytes).unwrap();
        p
    }

    #[test]
    fn each_mode_replays_exclusions_in_the_original_basis() {
        let mut t = TensorF2::zero([2; 3]);
        for term in [[1, 1, 2], [1, 2, 1], [2, 1, 1]] {
            t.add(term);
        }
        let node = NodeState::new(t, 2);
        for a in 0..3 {
            assert!(can_revisit(&node.tensor, 2, a));
            let proof = Step::Flat(u8::from(a == 0));
            let bans = [(a as u8, 2, proof.clone()), (a as u8, 3, proof)];
            assert_eq!(replay(&node, &bans).name(), "RQ");
        }
    }

    #[test]
    fn a_wide_revisit_hoists_only_a_commuting_projection() {
        // No pair fits the original packed table. Projecting the second
        // mode leaves the third-mode quotient direction unchanged.
        let mut t = TensorF2::zero([9; 3]);
        for term in [[1, 1, 1], [2, 2, 1], [4, 4, 2]] {
            t.add(term);
        }
        let node = NodeState::new(t, 2);
        assert!(!fits(&node));
        assert!(can_revisit(&node.tensor, 2, 2));
        let premise = Step::Project(1, vec![1, 2, 4], Box::new(Step::Flat(0)));
        let mut p = replay(&node, &[(2, 2, premise)]);
        let Step::Project(1, _, outer) = &mut p else {
            panic!("missing projection")
        };
        let Step::Swap(0, inner) = outer.as_mut() else {
            panic!("missing parent swap")
        };
        let Step::Restricted(xs, _) = inner.as_mut() else {
            panic!("missing restrictions")
        };
        assert_eq!((xs[0].0, xs[0].1), (0, 2));
        // Without the inverse swap the first axis has rank one, so
        // Flat(0) cannot certify the quotient at cap one.
        assert!(matches!(xs[0].2, Step::Swap(0, _)));
        xs[0].2 = Step::Flat(0);
        assert!(sudriter_cert::verify(&node.tensor, node.cap, &p).is_err());
        let same = Some((2, vec![1]));
        let budget = Budget::new(100_000, Duration::from_secs(5));
        assert!(matches!(
            revisit(&node, &budget, EventMask::EXCLUSION_ADDED, &[(2, 2, same)]),
            Open
        ));
    }

    #[test]
    fn probe_root_lower_certifies_mm235_and_mm225_with_valid_sdt() {
        for (dims, high, expected_min) in [([2, 3, 5], 29, 23), ([2, 2, 5], 19, 18)] {
            let t = generate::mm(dims[0], dims[1], dims[2]).unwrap();
            let low = *t.ranks().iter().max().unwrap();
            let b = Budget::new(500_000, Duration::from_secs(5));
            let started = Instant::now();
            let (lower, step) =
                probe_root_lower(&t, low, high, &b).expect("expected certified lower bound");
            assert!(
                lower >= expected_min,
                "MM {dims:?}: expected lower >= {expected_min}, got {lower}"
            );
            assert!(
                started.elapsed() < Duration::from_secs(4),
                "MM {dims:?}: probe_root_lower took {:?}",
                started.elapsed()
            );
            let (bytes, _) = sudriter_cert::encode(&t, lower - 1, &step).unwrap();
            sudriter_cert::verify_bytes(&t, lower - 1, &bytes).unwrap();
            // Sanity: the certificate does not falsely prove lower + 1 when lower == expected_min.
            if lower == expected_min {
                assert!(sudriter_cert::verify(&t, lower, &step).is_err());
            }
        }
    }
}
