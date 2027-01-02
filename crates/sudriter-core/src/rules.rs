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

const ROOTS: [&dyn Rule; 29] = [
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
    &punctured_code::PuncturedCode,
    &mixed_distance_packing::MixedDistancePacking,
    &basis_pricing::BasisPricing,
    &subcode_spectrum::SubcodeSpectrum,
    &higher_rank_pricing::HigherRankPricing,
    &triple_packing::TriplePacking,
    &multi_puncture::MultiPuncture,
    &split_compatibility::SplitCompatibility,
    &inverse_triple::InverseTriple,
    &factor_rank_coverage::FactorRankCoverage,
    &koszul_packing::KoszulPacking,
    &disjoint_support::DisjointSupport,
    &weight_distribution::WeightDistribution,
    &integer_cuts::IntegerCuts,
    &shared_products::SharedProducts,
    &orbit_transport::OrbitTransport,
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
        if packing_done && rule.id() == RuleId::Packing {
            continue;
        }
        if packing_done && rule.id() == RuleId::BasisPricing {
            continue;
        }
        if packing_done && rule.id() == RuleId::SubcodeSpectrum {
            continue;
        }
        if packing_done && rule.id() == RuleId::HigherRankPricing {
            continue;
        }
        if packing_done && rule.id() == RuleId::TriplePacking {
            continue;
        }
        if packing_done && rule.id() == RuleId::MultiPuncture {
            continue;
        }
        if packing_done && rule.id() == RuleId::SplitCompatibility {
            continue;
        }
        if packing_done && rule.id() == RuleId::InverseTriple {
            continue;
        }
        if packing_done && rule.id() == RuleId::FactorRankCoverage {
            continue;
        }
        if packing_done && rule.id() == RuleId::KoszulPacking {
            continue;
        }
        if packing_done && rule.id() == RuleId::DisjointSupport {
            continue;
        }
        if packing_done && rule.id() == RuleId::WeightDistribution {
            continue;
        }
        if packing_done && rule.id() == RuleId::IntegerCuts {
            continue;
        }
        if packing_done && rule.id() == RuleId::OrbitTransport {
            continue;
        }
        // The root scan tries both coding leaves after Packing on every open child.
        if packing_done
            && matches!(rule.id(), RuleId::PuncturedCode | RuleId::MixedDistancePacking)
        {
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
        if rule.probe_with_budget(s, EventMask::ROOT, b) == Applicability::Skip {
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
}
