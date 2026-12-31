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
    for rule in [
        &concision::Concision as &dyn Rule,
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
    ] {
        if rule.id() == RuleId::Labels2A
            && fits(s)
            && s.cap == s.tensor.dims[2] + 4
            && s.ranks()[2] == s.tensor.dims[2]
        {
            // The four-generator partition already spent its budget here.
            continue;
        }
        let result = dispatch(rule, s, EventMask::ROOT, b);
        if !matches!(result, Open) {
            return result;
        }
    }
    Open
}

/// Large modes retain flattening and contraction capacity. Never pass a
/// truncated word to a small-mode proof rule.
pub fn solve_wide(t: &wide::Tensor, cap: usize, b: &Budget) -> Option<Step> {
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
