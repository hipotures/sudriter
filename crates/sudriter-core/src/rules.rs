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
pub mod capacity;
pub mod concision;
pub mod contraction;
pub mod cross;
pub mod labels_2a;
pub mod lift;
pub mod mixed_grid;
pub mod profile;
pub mod q4;
pub mod quotient;
pub mod restricted_rq;
pub mod span_cut;
pub mod tight;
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
    for rule in [
        &concision::Concision as &dyn Rule,
        &contraction::Contraction,
        &capacity::Capacity,
        &span_cut::SpanCut,
        &mixed_grid::MixedGrid,
        &weights_1c::Weights1C,
        &q4::Q4,
        &labels_2a::Labels2A,
        &quotient::Quotient,
        &restricted_rq::RestrictedRQ,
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
