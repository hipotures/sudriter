use super::*;
/// Four quotient generators, with certified affine-class splits.
pub struct Q4;
impl Rule for Q4 {
    fn id(&self) -> RuleId {
        RuleId::Q4
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && fits(s) && s.cap == s.tensor.dims[2] + 4)
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        if s.ranks()[2] + 4 != s.cap {
            return Open;
        }
        labels_2a::decide(s, &b, &[], RuleId::Q4)
    }
}
