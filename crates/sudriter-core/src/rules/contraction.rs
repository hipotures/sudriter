use super::*;
pub struct Contraction;
impl Rule for Contraction {
    fn id(&self) -> RuleId {
        RuleId::Contraction
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && s.tensor.dims.iter().filter(|&&d| d > s.cap).count() >= 2)
    }
    fn apply(&self, s: &mut NodeState, _: Budget) -> RuleOutcome {
        for a in 0..3 {
            for i in 0..s.tensor.dims[a] {
                if rank(s.tensor.contraction(a, 1 << i)) > s.cap {
                    return Excluded(Step::Contract(a as u8, 1 << i));
                }
            }
        }
        Open
    }
}
