use super::*;
pub struct Flag;
impl Rule for Flag {
    fn id(&self) -> RuleId {
        RuleId::Flag
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (2..=6).contains(&s.tensor.dims[0]))
    }
    fn apply(&self, s: &mut NodeState, budget: Budget) -> RuleOutcome {
        // The loss of B support is bounded by the kernel on the full
        // span of the A-C products. Its image has dimension at least v.
        let [_, b, c] = s.ranks();
        for x in 1..1 << s.tensor.dims[0] {
            if budget.expired() {
                break;
            }
            let q = s.tensor.quotient(0, x);
            let (u, v) = (q.support(1).len(), q.support(2).len());
            if b + v > s.cap + u || c + u > s.cap + v {
                return Excluded(Step::Flag(x));
            }
        }
        Open
    }
}
