use super::*;
pub struct Weights1C;
impl Rule for Weights1C {
    fn id(&self) -> RuleId {
        RuleId::Weights1C
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        let c = s.tensor.dims[2];
        app(e.has(EventMask::ROOT)
            && fits(s)
            && s.cap >= c
            && s.cap - c <= 5
            && (1usize << (s.cap - c)) <= s.cap)
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        if !fits(s) {
            return Open;
        }
        s.classes(b.optimized, &[vec![], vec![]], |c| {
            if s.cap >= c.dim
                && s.cap - c.dim <= 5
                && c.initial.len + c.upper(0, (1 << (s.cap - c.dim)) - 1) < s.cap
            {
                Excluded(Step::Weight(c.initial.len as u8))
            } else {
                Open
            }
        })
    }
}
