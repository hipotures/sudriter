use super::*;
pub struct Quotient;
impl Rule for Quotient {
    fn id(&self) -> RuleId {
        RuleId::Quotient
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && s.cap > 0
            && s.tensor.dims[..2].iter().any(|n| (2..=9).contains(n)))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in 0..2 {
            let n = s.tensor.dims[a];
            if !(2..=9).contains(&n) {
                continue;
            }
            let h = 1 << (n - 1);
            if rank(s.tensor.contraction(a, h)) == 0 {
                continue;
            }
            let mut proofs = vec![];
            for x in directions(n, h) {
                if b.expired() {
                    return Open;
                }
                let mut q = NodeState::new(s.tensor.quotient(a, x), s.cap - 1);
                let Excluded(p) = leaf(&mut q, &b.limited(8192)) else {
                    break;
                };
                proofs.push(p);
            }
            if proofs.len() == 1 << (n - 1) {
                return Excluded(Step::Cover(a as u8, h, proofs));
            }
        }
        Open
    }
}
