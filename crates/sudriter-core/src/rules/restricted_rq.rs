use super::*;
pub struct RestrictedRQ;
impl Rule for RestrictedRQ {
    fn id(&self) -> RuleId {
        RuleId::RestrictedRQ
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && fits(s)
            && s.cap > 0
            && s.tensor.dims[0].max(s.tensor.dims[1]) <= 9)
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let mut bans = vec![];
        for a in 0..2 {
            let n = s.tensor.dims[a];
            if n <= 1 {
                continue;
            }
            for x in 1..1 << n {
                if b.expired() {
                    return Open;
                }
                let mut q = NodeState::new(s.tensor.quotient(a, x), s.cap - 1);
                if let Excluded(p) = leaf(&mut q, &b.limited(4096)) {
                    bans.push((a as u8, x, p));
                    if x <= 64 {
                        b.stats.masks[b.axes[a]].fetch_or(1 << (x - 1), Relaxed);
                    }
                }
            }
        }
        if bans.is_empty() {
            return Open;
        }
        // Restricted products need only extend to min(cap, dim span(allowed)).
        labels_2a::decide(s, &b, &bans, RuleId::RestrictedRQ)
    }
}
