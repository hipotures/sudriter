use super::*;
use sudriter_cert::higher;

pub struct HigherRankPricing;

impl Rule for HigherRankPricing {
    fn id(&self) -> RuleId {
        RuleId::HigherRankPricing
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (0..3).any(|a| higher::eligible(s.tensor(), a, s.cap())))
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in [2, 0, 1] {
            if higher::excludes(s.tensor(), a, s.cap(), &|| b.expired()) {
                let proof = Step::HigherRankPricing(a as u8);
                debug_assert!(sudriter_cert::verify(s.tensor(), s.cap(), &proof).is_ok());
                return Excluded(proof);
            }
        }
        Open
    }
}
