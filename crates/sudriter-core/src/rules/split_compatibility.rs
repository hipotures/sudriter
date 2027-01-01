use super::*;
use sudriter_cert::split_compatibility;

pub struct SplitCompatibility;

impl Rule for SplitCompatibility {
    fn id(&self) -> RuleId {
        RuleId::SplitCompatibility
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT)
            && (0..3).any(|a| split_compatibility::eligible(s.tensor(), a, s.cap())))
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in [2, 0, 1] {
            if split_compatibility::excludes(s.tensor(), a, s.cap(), &|| b.expired()) {
                let proof = Step::SplitCompatibility(a as u8);
                debug_assert!(sudriter_cert::verify(s.tensor(), s.cap(), &proof).is_ok());
                return Excluded(proof);
            }
        }
        Open
    }
}
