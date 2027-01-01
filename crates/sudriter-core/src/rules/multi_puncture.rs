use super::*;
use sudriter_cert::multi;

pub struct MultiPuncture;

impl Rule for MultiPuncture {
    fn id(&self) -> RuleId {
        RuleId::MultiPuncture
    }

    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (0..3).any(|a| multi::eligible(s.tensor(), a, s.cap())))
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in [2, 0, 1] {
            if multi::excludes(s.tensor(), a, s.cap(), &|| b.expired()) {
                let proof = Step::MultiPuncture(a as u8);
                debug_assert!(sudriter_cert::verify(s.tensor(), s.cap(), &proof).is_ok());
                return Excluded(proof);
            }
        }
        Open
    }
}
