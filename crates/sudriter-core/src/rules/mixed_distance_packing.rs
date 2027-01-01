use super::*;

pub struct MixedDistancePacking;

impl Rule for MixedDistancePacking {
    fn id(&self) -> RuleId {
        RuleId::MixedDistancePacking
    }

    fn probe(&self, s: &NodeState, events: EventMask) -> Applicability {
        app(events.has(EventMask::ROOT)
            && (0..3).any(|axis| coding::eligible(s.tensor(), s.cap(), axis, false)))
    }

    fn apply(&self, state: &mut NodeState, budget: Budget) -> RuleOutcome {
        coding::search(state, &budget, false)
    }
}
