use super::*;

pub struct PuncturedCode;

impl Rule for PuncturedCode {
    fn id(&self) -> RuleId {
        RuleId::PuncturedCode
    }

    fn probe(&self, s: &NodeState, events: EventMask) -> Applicability {
        app(events.has(EventMask::ROOT)
            && (0..3).any(|axis| coding::eligible(s.tensor(), s.cap(), axis, true)))
    }

    fn apply(&self, state: &mut NodeState, budget: Budget) -> RuleOutcome {
        coding::search(state, &budget, true)
    }
}
