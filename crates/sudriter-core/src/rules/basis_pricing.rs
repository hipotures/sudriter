use super::*;
use coding::priced;
use sudriter_cert::coding::pricing::Profile;

pub struct BasisPricing;

impl Rule for BasisPricing {
    fn id(&self) -> RuleId {
        RuleId::BasisPricing
    }

    fn probe(&self, s: &NodeState, events: EventMask) -> Applicability {
        app(priced::possible(s, events))
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        priced::search(s, &b, Profile::search, Step::BasisPricing)
    }
}
