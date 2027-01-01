use super::*;
use coding::priced;
use sudriter_cert::coding::pricing::Profile;

pub struct SubcodeSpectrum;

impl Rule for SubcodeSpectrum {
    fn id(&self) -> RuleId {
        RuleId::SubcodeSpectrum
    }

    fn probe(&self, s: &NodeState, events: EventMask) -> Applicability {
        app(priced::possible(s, events))
    }

    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        priced::search(s, &b, Profile::spectrum, Step::SubcodeSpectrum)
    }
}
