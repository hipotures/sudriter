use super::*;

/// A saved root may have exhausted its original rule list. Retry only
/// the new leaves after the existing root checks have returned open.
pub(super) fn refresh(root: &Node, b: &Budget) -> Option<(Step, Recipe)> {
    let mut state = NodeState::new(root.tensor.clone(), root.cap);
    for rule in [
        &rules::punctured_code::PuncturedCode as &dyn Rule,
        &rules::mixed_distance_packing::MixedDistancePacking,
    ] {
        if let RuleOutcome::Excluded(p) = dispatch(rule, &mut state, EventMask::ROOT, b) {
            sudriter_cert::verify(&root.tensor, root.cap, &p).ok()?;
            let recipe = Recipe::local(&root.tensor, root.cap, &p)?;
            return Some((p, recipe));
        }
    }
    None
}
