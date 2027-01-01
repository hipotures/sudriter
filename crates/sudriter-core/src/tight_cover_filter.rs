//! A scheduling condition only. Failure cannot establish a rank bound.

/// See Sudriter.tightCoverRoom. One projection must fit both half dimensions.
pub fn shape_filter([a, b, _]: [usize; 3], cap: usize) -> Option<&'static str> {
    let r = cap as u128;
    let minimum = (r / 2 + 1).max((2 * r + 1) / 3);
    let room = (a / 2) as u128 * (b / 2) as u128;
    (minimum > room).then_some("TightCover needs max(⌊r/2⌋+1, ⌊(2r+1)/3⌋) ≤ ⌊a/2⌋⌊b/2⌋")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{rules, *};
    use std::{sync::atomic::Ordering::Relaxed, time::Duration};

    #[test]
    fn matches_both_strict_rank_conditions() {
        for a in 2..=8 {
            for b in 2..=8 {
                for r in 2..=a * b {
                    let possible = (1..=(a / 2) * (b / 2)).any(|k| 2 * k > r && 3 * k + 2 > 2 * r);
                    assert_eq!(shape_filter([a, b, 8], r).is_none(), possible);
                }
            }
        }
        assert!(shape_filter([4, 5, 6], usize::MAX).is_some());
    }

    #[test]
    fn dispatcher_filters_before_transport_and_preserves_equality() {
        let mut t = TensorF2::zero([4, 5, 6]);
        for i in 0..6 {
            t.add([1 << (i % 4), 1 << (i % 5), 1 << i]);
        }
        for (r, action, calls) in [
            (7, rules::RootAction::Filtered, 0),
            (6, rules::RootAction::Entered, 1),
        ] {
            let mut s = NodeState::new(t.clone(), r);
            let b = Budget::new(500_000, Duration::from_secs(5));
            let id = RuleId::TightCover;
            assert_eq!(
                rules::tight_cover::TightCover.probe(&s, EventMask::ROOT),
                Applicability::Run
            );
            assert!(!matches!(
                rules::solve(&mut s, &b),
                RuleOutcome::Excluded(_)
            ));
            let pass = b.stats.root_pass.get().unwrap();
            assert_eq!(
                pass.observations().find(|x| x.0 == id).unwrap().1,
                Some(action)
            );
            assert_eq!(b.stats.calls[id as usize].load(Relaxed), calls);
            assert_eq!(b.stats.wins[id as usize].load(Relaxed), 0);
        }
    }
}
