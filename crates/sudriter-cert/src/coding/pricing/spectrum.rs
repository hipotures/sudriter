//! SDT 22. Tighten the short-word count separately at each possible W2.
//! Round zero uses the incidence bound. Positive rounds select integer prices.
use super::{Profile, ROUNDS, floor};
use crate::TensorF2;
use crate::coding::{LowSpace, threshold_cap, votes};
use anyhow::{Result, ensure};
use std::collections::HashSet;

struct FourSpace<'a> {
    masks: &'a [u32],
    active: usize,
    twos: usize,
}

impl<'a> FourSpace<'a> {
    fn new(g: &'a LowSpace, two: &[u32]) -> Option<Self> {
        // low_spaces has already proved closure and computed the joint
        // supports. Fifteen nonzero vectors give dimension four.
        if g.masks.len() != 15 || g.active < 7 {
            return None;
        }
        Some(Self {
            masks: &g.masks,
            active: g.active,
            twos: g
                .masks
                .iter()
                .filter(|h| two.binary_search(h).is_ok())
                .count(),
        })
    }
    fn gain(&self, n2: usize, w: usize) -> usize {
        if self.active >= 9 && self.twos == 0 {
            5
        } else if self.active >= 8 && self.twos + w > n2 {
            3
        } else {
            1
        }
    }
}

fn forced(groups: &[FourSpace<'_>], two: &[u32], w: usize) -> usize {
    let mut used = HashSet::new();
    let mut total = 0;
    for group in groups {
        // When W2=N2 every rank-two label is short. Other shared
        // labels could be heavy and must be charged at most once.
        let overlap = group
            .masks
            .iter()
            .filter(|h| used.contains(*h) && (w != two.len() || two.binary_search(h).is_err()))
            .count();
        let gain = group.gain(two.len(), w).saturating_sub(overlap);
        if gain > 0 {
            used.extend(group.masks.iter().copied());
            total += gain;
        }
    }
    total
}

impl Profile {
    fn spectrum_goal(&self) -> Option<usize> {
        let c = &self.census;
        let groups: Vec<_> = self
            .groups
            .iter()
            .filter_map(|s| FourSpace::new(s, &c.two))
            .collect();
        if groups.is_empty() {
            return None;
        }
        let ordinary = self.short();
        let mut base = 0;
        for w in 0..=self.two {
            let loss = forced(&groups, &c.two, w);
            let low = ordinary.min((c.two.len() + c.three.len()).checked_sub(loss)?);
            base = base.max(3 * low + (self.r - 3) * w);
        }
        // Do not repeat the preceding probe unless the spectrum improves
        // the worst case over the entire range of admissible counts.
        if base >= 3 * ordinary + (self.r - 3) * self.two {
            return None;
        }
        let goal = floor(self.t.dims[2], self.r).checked_sub(base)?.div_ceil(3);
        (goal > 0).then_some(goal)
    }

    fn incidence(&self, goal: usize) -> bool {
        let four = &self.census.four;
        four.len() < goal || threshold_cap(&self.t, self.r, votes(&self.t, four)) < goal
    }

    pub fn spectrum(&self, stop: &dyn Fn() -> bool) -> Option<u8> {
        let goal = self.spectrum_goal()?;
        if stop() {
            return None;
        }
        if self.incidence(goal) {
            return Some(0);
        }
        if goal <= self.r / 4 {
            return None;
        }
        self.price(goal, None, stop)
    }
}

pub(crate) fn verify(t: &TensorF2, axis: usize, r: usize, round: u8) -> Result<()> {
    ensure!(round <= ROUNDS, "spectrum round");
    let p = Profile::replay(t, axis, r).ok_or_else(|| anyhow::anyhow!("spectrum census"))?;
    let goal = p
        .spectrum_goal()
        .ok_or_else(|| anyhow::anyhow!("spectrum margin"))?;
    if round == 0 {
        ensure!(p.incidence(goal), "insufficient spectrum incidence");
    } else {
        ensure!(
            goal <= p.census.four.len() && p.price(goal, Some(round), &|| false) == Some(round),
            "insufficient spectrum prices"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coding::low_spaces;

    #[test]
    fn fifteen_masks_must_actually_form_a_space() {
        let t = TensorF2::zero([4, 8, 5]);
        for missing in 1..16 {
            let masks: Vec<_> = (1..=16).filter(|&h| h != missing).collect();
            let groups = low_spaces(&t, &masks).unwrap();
            assert!(groups.iter().all(|s| s.masks.len() != 15));
        }
        let mut s = LowSpace {
            masks: (1..16).collect(),
            active: 6,
        };
        assert!(FourSpace::new(&s, &[]).is_none());
        s.active = 7;
        assert_eq!(FourSpace::new(&s, &[]).unwrap().gain(0, 0), 1);
        s.masks.pop();
        assert!(FourSpace::new(&s, &[]).is_none());
    }

    #[test]
    fn both_length_and_forced_word_are_necessary() {
        let mut s = LowSpace {
            masks: (1..16).collect(),
            active: 9,
        };
        assert_eq!(FourSpace::new(&s, &[]).unwrap().gain(0, 0), 5);
        assert_eq!(FourSpace::new(&s, &[1]).unwrap().gain(1, 0), 1);
        s.active = 8;
        assert_eq!(FourSpace::new(&s, &[]).unwrap().gain(0, 0), 1);
        let g = FourSpace::new(&s, &[1, 16]).unwrap();
        assert_eq!(g.gain(2, 1), 1);
        assert_eq!(g.gain(2, 2), 3);
        s.active = 7;
        assert_eq!(FourSpace::new(&s, &[1, 16]).unwrap().gain(2, 2), 1);
    }

    #[test]
    fn overlap_discount_only_drops_known_short_labels() {
        // Four-spaces sharing exactly the vector 1.
        let a = LowSpace {
            masks: (1..16).collect(),
            active: 8,
        };
        let b = LowSpace {
            masks: (1..16).map(|h| (h & 1) | ((h & 14) << 3)).collect(),
            active: 8,
        };
        let two = [1, 2, 16, 128];
        let groups = [
            FourSpace::new(&a, &two).unwrap(),
            FourSpace::new(&b, &two).unwrap(),
        ];
        assert_eq!(forced(&groups, &two, 3), 5);
        assert_eq!(forced(&groups, &two, 4), 6);
        let two = [2, 16];
        let groups = [
            FourSpace::new(&a, &two).unwrap(),
            FourSpace::new(&b, &two).unwrap(),
        ];
        assert_eq!(forced(&groups, &two, 2), 5);
        let repeated = [
            FourSpace::new(&a, &two).unwrap(),
            FourSpace::new(&a, &two).unwrap(),
        ];
        assert_eq!(forced(&repeated, &two, 2), 3);
    }
}
