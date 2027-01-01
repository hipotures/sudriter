//! Two-pass pricing for binary contraction codes. Replay takes only
//! the orientation from the proof. All price and rank data are local.
use crate::{TensorF2, rank};
use anyhow::{Result, ensure};
pub(crate) mod actions;
pub(crate) mod dual;
pub(crate) mod geometry;
pub(crate) mod prices;

pub(crate) struct Census {
    pub(crate) masks: [Vec<u32>; 7],
    pub(crate) min: usize,
}

pub(crate) fn census(t: &TensorF2, d: usize, stop: &dyn Fn() -> bool) -> Option<Census> {
    let n = t.dims[2];
    let units: Vec<_> = (0..n).map(|i| t.contraction(2, 1 << i)).collect();
    let mut m = vec![0; t.dims[0]];
    let mut c = Census {
        masks: Default::default(),
        min: usize::MAX,
    };
    for i in 1u32..1 << n {
        if i.is_multiple_of(256) && stop() {
            return None;
        }
        for (x, y) in m.iter_mut().zip(&units[i.trailing_zeros() as usize]) {
            *x ^= y
        }
        let k = rank(m.iter().copied());
        if k < d {
            return None;
        }
        c.min = c.min.min(k);
        if k <= 6 {
            c.masks[k].push(i ^ (i >> 1))
        }
    }
    Some(c)
}

pub fn eligible(t: &TensorF2, a: usize, r: usize) -> bool {
    if a >= 3 || !(6..=31).contains(&r) || r >= t.bits.len() {
        return false;
    }
    let n = t.dims[a];
    let x = t.dims[(a + 1) % 3];
    let y = t.dims[(a + 2) % 3];
    (1..=16).contains(&n) && r > n && x.min(y) >= 4 && x + y <= 21 && dual::excludes(n, r, 0, 0)
}

fn check(t: &TensorF2, r: usize, stop: &dyn Fn() -> bool) -> Option<bool> {
    let n = t.dims[2];
    let c = census(t, 4, stop)?;
    let hs = &c.masks[4];
    // This branch deals only with rank-four slack and tight sixes.
    // Rank-five contractions have to be accounted for separately.
    if !c.masks[5].is_empty() {
        return None;
    }
    let mut x = 2 * hs.len();
    let mut y = x;
    if !hs.is_empty() && !dual::excludes(n, r, x, y) {
        let (left, low) = geometry::side(t, 0, r, hs, true, stop)?;
        let (right, _) = geometry::side(t, 1, r, hs, false, stop)?;
        x = left + right;
        y = low + right;
    }
    if !dual::excludes(n, r, x, y) {
        return Some(false);
    }
    if dual::excludes(n, r, x, y + c.masks[6].len()) {
        return Some(true);
    }
    let g = actions::verified(t, stop);
    let tight = prices::tight(t, &c.masks[6], 6, r, &g, stop)?;
    Some(dual::excludes(n, r, x, y + tight))
}

pub fn excludes(t: &TensorF2, a: usize, r: usize, stop: &dyn Fn() -> bool) -> bool {
    if !eligible(t, a, r) || stop() {
        return false;
    }
    let oriented = t.permute([[1, 2, 0], [0, 2, 1], [0, 1, 2]][a]);
    check(&oriented, r, stop) == Some(true)
}

pub(crate) fn verify(t: &TensorF2, a: usize, r: usize) -> Result<()> {
    ensure!(excludes(t, a, r, &|| false), "higher rank pricing");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Step, verify};

    fn pencil(k: usize) -> TensorF2 {
        let mut t = TensorF2::zero([k, 2 * k, 2]);
        for i in 0..k {
            t.add([1 << i, 1 << i, 1]);
            t.add([1 << i, 1 << (i + k), 2]);
        }
        t
    }

    #[test]
    fn rejects_missing_distance_and_rank_five_slack() {
        let mut bad = pencil(6);
        for i in 3..6 {
            bad.add([1 << i, 1 << i, 1]);
        }
        assert!(census(&bad, 4, &|| false).is_none());
        let five = pencil(5);
        assert!(census(&five, 4, &|| false).unwrap().masks[5].len() == 3);
        assert!(check(&five, 6, &|| false).is_none());
    }

    #[test]
    fn zero_contraction_and_cancelled_work_are_inconclusive() {
        let t = pencil(6);
        let mut missing = t.clone();
        missing.dims[2] += 1;
        assert!(census(&missing, 4, &|| false).is_none());
        assert!(!excludes(&t, 2, 6, &|| true));
        assert!(prices::tight(&t, &[1, 2, 3], 6, 6, &[], &|| true).is_none());
        for a in [3, u8::MAX] {
            assert!(verify(&t, 6, &Step::HigherRankPricing(a)).is_err())
        }
        for r in [0, 1, 2, 5, 32, usize::MAX] {
            assert!(!eligible(&t, 2, r))
        }
    }

    #[test]
    fn transform_and_strict_boundary() {
        assert!(dual::excludes(16, 26, 26, 272));
        assert!(!dual::excludes(16, 26, 26, 300));
        assert!(dual::excludes(16, 27, 0, 0));
        assert!(!dual::excludes(16, 27, 26, 272));
        assert!(!dual::excludes(30, 30, 0, 0));
    }
}
