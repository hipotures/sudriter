//! Candidate search for the two axis-only SDT leaves. This scan is private
//! to the new rules. Replay always reconstructs the spectrum from the tensor.
use super::*;
#[path = "priced.rs"]
pub(super) mod priced;
use sudriter_cert::{
    MAX_PAIR_PACKING_MASKS,
    coding::{Census, possible},
};

pub(super) fn eligible(t: &TensorF2, r: usize, axis: usize, puncture: bool) -> bool {
    let n = t.dims[axis];
    let d = t.dims[(axis + 1) % 3].min(t.dims[(axis + 2) % 3]);
    r < t.bits.len() && d >= (if puncture { 4 } else { 2 }) && possible(n, r, puncture)
}

fn scan(t: &TensorF2, axis: usize, min: usize, b: &Budget) -> Option<Census> {
    let n = t.dims[axis];
    let units: Vec<_> = (0..n).map(|k| t.contraction(axis, 1 << k)).collect();
    let mut rows = vec![0; units.first()?.len()];
    let mut c = Census::default();
    for i in 1u32..1 << n {
        if i.is_multiple_of(256) && b.expired() {
            return None;
        }
        for (row, x) in rows.iter_mut().zip(&units[i.trailing_zeros() as usize]) {
            *row ^= x
        }
        let h = i ^ (i >> 1);
        match rank(rows.iter().copied()) {
            d if d < min => return None,
            2 => c.two.push(h),
            3 => c.three.push(h),
            4 if c.four.len() == MAX_PAIR_PACKING_MASKS => return None,
            4 => c.four.push(h),
            5 => c.five += 1,
            _ => {}
        }
    }
    Some(c)
}

pub(super) fn search(s: &NodeState, b: &Budget, puncture: bool) -> RuleOutcome {
    for axis in 0..3 {
        if b.expired() {
            break;
        }
        if !eligible(&s.tensor, s.cap, axis, puncture) {
            continue;
        }
        let Some(c) = scan(&s.tensor, axis, if puncture { 4 } else { 2 }, b) else {
            continue;
        };
        if c.excludes(&s.tensor, axis, s.cap, puncture) {
            let leaf = if puncture {
                Step::PuncturedCode(axis as u8)
            } else {
                Step::MixedDistancePacking(axis as u8)
            };
            debug_assert!(sudriter_cert::verify(&s.tensor, s.cap, &leaf).is_ok());
            return RuleOutcome::Excluded(leaf);
        }
    }
    RuleOutcome::Open
}
