use super::*;
use rayon::prelude::*;

/// A contraction of rank d requires at least d active summands. Thus the
/// binary activation words form a code of minimum distance at least d.
pub struct Packing;

fn first_room(n: usize) -> usize {
    (0..32)
        .find(|&m| (1u64 << m) >= (1u64 << n) * (m + 1) as u64)
        .unwrap()
}

fn distance(t: &TensorF2, axis: usize, b: &Budget) -> Option<usize> {
    let n = t.dims[axis];
    let unit: Vec<_> = (0..n).map(|i| t.contraction(axis, 1 << i)).collect();
    let masks = 1usize << n;
    let block = 1024;
    let scan = |part: usize| {
        let start = part * block;
        // Initialize at the first Gray word in this block. Only the
        // initial block contains the zero word, which has to be skipped.
        let mut rows = t.contraction(axis, (start ^ (start >> 1)) as u32);
        let mut d = if start == 0 {
            usize::MAX
        } else {
            rank(rows.iter().copied())
        };
        for i in start + 1..(start + block).min(masks) {
            if (i - 1).is_multiple_of(256) && b.expired() {
                return None;
            }
            for (row, delta) in rows.iter_mut().zip(&unit[i.trailing_zeros() as usize]) {
                *row ^= delta;
            }
            d = d.min(rank(rows.iter().copied()));
            if d < 3 {
                return None;
            }
        }
        Some(d)
    };
    if masks <= block {
        scan(0)
    } else {
        (0..masks / block)
            .into_par_iter()
            .map(scan)
            .try_reduce(|| usize::MAX, |a, b| Some(a.min(b)))
    }
}
impl Rule for Packing {
    fn id(&self) -> RuleId {
        RuleId::Packing
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        let d = s.tensor.dims;
        app(e.has(EventMask::ROOT)
            && (0..3).any(|a| d[a] <= 16 && d[(a + 1) % 3].min(d[(a + 2) % 3]) >= 3))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let mut best = s
            .capacity_hint
            .map_or(0, |v| v.0)
            .max(*s.ranks().iter().max().unwrap());
        for a in 0..3 {
            let n = s.tensor.dims[a];
            if n > 16 || s.ranks()[a] != n || b.expired() {
                continue;
            }
            let m = first_room(n);
            let max_d = s.tensor.dims[(a + 1) % 3].min(s.tensor.dims[(a + 2) % 3]);
            if max_d < 3 || m + max_d - 3 <= best.min(s.cap) {
                continue;
            }
            let Some(d) = distance(&s.tensor, a, &b) else {
                continue;
            };
            let k = d - 3;
            let bound = m + k;
            if bound > s.cap {
                return Excluded(Step::Packing(a as u8, k.min(s.cap) as u8));
            }
            if bound > best {
                best = bound;
                s.packing_hint = Some((bound, a, k as u8));
            }
        }
        Open
    }
}
impl NodeState {
    pub fn checked_root_lower(&self) -> Option<usize> {
        if let Some((lower, a, k)) = self.packing_hint
            && lower > self.capacity_hint.map_or(0, |v| v.0)
            && sudriter_cert::verify(&self.tensor, lower - 1, &Step::Packing(a as u8, k)).is_ok()
        {
            return Some(lower);
        }
        self.checked_capacity_lower()
    }
}
/// Reconstruct the smallest puncture count needed for a saved lower bound.
pub fn recheck(t: &TensorF2, lower: usize) -> bool {
    lower > 0
        && t.dims.iter().enumerate().any(|(axis, &n)| {
            if n > 16 {
                return false;
            }
            let k = lower.saturating_sub(first_room(n));
            k <= 29
                && sudriter_cert::verify(t, lower - 1, &Step::Packing(axis as u8, k as u8)).is_ok()
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn full_size_random_input_yields_a_checked_partial_bound() {
        let mut t = TensorF2::zero([10, 10, 16]);
        let mut seed = 0x519048991acea1u64;
        for x in &mut t.bits {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            *x = seed as u32 & 0xffff;
        }
        let mut s = NodeState::new(t.clone(), 32);
        let b = Budget::new(500_000, Duration::from_secs(8));
        assert!(matches!(crate::rules::solve(&mut s, &b), Open));
        assert_eq!(b.stats.calls[RuleId::Packing as usize].load(Relaxed), 1);
        let lower = s.checked_root_lower().unwrap();
        assert_eq!(lower, 24);
        let (bound, axis, k) = s.packing_hint.unwrap();
        assert_eq!((bound, axis), (lower, 2));
        assert!(recheck(&t, lower));
        let mut node = NodeState::new(t.clone(), lower - 1);
        let Excluded(step) = crate::rules::solve(&mut node, &b) else {
            panic!("missing exclusion")
        };
        assert_eq!(step, Step::Packing(2, k));
        let (bytes, _) = sudriter_cert::encode(&t, lower - 1, &step).unwrap();
        sudriter_cert::verify_bytes(&t, lower - 1, &bytes).unwrap();
        println!(
            "Random 10 by 10 by 16, capacity {:?}, packing {lower}, proof {} bytes",
            s.capacity_hint,
            bytes.len()
        );
    }
    #[test]
    fn puncturing_is_checked_on_every_mask() {
        // Two independent 4 by 4 slices, each nonzero sum invertible.
        let mut t = TensorF2::zero([2, 4, 4]);
        t.bits = vec![1, 2, 4, 8, 2, 3, 8, 12];
        let b = Budget::new(1_000, Duration::from_secs(1));
        let p = Packing.apply(&mut NodeState::new(t.clone(), 5), b.clone());
        let Excluded(step) = p else {
            panic!("missing packing proof")
        };
        assert_eq!(step, Step::Packing(0, 1));
        let (bytes, _) = sudriter_cert::encode(&t, 5, &step).unwrap();
        sudriter_cert::verify_bytes(&t, 5, &bytes).unwrap();
        assert!(sudriter_cert::verify(&t, 5, &Step::Packing(0, 0)).is_err());
        assert!(sudriter_cert::verify(&t, 5, &Step::Packing(0, 2)).is_err());
        let mut state = NodeState::new(t.clone(), 6);
        assert!(matches!(Packing.apply(&mut state, b), Open));
        assert_eq!(state.checked_root_lower(), Some(6));
        assert!(recheck(&t, 6));
        assert!(!recheck(&t, 7));
        t.bits[0] = 0;
        assert!(sudriter_cert::verify(&t, 5, &step).is_err());
    }
}
