use super::*;
use rayon::prelude::*;
use sudriter_cert::MAX_PAIR_PACKING_MASKS;
use sudriter_cert::coding::{Census, possible};

/// A contraction of rank d requires at least d active summands. Thus the
/// binary activation words form a code of minimum distance at least d.
pub struct Packing;

fn first_room(n: usize) -> usize {
    (0..32)
        .find(|&m| (1u64 << m) >= (1u64 << n) * (m + 1) as u64)
        .unwrap()
}

struct Spectrum {
    distance: usize,
    counts: Census,
}

impl Spectrum {
    fn empty() -> Self {
        Self {
            distance: usize::MAX,
            counts: Census::default(),
        }
    }

    fn merge(mut self, other: Self) -> Self {
        self.distance = self.distance.min(other.distance);
        self.counts.two.extend(other.counts.two);
        self.counts.three.extend(other.counts.three);
        self.counts.five += other.counts.five;
        // Keep one overflow sentinel. A truncated spectrum is never evidence.
        let room = MAX_PAIR_PACKING_MASKS + 1 - self.counts.four.len();
        self.counts
            .four
            .extend(other.counts.four.into_iter().take(room));
        self
    }
}

fn spectrum(t: &TensorF2, axis: usize, b: &Budget, count_low: bool) -> Option<Spectrum> {
    let n = t.dims[axis];
    let unit: Vec<_> = (0..n).map(|i| t.contraction(axis, 1 << i)).collect();
    let masks = 1usize << n;
    let block = 1024;
    let scan = |part: usize| {
        let start = part * block;
        let mut rows = t.contraction(axis, (start ^ (start >> 1)) as u32);
        let mut result = Spectrum::empty();
        for i in start..(start + block).min(masks) {
            if i.is_multiple_of(256) && b.expired() {
                return None;
            }
            if i == 0 {
                continue;
            }
            if i != start {
                for (row, delta) in rows.iter_mut().zip(&unit[i.trailing_zeros() as usize]) {
                    *row ^= delta;
                }
            }
            let d = rank(rows.iter().copied());
            if d < 2 || (d == 2 && !count_low) {
                return None;
            }
            result.distance = result.distance.min(d);
            if count_low {
                let h = (i ^ (i >> 1)) as u32;
                match d {
                    2 => result.counts.two.push(h),
                    3 => result.counts.three.push(h),
                    4 if result.counts.four.len() <= MAX_PAIR_PACKING_MASKS => {
                        result.counts.four.push(h)
                    }
                    5 => result.counts.five += 1,
                    _ => {}
                }
            }
        }
        Some(result)
    };
    if masks <= block {
        scan(0)
    } else if b.branch_stop.is_some() {
        // Outer work stealing already balances independent descendants.
        (0..masks / block).try_fold(Spectrum::empty(), |a, part| Some(a.merge(scan(part)?)))
    } else {
        (0..masks / block)
            .into_par_iter()
            .map(scan)
            .try_reduce(Spectrum::empty, |a, b| Some(a.merge(b)))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PackingKind {
    Puncture(u8),
    Pairs,
    PuncturedCode,
    MixedDistancePacking,
}
impl PackingKind {
    fn proof(self, axis: usize) -> Step {
        match self {
            Self::Puncture(k) => Step::Packing(axis as u8, k),
            Self::Pairs => Step::PairPacking(axis as u8),
            Self::PuncturedCode => Step::PuncturedCode(axis as u8),
            Self::MixedDistancePacking => Step::MixedDistancePacking(axis as u8),
        }
    }
}

// Build the 15 nonzero vectors using reduced pivots. The checker enumerates
// the two spans and sorts its own list of incidences independently.
fn support(rows: &[u32]) -> Option<[u32; 15]> {
    let mut pivots = [0; 32];
    for &row in rows {
        sudriter_cert::insert(&mut pivots, row);
    }
    let basis: Vec<_> = pivots.into_iter().filter(|&x| x != 0).collect();
    if basis.len() != 4 {
        return None;
    }
    Some(std::array::from_fn(|i| {
        ones(i as u32 + 1).fold(0, |v, j| v ^ basis[j])
    }))
}

fn joint_limit(t: &TensorF2, axis: usize, four: &[u32], b: &Budget) -> Option<usize> {
    if four.len() > MAX_PAIR_PACKING_MASKS {
        return None;
    }
    let mut counts = std::collections::HashMap::new();
    let mut largest = 0;
    for &h in four {
        if b.expired() {
            return None;
        }
        let rows = t.contraction(axis, h);
        let mut cols = [0u32; 32];
        for (i, &row) in rows.iter().enumerate() {
            for j in ones(row) {
                cols[j] |= 1 << i;
            }
        }
        let ys = support(&rows)?;
        for x in support(&cols)? {
            for y in ys {
                let votes = counts.entry((x, y)).or_insert(0usize);
                *votes += 1;
                largest = largest.max(*votes);
            }
        }
    }
    Some(largest)
}

// Each pair collision requires a weight-four activation word. Each such
// word explains three collisions and consumes four support incidences.
fn pair_excludes(n: usize, r: usize, j: usize) -> bool {
    if !(1..=16).contains(&n) || !(n..=31).contains(&r) {
        return false;
    }
    let q = 1u64 << (r - n);
    let r = r as u64;
    4 * (r * (r - 1) / 2 + r + 1) > 4 * q + 3 * r * j as u64
}

// A descendant needs a proof at this cap. Even a full-rank contraction
// and zero support incidences must be able to exclude it before scanning.
fn can_exclude(dims: [usize; 3], axis: usize, cap: usize) -> bool {
    let n = dims[axis];
    let d = dims[(axis + 1) % 3].min(dims[(axis + 2) % 3]);
    (d >= 2 && (possible(n, cap, true) || possible(n, cap, false)))
        || n <= 16
            && d >= 3
            && (first_room(n) + d - 3 > cap || (d >= 4 && pair_excludes(n, cap, 0)))
}

fn coding_leaf(t: &TensorF2, a: usize, r: usize, spec: &Spectrum) -> Option<PackingKind> {
    for (puncture, kind) in [
        (true, PackingKind::PuncturedCode),
        (false, PackingKind::MixedDistancePacking),
    ] {
        if spec.distance >= (if puncture { 4 } else { 2 })
            && spec.counts.excludes(t, a, r, puncture)
        {
            debug_assert!(sudriter_cert::verify(t, r, &kind.proof(a)).is_ok());
            return Some(kind);
        }
    }
    None
}
impl Rule for Packing {
    fn id(&self) -> RuleId {
        RuleId::Packing
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        let d = s.tensor.dims;
        app(e.has(EventMask::ROOT)
            && (0..3).any(|a| d[a] <= 16 && d[(a + 1) % 3].min(d[(a + 2) % 3]) >= 2))
    }
    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        app(self.probe(s, e) == Applicability::Run
            && (!b.frontier || (0..3).any(|a| can_exclude(s.tensor.dims, a, s.cap))))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let mut best = s
            .capacity_hint
            .map_or(0, |v| v.0)
            .max(*s.ranks().iter().max().unwrap());
        for a in 0..3 {
            let n = s.tensor.dims[a];
            if (b.frontier && !can_exclude(s.tensor.dims, a, s.cap))
                || n > 16
                || s.ranks()[a] != n
                || b.expired()
            {
                continue;
            }
            let m = first_room(n);
            let max_d = s.tensor.dims[(a + 1) % 3].min(s.tensor.dims[(a + 2) % 3]);
            // Only the original root publishes a partial lower bound.
            let start = if b.frontier { s.cap } else { best.min(s.cap) }.max(n);
            let candidates = start..=s.cap.min(31);
            let pairs = max_d >= 4 && candidates.clone().any(|r| pair_excludes(n, r, 0));
            let coding = max_d >= 2
                && candidates
                    .clone()
                    .any(|r| possible(n, r, false) || (max_d >= 4 && possible(n, r, true)));
            if !coding && (max_d < 3 || (!pairs && m + max_d - 3 <= best.min(s.cap))) {
                continue;
            }
            let Some(spec) = spectrum(&s.tensor, a, &b, pairs || coding) else {
                continue;
            };
            let k = spec.distance.saturating_sub(3);
            let bound = if spec.distance >= 3 { m + k } else { 0 };
            if bound > s.cap {
                return Excluded(Step::Packing(a as u8, k.min(s.cap) as u8));
            }
            if bound > best {
                best = bound;
                s.packing_hint = Some((bound, a, PackingKind::Puncture(k as u8)));
            }
            if pairs
                && spec.distance >= 4
                && let Some(j) = joint_limit(&s.tensor, a, &spec.counts.four, &b)
                && let Some(r) = candidates
                    .clone()
                    .rev()
                    .find(|&r| r >= best && pair_excludes(n, r, j))
            {
                if r == s.cap {
                    return Excluded(Step::PairPacking(a as u8));
                }
                best = r + 1;
                s.packing_hint = Some((best, a, PackingKind::Pairs));
            }
            // Only the original root can publish a partial bound. Descendants
            // use the same scan but only try their actual decision cap.
            if coding {
                for r in candidates.rev() {
                    if b.expired() || (r < best && r != s.cap) {
                        break;
                    }
                    if let Some(kind) = coding_leaf(&s.tensor, a, r, &spec) {
                        if r == s.cap {
                            return Excluded(kind.proof(a));
                        }
                        best = r + 1;
                        s.packing_hint = Some((best, a, kind));
                        break;
                    }
                }
            }
        }
        Open
    }
}
impl NodeState {
    pub fn checked_root_lower(&self) -> Option<usize> {
        if let Some((lower, a, kind)) = self.packing_hint
            && lower > self.capacity_hint.map_or(0, |v| v.0)
            && sudriter_cert::verify(&self.tensor, lower - 1, &kind.proof(a)).is_ok()
        {
            return Some(lower);
        }
        self.checked_capacity_lower()
    }
}
/// Replay all supported packing bounds on the original input.
pub fn recheck(t: &TensorF2, lower: usize) -> bool {
    lower > 0
        && t.dims.iter().enumerate().any(|(axis, &n)| {
            if n > 16 {
                return false;
            }
            let k = lower.saturating_sub(first_room(n));
            (k <= 29
                && sudriter_cert::verify(t, lower - 1, &Step::Packing(axis as u8, k as u8)).is_ok())
                || (pair_excludes(n, lower - 1, 0)
                    && sudriter_cert::verify(t, lower - 1, &Step::PairPacking(axis as u8)).is_ok())
                || [
                    PackingKind::PuncturedCode,
                    PackingKind::MixedDistancePacking,
                ]
                .into_iter()
                .any(|kind| sudriter_cert::verify(t, lower - 1, &kind.proof(axis)).is_ok())
        })
}

#[cfg(test)]
mod tests {
    #[test]
    fn coding_leaves_close_root_and_shallow_quotients() {
        let t = generate::ss(4).unwrap();
        let a = t.quotient(0, 2);
        for (tensor, r, expected) in [
            (t.clone(), 24, Step::PuncturedCode(2)),
            (t, 25, Step::PuncturedCode(2)),
            (a.clone(), 23, Step::MixedDistancePacking(2)),
            (a.quotient(1, 1), 22, Step::MixedDistancePacking(2)),
            (a.quotient(1, 2), 22, Step::MixedDistancePacking(2)),
        ] {
            let b = Budget::new(500_000, Duration::from_secs(8));
            let mut s = NodeState::new(tensor.clone(), r);
            let Excluded(p) = dispatch(&Packing, &mut s, EventMask::ROOT, &b) else {
                panic!("open {:?} cap {r}", tensor.dims)
            };
            assert_eq!(p, expected);
            let (bytes, _) = sudriter_cert::encode(&tensor, r, &p).unwrap();
            sudriter_cert::verify_bytes(&tensor, r, &bytes).unwrap();
            println!("{:?} cap {r} {p:?} {} bytes", tensor.dims, bytes.len());
        }
    }
    use super::*;
    #[test]
    fn pair_bound_survives_axis_swaps_and_invertible_basis_changes() {
        let t = generate::ss(4).unwrap();
        let b = Budget::new(500_000, Duration::from_secs(8));
        let spec = spectrum(&t, 2, &b, true).unwrap();
        let j = joint_limit(&t, 2, &spec.counts.four, &b).unwrap();
        println!(
            "SS4 distance {}, rank-four masks {}, joint limit {j}",
            spec.distance,
            spec.counts.four.len()
        );
        assert_eq!(spec.distance, 4);
        assert!(pair_excludes(16, 23, j));
        assert!(!pair_excludes(16, 24, j));
        assert!(recheck(&t, 22));
        assert!(recheck(&t, 25));
        assert!(recheck(&t, 26));
        assert!(!recheck(&t, 27));
        let (dense, _, _) = generate::dense(t.clone(), 507).unwrap();
        for tensor in [t, dense.permute([2, 1, 0])] {
            let mut s = NodeState::new(tensor.clone(), 31);
            assert!(matches!(solve(&mut s, &b), Open));
            assert_eq!(s.checked_root_lower(), Some(26));
            assert!(recheck(&tensor, 24));
            let mut node = NodeState::new(tensor.clone(), 23);
            let Excluded(proof) = solve(&mut node, &b) else {
                panic!("expected pair-packing exclusion")
            };
            assert!(matches!(&proof, Step::PairPacking(2) | Step::Swap(0, _)));
            let (bytes, _) = sudriter_cert::encode(&tensor, 23, &proof).unwrap();
            sudriter_cert::verify_bytes(&tensor, 23, &bytes).unwrap();
            assert!(sudriter_cert::verify(&tensor, 24, &proof).is_err());
        }
    }

    #[test]
    fn truncated_or_interrupted_supports_never_prove_a_bound() {
        let t = generate::ss(4).unwrap();
        let b = Budget::new(1_000, Duration::from_secs(1));
        let partial = Spectrum {
            distance: 4,
            counts: Census {
                four: vec![1; MAX_PAIR_PACKING_MASKS],
                ..Default::default()
            },
        };
        let merged = partial.merge(Spectrum {
            distance: 4,
            counts: Census {
                four: vec![2, 3],
                ..Default::default()
            },
        });
        assert_eq!(merged.counts.four.len(), MAX_PAIR_PACKING_MASKS + 1);
        assert!(joint_limit(&t, 2, &merged.counts.four, &b).is_none());
        b.stop.store(true, Relaxed);
        assert!(spectrum(&t, 2, &b, true).is_none());
        assert!(joint_limit(&t, 2, &[1], &b).is_none());
    }

    #[test]
    fn frontier_only_skips_impossible_cuts_and_keeps_real_pair_proofs() {
        let t = generate::ss(4).unwrap();
        let mut b = Budget::new(500_000, Duration::from_secs(8));
        let s = NodeState::new(t.clone(), 31);
        for rule in [&capacity::Capacity as &dyn Rule, &Packing] {
            b.frontier = false;
            assert_eq!(
                rule.probe_with_budget(&s, EventMask::ROOT, &b),
                Applicability::Run
            );
            b.frontier = true;
            assert_eq!(
                rule.probe_with_budget(&s, EventMask::ROOT, &b),
                Applicability::Skip
            );
        }
        let mut node = NodeState::new(t.clone(), 23);
        let Excluded(p) = dispatch(&Packing, &mut node, EventMask::ROOT, &b) else {
            panic!("filtered a valid descendant proof");
        };
        assert_eq!(p, Step::PairPacking(2));
        sudriter_cert::verify(&t, 23, &p).unwrap();
    }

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
        assert_eq!(lower, 26);
        assert!(recheck(&t, 24));
        let (bound, axis, k) = s.packing_hint.unwrap();
        assert_eq!((bound, axis), (lower, 2));
        assert!(recheck(&t, lower));
        let mut node = NodeState::new(t.clone(), lower - 1);
        let Excluded(step) = crate::rules::solve(&mut node, &b) else {
            panic!("missing exclusion")
        };
        assert_eq!(step, k.proof(2));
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

#[test]
fn coding_soundness_on_small_exact_ranks() {
    use std::collections::VecDeque;
    // BFS adds one decomposable tensor at a time in the eight-bit space.
    let mut atoms = Vec::new();
    for a in 1..4 {
        for b in 1..4 {
            for c in 1..4 {
                let mut t = TensorF2::zero([2; 3]);
                t.add([a, b, c]);
                atoms.push(t.bits.iter().rev().fold(0usize, |x, &v| 4 * x + v as usize));
            }
        }
    }
    let mut distance = [usize::MAX; 256];
    distance[0] = 0;
    let mut queue = VecDeque::from([0usize]);
    while let Some(x) = queue.pop_front() {
        for &a in &atoms {
            if distance[x ^ a] == usize::MAX {
                distance[x ^ a] = distance[x] + 1;
                queue.push_back(x ^ a);
            }
        }
    }
    let b = Budget::new(8192, Duration::from_secs(5));
    let mut checks = 0;
    let mut cuts = [0; 2];
    let mut check = |t: TensorF2, exact: usize, axes: std::ops::Range<usize>, max: usize| {
        for a in axes {
            let spec = spectrum(&t, a, &b, true);
            for r in 0..=max {
                for (i, p) in [
                    Step::PuncturedCode(a as u8),
                    Step::MixedDistancePacking(a as u8),
                ]
                .into_iter()
                .enumerate()
                {
                    checks += 1;
                    let excluded = spec
                        .as_ref()
                        .is_some_and(|s| s.counts.excludes(&t, a, r, i == 0));
                    assert_eq!(excluded, sudriter_cert::verify(&t, r, &p).is_ok());
                    if excluded {
                        assert!(r < exact);
                        let (bytes, _) = sudriter_cert::encode(&t, r, &p).unwrap();
                        sudriter_cert::verify_bytes(&t, r, &bytes).unwrap();
                        cuts[i] += 1;
                    }
                }
            }
        }
    };
    for (x, d) in distance.into_iter().enumerate() {
        assert!(d <= 3);
        check(
            TensorF2 {
                dims: [2; 3],
                bits: (0..4).map(|i| (x as u32 >> (2 * i)) & 3).collect(),
            },
            d,
            0..3,
            3,
        );
    }
    // Two shortest paths in the rank-one subspace BFS. Independent
    // middle slices certify optimality without enumerating other spaces.
    for terms in [
        vec![(1, 1), (2, 1), (4, 1), (1, 2), (2, 2), (8, 2), (12, 3)],
        vec![
            (1, 1),
            (2, 1),
            (4, 1),
            (8, 1),
            (1, 2),
            (2, 2),
            (4, 2),
            (8, 2),
        ],
    ] {
        let d = terms.len();
        let mut t = TensorF2::zero([4, d, 2]);
        for (i, (a, c)) in terms.into_iter().enumerate() {
            t.add([a, 1 << i, c])
        }
        assert_eq!(t.support(1).len(), d);
        assert!((1..4).all(|h| rank(t.contraction(2, h)) == 4));
        check(t, d, 2..3, 9);
    }
    assert!(!b.expired() && cuts.iter().all(|&x| x > 0));
    println!("{checks} tensor/axis/cap/rule checks, {cuts:?} verified cuts, zero false cuts");
}
