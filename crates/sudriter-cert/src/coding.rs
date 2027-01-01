//! Axis-only witnesses. The solver can reuse its census, but replay always
//! reconstructs every hypothesis, including all subspaces and incidence caps.
use crate::{MAX_PAIR_PACKING_MASKS, TensorF2, insert, ones, rank};
use anyhow::{Result, ensure};
use std::collections::{BTreeMap, HashMap};

pub mod pricing;

#[derive(Default)]
pub struct Census {
    pub two: Vec<u32>,
    pub three: Vec<u32>,
    pub four: Vec<u32>,
    pub five: usize,
}

// Keep the same enumeration envelope as PairPacking. Within these bounds
// the largest syndrome count is 2^30 and collision products fit in i64.
pub fn possible(n: usize, r: usize, puncture: bool) -> bool {
    if !(1..=16).contains(&n) || r > 31 || r <= n + usize::from(puncture) {
        return false;
    }
    let pairs = r * (r - 1) / 2;
    if puncture {
        pairs > (1usize << (r - 1 - n)) - 1
    } else {
        1 + r + pairs > 1usize << (r - n)
    }
}

pub(crate) fn verify(t: &TensorF2, axis: usize, r: usize, puncture: bool) -> Result<()> {
    let n = t.dims[axis];
    ensure!(possible(n, r, puncture), "coding shape or collision floor");
    let mut c = Census::default();
    for h in 1..1u32 << n {
        let d = rank(t.contraction(axis, h));
        ensure!(d >= if puncture { 4 } else { 2 }, "coding distance");
        match d {
            2 => c.two.push(h),
            3 => c.three.push(h),
            4 => {
                ensure!(c.four.len() < MAX_PAIR_PACKING_MASKS, "coding mask limit");
                c.four.push(h)
            }
            5 => c.five += 1,
            _ => {}
        }
    }
    ensure!(c.excludes(t, axis, r, puncture), "coding inequality");
    Ok(())
}

impl Census {
    /// Candidate generation only. An incomplete census is never a certificate.
    pub fn excludes(&self, t: &TensorF2, axis: usize, r: usize, puncture: bool) -> bool {
        if !possible(t.dims[axis], r, puncture) || self.four.len() > MAX_PAIR_PACKING_MASKS {
            return false;
        }
        let oriented;
        let t = if axis == 2 {
            t
        } else {
            oriented = t.permute(if axis == 0 { [1, 2, 0] } else { [0, 2, 1] });
            &oriented
        };
        if puncture {
            self.two.is_empty() && self.three.is_empty() && punctured(t, self, r)
        } else {
            mixed(t, self, r)
        }
    }
}

type Basis = [u32; 32];
fn basis(xs: impl IntoIterator<Item = u32>) -> Basis {
    let mut p = [0; 32];
    for x in xs {
        insert(&mut p, x);
    }
    p
}
fn span(p: &Basis) -> Vec<u32> {
    let mut out = vec![0];
    for &x in p.iter().filter(|&&x| x != 0) {
        for i in 0..out.len() {
            out.push(x ^ out[i])
        }
    }
    out.sort_unstable();
    out
}
fn supports(rows: &[u32]) -> [Basis; 2] {
    let mut cols = [0; 32];
    for (i, &row) in rows.iter().enumerate() {
        for j in ones(row) {
            cols[j] |= 1 << i
        }
    }
    [basis(cols), basis(rows.iter().copied())]
}

// Rows of a full quotient map are the free-variable solutions to U x = 0.
fn project(t: &TensorF2, side: usize, u: &Basis) -> TensorF2 {
    let rows: Vec<_> = (0..t.dims[side])
        .filter(|&i| u[i] == 0)
        .map(|i| {
            let mut x = 1u32 << i;
            for (j, &v) in u.iter().enumerate().rev() {
                x |= crate::parity(v, x) << j
            }
            x
        })
        .collect();
    t.map(side, &rows)
}

// Enumerate each subspace once by adjoining its least missing element.
// Abort the entire deduction on exhaustion: in particular M requires a
// complete enumeration, not just a collection of candidate classes.
fn subspaces(masks: &[u32]) -> Option<Vec<Vec<u32>>> {
    fn extend(
        s: &mut Vec<u32>,
        list: &[u32],
        out: &mut Vec<Vec<u32>>,
        fuel: &mut usize,
    ) -> Option<()> {
        let len = s.len();
        for &h in list {
            *fuel = fuel.checked_sub(len)?;
            if h <= s[len - 1]
                || !s
                    .iter()
                    .all(|&x| x ^ h >= h && list.binary_search(&(x ^ h)).is_ok())
            {
                continue;
            }
            for i in 0..len {
                s.push(s[i] ^ h)
            }
            s[len..].sort_unstable();
            out.push(s[1..].to_vec());
            extend(s, list, out, fuel)?;
            s.truncate(len);
        }
        Some(())
    }
    if masks.len() > 127 {
        return None;
    }
    let mut list = masks.to_vec();
    list.sort_unstable();
    let mut out = Vec::new();
    extend(&mut vec![0], &list, &mut out, &mut 250_000)?;
    Some(out)
}

fn combined(spaces: &HashMap<u32, [Basis; 2]>, s: &[u32], side: usize) -> usize {
    rank(s.iter().flat_map(|h| spaces[h][side]))
}

fn outside_min(t: &TensorF2) -> usize {
    let support = t.support(2);
    let n = support.len();
    if n == 0 {
        return 0;
    }
    // Pivot coordinates separate the projected output support. Enumerate
    // just this complement of the kernel in Gray order.
    let units: Vec<_> = support
        .iter()
        .map(|x| t.contraction(2, 1 << x.trailing_zeros()))
        .collect();
    let mut rows = vec![0; t.dims[0]];
    let mut d = usize::MAX;
    for i in 1usize..1 << n {
        for (v, x) in rows.iter_mut().zip(&units[i.trailing_zeros() as usize]) {
            *v ^= x
        }
        d = d.min(rank(rows.iter().copied()));
    }
    if d < 3 {
        return n + d.saturating_sub(1);
    }
    // Puncture d-3 positions before applying radius-one packing.
    let mut m = n;
    while 1usize << (m - n) <= m {
        m += 1
    }
    m + d - 3
}

fn inside_cap(r: usize, outside: usize, least: &[usize]) -> usize {
    // The projected products span at least 'outside' dimensions: a basis
    // of them would itself give a decomposition. Restrictions to the outside
    // of kernel words land in the relation space of those products.
    (0..=r.saturating_sub(outside))
        .rev()
        .find(|&k| {
            let relations = (r - k).saturating_sub(outside);
            least[(least.len() - 1).saturating_sub(relations)] <= k
        })
        .unwrap_or(0)
}

fn regular(
    t: &TensorF2,
    side: usize,
    r: usize,
    group: &[u32],
    spaces: &HashMap<u32, [Basis; 2]>,
) -> bool {
    let dim = rank(group.iter().copied());
    if group.len() != (1 << dim) - 1 || group.len() > 63 {
        return false;
    }
    for (i, &h) in group.iter().enumerate() {
        if group[..i]
            .iter()
            .any(|&g| combined(spaces, &[g, h], 1 - side) < 7)
        {
            return false;
        }
    }
    let p = project(t, side, &spaces[&group[0]][side]);
    if p.support(2).len() + dim != t.dims[2] {
        return false;
    }
    let Some(subs) = subspaces(group) else {
        return false;
    };
    let mut least = vec![usize::MAX; dim + 1];
    least[0] = 0;
    for s in subs {
        let b = (s.len() + 1).ilog2() as usize;
        least[b] = least[b].min(combined(spaces, &s, 1 - side));
    }
    let cap = inside_cap(r, outside_min(&p), &least);
    // Two tight fours share at most one independent opposite factor.
    // For a five use |union| = (w1 + w2 + distance)/2 instead.
    cap < 7
        && [(4usize, 5), (5, 5)]
            .iter()
            .all(|&(a, b)| cap < (a + b + 4).div_ceil(2))
}

fn side_limits(
    t: &TensorF2,
    r: usize,
    side: usize,
    spaces: &HashMap<u32, [Basis; 2]>,
) -> (usize, usize) {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for (&h, s) in spaces {
        groups.entry(span(&s[side])).or_default().push(h)
    }
    let mut membership = HashMap::new();
    let mut untracked = 0;
    let mut tracked = 0;
    let mut singles = Vec::new();
    for (u, g) in groups {
        if g.len() == 1 {
            singles.push(u)
        } else if regular(t, side, r, &g, spaces) {
            tracked += 1;
            for x in u.into_iter().skip(1) {
                *membership.entry(x).or_insert(0usize) += 1
            }
        } else {
            untracked += g.len()
        }
    }
    let limit = |m: &HashMap<u32, usize>| m.values().max().copied().unwrap_or(0) * r / 4;
    let separate = limit(&membership) + singles.len();
    tracked += singles.len();
    for u in singles {
        for x in u.into_iter().skip(1) {
            *membership.entry(x).or_default() += 1
        }
    }
    (
        tracked + untracked,
        untracked + tracked.min(separate.min(limit(&membership))),
    )
}

fn collisions(r: usize, n: usize, four: usize, five: usize, f_limit: usize, groups: usize) -> bool {
    let bins = (1usize << (r - 1 - n)) - 1;
    let errors = r * (r - 1) / 2;
    let q = errors / bins;
    let required = r * (bins * q * q.saturating_sub(1) / 2 + q * (errors % bins));
    // A weight-five word of rank four has a dependent side, hence uses
    // that support. Rank-five words can escape both budgets.
    let weighted = groups + five;
    (0..=four.min(f_limit).min(weighted / 2)).all(|f| {
        let g = (four + five - f).min(weighted - 2 * f);
        3 * (r * f + 5 * g) < required
    })
}
fn punctured(t: &TensorF2, c: &Census, r: usize) -> bool {
    let spaces = c
        .four
        .iter()
        .map(|&h| (h, supports(&t.contraction(2, h))))
        .collect();
    let (a, x) = side_limits(t, r, 0, &spaces);
    let (b, y) = side_limits(t, r, 1, &spaces);
    collisions(r, t.dims[2], c.four.len(), c.five, x.min(y), a + b)
}

type Votes = HashMap<(u32, u32), usize>;
fn votes(t: &TensorF2, masks: &[u32]) -> Votes {
    let mut hits = Votes::new();
    for &h in masks {
        let rows = t.contraction(2, h);
        let [a, b] = supports(&rows);
        let ys = span(&b);
        for &x in &span(&a)[1..] {
            for &y in &ys[1..] {
                // Removing a term from a tight four leaves rank exactly three.
                let updated = rows
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| if x >> i & 1 == 1 { v ^ y } else { v });
                if rank(updated) == 3 {
                    *hits.entry((x, y)).or_default() += 1
                }
            }
        }
    }
    hits
}

fn threshold_cap(t: &TensorF2, r: usize, hits: Votes) -> usize {
    let mut sorted: Vec<_> = hits.into_iter().collect();
    sorted.sort_unstable_by_key(|x| x.1);
    let mut spans = [[0; 32]; 2];
    let mut sum = 0;
    while let Some(&(_, k)) = sorted.last() {
        // Include all ties before projecting. The spans then cover exactly
        // the required factors for every threshold down to the next jump.
        while sorted.last().is_some_and(|x| x.1 == k) {
            let ((x, y), _) = sorted.pop().unwrap();
            insert(&mut spans[0], x);
            insert(&mut spans[1], y);
        }
        let outside = (0..2)
            .map(|a| project(t, a, &spans[a]).support(2).len())
            .max()
            .unwrap();
        sum += (r - outside) * (k - sorted.last().map_or(0, |x| x.1));
    }
    sum / 4
}

struct LowSpace {
    masks: Vec<u32>,
    active: usize,
}
impl LowSpace {
    fn dim(&self) -> usize {
        (self.masks.len() + 1).ilog2() as usize
    }
    fn heavy(&self, k: usize) -> usize {
        if self.active <= k {
            return 0;
        }
        let n = self.masks.len();
        // Each active coordinate occurs in half the subcode.
        n.saturating_sub((n / 2) * self.active / (self.active - k))
    }
}
fn low_spaces(t: &TensorF2, masks: &[u32]) -> Option<Vec<LowSpace>> {
    let subs = subspaces(masks)?;
    let spaces = masks
        .iter()
        .map(|&h| (h, supports(&t.contraction(2, h))))
        .collect();
    Some(
        subs.into_iter()
            .map(|s| {
                let active = combined(&spaces, &s, 0)
                    .max(combined(&spaces, &s, 1))
                    .max((s.len() + 1).ilog2() as usize);
                LowSpace { masks: s, active }
            })
            .collect(),
    )
}
fn loss(groups: &[LowSpace], k: usize) -> usize {
    let mut covered = std::collections::HashSet::new();
    let mut total = 0;
    loop {
        // Only charge heavy words forced outside the entire previous union.
        let best = groups
            .iter()
            .map(|s| {
                let overlap = s.masks.iter().filter(|h| covered.contains(*h)).count();
                (s.heavy(k).saturating_sub(overlap), s)
            })
            .max_by_key(|x| x.0);
        let Some((gain, s)) = best else { break };
        if gain == 0 {
            break;
        }
        covered.extend(s.masks.iter().copied());
        total += gain;
    }
    total
}

fn weight_two(t: &TensorF2, two: &[u32]) -> usize {
    let Some(groups) = low_spaces(t, two) else {
        return two.len();
    };
    let cap = two.len() - loss(&groups, 2);
    let s = rank(two.iter().copied());
    if s == 0 || two.len() != (1 << s) - 1 {
        return cap;
    }
    // Equal nonzero syndrome columns form cliques. A clique on a vertices
    // spans an (a-1)-dimensional even code active on just those vertices.
    let m = groups
        .iter()
        .filter_map(|g| {
            let a = g.dim() + 1;
            (g.active <= a).then_some(a)
        })
        .max()
        .unwrap_or(1);
    let need = groups.iter().find(|g| g.dim() == s).unwrap().active;
    let proper = m * (s - 1) / 2;
    // In full span, sum(a-2) <= 2s-need. Charge each clique at most
    // (a-1) + M(a-2)/2 edges.
    let full = if need <= 2 * s {
        s + m * (2 * s - need) / 2
    } else {
        0
    };
    cap.min(m * s / 2).min(proper.max(full))
}

fn split(n: usize, r: usize, s2: usize, s3: usize, s4: usize) -> bool {
    let r = r as i64;
    let p = r * (r - 1) / 2;
    let q = 1i64 << (r - n as i64);
    let tri = |x: i64| x * (x + 1) / 2;
    // At least r-w nonzero syndromes already contain singletons.
    // Use separate integer tangents j and k for their double-error counts
    // and those of the remaining syndromes. Every feasible w must fail.
    (0..=(s2 as i64).min(p)).all(|w| {
        (0..=r + 1).any(|k| {
            (0..=k).any(|j| {
                let lower = tri(w - 1) + k * (p - w) - tri(k) * (q - 1)
                    + (tri(k) - tri(j)) * (r - w).max(0);
                let upper =
                    (r - 2) * w + 3 * (s4 as i64 - w) + 3 * (k - j - 1).max(0) * (s3 as i64 - w);
                lower > upper
            })
        })
    })
}
fn mixed(t: &TensorF2, c: &Census, r: usize) -> bool {
    let n = t.dims[2];
    let low = c.two.len() + c.three.len();
    let raw = |four| split(n, r, c.two.len(), low, low + four);
    if raw(c.four.len()) {
        return true;
    }
    let hits = votes(t, &c.four);
    if raw(r * hits.values().max().copied().unwrap_or(0) / 4) {
        return true;
    }
    let four = c.four.len().min(threshold_cap(t, r, hits));
    if raw(four) {
        return true;
    }
    let masks = [c.two.as_slice(), &c.three].concat();
    let Some(groups) = low_spaces(t, &masks) else {
        return false;
    };
    let s3 = low - loss(&groups, 3);
    split(
        n,
        r,
        weight_two(t, &c.two).min(s3),
        s3,
        low - loss(&groups, 4) + four,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Step, encode, verify as check, verify_bytes};

    fn pencil() -> TensorF2 {
        let mut t = TensorF2::zero([4, 8, 2]);
        for i in 0..4 {
            t.add([1 << i, 1 << i, 1]);
            t.add([1 << i, 1 << (i + 4), 2]);
        }
        t
    }
    #[test]
    fn axis_only_frames_reject_corruption_and_wrong_context() {
        for order in [[0, 1, 2], [0, 2, 1], [2, 0, 1]] {
            let t = pencil().permute(order);
            let a = order.iter().position(|&x| x == 2).unwrap() as u8;
            for step in [Step::PuncturedCode(a), Step::MixedDistancePacking(a)] {
                let (mut bytes, size) = encode(&t, 5, &step).unwrap();
                assert_eq!(size, 4 + 1 + 32 + 2);
                assert_eq!(verify_bytes(&t, 5, &bytes).unwrap().0, step);
                assert!(verify_bytes(&t, 6, &bytes).is_err());
                bytes.pop();
                assert!(verify_bytes(&t, 5, &bytes).is_err());
                assert!(check(&t, 2, &step).is_err());
                assert!(check(&t, 8, &step).is_err());
            }
        }
        for step in [Step::PuncturedCode(3), Step::MixedDistancePacking(3)] {
            assert!(check(&pencil(), 5, &step).is_err());
        }
    }
    #[test]
    fn distance_and_concision_are_mandatory() {
        let mut t = pencil();
        for i in 0..4 {
            t.add([1 << i, 1 << i, 1]);
            assert!(check(&t, 5, &Step::PuncturedCode(2)).is_err());
            if i >= 2 {
                assert!(check(&t, 5, &Step::MixedDistancePacking(2)).is_err())
            }
        }
        assert!(!possible(2, 3, true));
        assert!(!possible(17, 21, false));
        assert!(!possible(16, usize::MAX, true));
    }
    #[test]
    fn rank_five_slack_defeats_strict_collision_margin() {
        let mut t = TensorF2::zero([5, 5, 1]);
        for i in 0..5 {
            t.add([1 << i, 1 << i, 1])
        }
        assert!(collisions(5, 1, 0, 0, 0, 0));
        assert!(!collisions(5, 1, 0, 1, 0, 0));
        assert!(check(&t, 5, &Step::PuncturedCode(2)).is_err());
        assert!(collisions(25, 16, 226, 0, 12, 32));
        assert!(!collisions(25, 16, 226, 0, 15, 32));
        assert!(!collisions(25, 16, 226, 0, 12, 39));
    }
    #[test]
    fn regular_groups_require_closure_intersection_and_outside_bound() {
        let t = pencil();
        let mut spaces: HashMap<_, _> = (1..4)
            .map(|h| (h, supports(&t.contraction(2, h))))
            .collect();
        assert!(regular(&t, 0, 6, &[1, 2, 3], &spaces));
        assert!(!regular(&t, 0, 6, &[1, 2], &spaces));
        assert!(!regular(&t, 0, 8, &[1, 2, 3], &spaces));
        spaces.get_mut(&2).unwrap()[1] = spaces[&1][1];
        assert!(!regular(&t, 0, 6, &[1, 2, 3], &spaces));
        assert_eq!(inside_cap(25, 17, &[0, 4, 7, 9, 10]), 5);
        assert!(inside_cap(25, 17, &[0, 4, 7, 7, 10]) > 6);
        assert!(inside_cap(25, 16, &[0, 4, 7, 9, 10]) > 6);
        assert_eq!(outside_min(&t), 6);
    }
    #[test]
    fn threshold_spans_include_ties_and_only_rank_drops() {
        let t = pencil();
        let hits = votes(&t, &[1]);
        assert_eq!(hits.len(), 120);
        assert!(hits.contains_key(&(1, 1)));
        assert!(!hits.contains_key(&(1, 2)));
        assert!(!hits.contains_key(&(1, 16)));
        let mut tied = Votes::from([((1, 1), 4)]);
        assert_eq!(threshold_cap(&t, 6, tied.clone()), 4);
        for i in 1..4 {
            tied.insert((1 << i, 1 << i), 4);
        }
        assert_eq!(threshold_cap(&t, 6, tied), 5);
    }
    #[test]
    fn incomplete_subspaces_and_double_charging_are_rejected() {
        assert_eq!(subspaces(&[1, 2, 3]).unwrap().len(), 4);
        assert_eq!(subspaces(&[1, 2]).unwrap().len(), 2);
        assert!(subspaces(&(1..=128).collect::<Vec<_>>()).is_none());
        let group = || LowSpace {
            masks: (1..16).collect(),
            active: 9,
        };
        assert_eq!(loss(&[group(), group()], 4), 3);
        assert_eq!(group().heavy(9), 0);
        let t = pencil().map(0, &[1, 2]);
        assert_eq!(weight_two(&t, &[1, 2, 3]), 2);
        let shared = TensorF2 {
            dims: [2, 2, 2],
            bits: vec![1, 2, 2, 3],
        };
        assert_eq!(weight_two(&shared, &[1, 2, 3]), 3);
        assert_eq!(weight_two(&shared, &[1, 2]), 2);
    }
    #[test]
    fn every_weight_two_count_requires_a_strict_margin() {
        assert!(split(16, 23, 0, 30, 54));
        assert!(!split(16, 23, 1, 30, 54));
        assert!(!split(16, 23, 0, 30, 57));
        let t = TensorF2 {
            dims: [2, 4, 4],
            bits: vec![1, 2, 4, 8, 2, 3, 8, 12],
        };
        for step in [Step::PuncturedCode(0), Step::MixedDistancePacking(0)] {
            assert!(check(&t, 6, &step).is_err());
        }
    }
    #[test]
    fn coding_opcodes_have_no_room_for_forged_caps_or_spans() {
        for (opcode, step) in [
            (19, Step::PuncturedCode(2)),
            (20, Step::MixedDistancePacking(2)),
        ] {
            assert_eq!(crate::checkpoint_steps(&step).unwrap(), [opcode, 2]);
            assert!(crate::read_checkpoint_steps(&[opcode]).is_err());
            assert!(crate::read_checkpoint_steps(&[opcode, 2, 0]).is_err());
            let wrong = crate::read_checkpoint_steps(&[opcode, 255]).unwrap();
            assert!(check(&pencil(), 5, &wrong).is_err());
            let (mut frame, _) = encode(&pencil(), 5, &step).unwrap();
            frame[10] ^= 1;
            assert!(verify_bytes(&pencil(), 5, &frame).is_err());
        }
    }

    #[test]
    fn truncating_a_rank_four_census_is_never_evidence() {
        // Four successive polynomial shifts of each nonzero mask are
        // independent. All 2047 masks have rank four.
        let mut t = TensorF2::zero([4, 14, 11]);
        for i in 0..4 {
            for j in 0..11 {
                t.add([1 << i, 1 << (i + j), 1 << j]);
            }
        }
        for step in [Step::PuncturedCode(2), Step::MixedDistancePacking(2)] {
            assert_eq!(
                check(&t, 15, &step).unwrap_err().to_string(),
                "coding mask limit"
            );
        }
    }

    #[test]
    fn additional_kernel_direction_invalidates_a_regular_group() {
        let t = pencil();
        let spaces = (1..4)
            .map(|h| (h, supports(&t.contraction(2, h))))
            .collect();
        let mut extra = t.clone();
        extra.dims[2] += 1;
        extra.add([1, 1, 4]);
        assert!(!regular(&extra, 0, 6, &[1, 2, 3], &spaces));
        assert!(check(&extra, 6, &Step::PuncturedCode(2)).is_err());
        let mut p = project(&t, 1, &basis([1, 2, 4, 8]));
        assert_eq!(p.support(2).len(), 1);
        p.add([1, 1, 1]);
        assert_eq!(p.support(2).len(), 2);
        assert_eq!(outside_min(&p), 2);
    }

    #[test]
    fn full_weight_two_clique_cannot_be_charged_as_a_proper_span() {
        let mut t = TensorF2::zero([2, 2, 2]);
        let model = [[1, 1, 1], [2, 2, 2], [3, 3, 3]];
        for term in model {
            t.add(term)
        }
        assert!(t.verified(&model));
        assert_eq!(weight_two(&t, &[1, 2, 3]), 3);
        assert!(check(&t, 3, &Step::MixedDistancePacking(2)).is_err());
        // Missing a nonzero sum forbids the closed-space argument.
        assert_eq!(weight_two(&t, &[1, 3]), 2);
    }
}
