//! Support bounds derived by projecting out subspaces of one input.
//! Every projection is restricted to an independent section of the output.
use super::{census, prices};
use crate::{TensorF2, image, insert, ones, rank};
use std::collections::BTreeMap;

fn basis(xs: impl IntoIterator<Item = u32>) -> Vec<u32> {
    let mut b = [0; 32];
    for x in xs {
        insert(&mut b, x);
    }
    b.into_iter().filter(|x| *x != 0).collect()
}

fn span(xs: &[u32]) -> Vec<u32> {
    let mut out = vec![0];
    for &x in xs {
        for j in 0..out.len() {
            out.push(x ^ out[j])
        }
    }
    out.sort_unstable();
    out
}

fn transpose(rows: &[u32], width: usize) -> Vec<u32> {
    let mut out = vec![0; width];
    for (i, &x) in rows.iter().enumerate() {
        for j in ones(x) {
            out[j] |= 1 << i
        }
    }
    out
}

pub(crate) fn project(t: &TensorF2, side: usize, u: &[u32]) -> Option<TensorF2> {
    let n = t.dims[side];
    let b = basis(u.iter().copied());
    if b.len() >= n {
        return None;
    }
    let mut columns = vec![0; n];
    for i in 0..n {
        let mut x = 1 << i;
        for v in &b {
            if x & (1 << v.trailing_zeros()) != 0 {
                x ^= v
            }
        }
        columns[i] = x;
    }
    let rows: Vec<_> = transpose(&columns, n)
        .into_iter()
        .filter(|&x| x != 0)
        .collect();
    if rows.len() + b.len() != n || b.iter().any(|&x| image(&rows, x) != 0) {
        return None;
    }
    let q = t.map(side, &rows);
    let pick: Vec<_> = basis(q.bits.iter().copied())
        .into_iter()
        .map(|x| 1 << x.trailing_zeros())
        .collect();
    if pick.is_empty() {
        return None;
    }
    Some(q.map(2, &pick))
}

pub(crate) struct Group {
    pub(crate) space: Vec<u32>,
    // Minimum opposite dimension for d independent labels, starting at d=0.
    pub(crate) need: Vec<usize>,
}
pub(crate) struct Groups {
    pub(crate) groups: Vec<Group>,
    pub(crate) membership: usize,
}
pub(crate) fn profile(t: &TensorF2, side: usize, hs: &[u32], k: usize) -> Option<Groups> {
    if hs.len() > 1024 {
        return None;
    }
    let mut groups = BTreeMap::<Vec<u32>, Vec<u32>>::new();
    let mut opposite = BTreeMap::new();
    for &h in hs {
        let rows = t.contraction(2, h);
        let cols = transpose(&rows, t.dims[1]);
        let (here, there) = if side == 0 {
            (cols, rows)
        } else {
            (rows, cols)
        };
        let u = span(&basis(here));
        if u.len() != 1 << k {
            return None;
        }
        groups.entry(u).or_default().push(h);
        opposite.insert(h, basis(there));
    }
    let mut result = vec![];
    let mut membership = BTreeMap::<_, usize>::new();
    for (space, labels) in groups {
        for &v in &space[1..] {
            *membership.entry(v).or_default() += 1
        }
        // Closure follows by counting nonzero elements of the span.
        let d = rank(labels.iter().copied());
        if d > 4 || labels.len() + 1 != 1 << d {
            return None;
        }
        let mut need = vec![0];
        let mut lattice = std::collections::BTreeSet::from([vec![0]]);
        for _ in 1..=d {
            let mut next = std::collections::BTreeSet::new();
            for w in lattice {
                for &h in &labels {
                    if w.contains(&h) {
                        continue;
                    }
                    let mut v = w.clone();
                    v.extend(w.iter().map(|x| x ^ h));
                    v.sort_unstable();
                    next.insert(v);
                }
            }
            need.push(
                next.iter()
                    .map(|w| rank(w[1..].iter().flat_map(|h| opposite[h].iter().copied())))
                    .min()?,
            );
            lattice = next;
        }
        result.push(Group { space, need });
    }
    Some(Groups {
        groups: result,
        membership: membership.into_values().max().unwrap_or(0),
    })
}

// Singleton bound n+d-1, optionally strengthened by a parity-column
// collision count. A weight-two word must have a rank-two contraction.
pub(crate) fn basic(t: &TensorF2, r: usize, stop: &dyn Fn() -> bool) -> Option<bool> {
    let n = t.dims[2];
    let c = census(t, 1, stop)?;
    if n + c.min > r + 1 {
        return Some(true);
    }
    if c.min < 2 || r <= n {
        return Some(false);
    }
    let bins = 1usize << (r - n);
    let j = r / bins;
    Some(j * r > bins * (j * (j + 1) / 2) + c.masks[2].len())
}

// Charge all rank-three labels supported on this side. For d independent
// labels the opposite support costs need[d] positions. The charge 6 per
// label fits 7 per position if 6(2^d-1) <= 7 need[d]. A failing dimension
// is ruled out by the rank of the complementary projection.
fn short_side(
    t: &TensorF2,
    r: usize,
    side: usize,
    hs: &[u32],
    stop: &dyn Fn() -> bool,
) -> Option<usize> {
    let table = profile(t, side, hs, 3)?;
    for g in table.groups {
        for (d, &demand) in g.need.iter().enumerate().skip(1) {
            if demand <= r && 6 * ((1usize << d) - 1) > 7 * demand {
                if !basic(&project(t, side, &g.space)?, r - demand, stop)? {
                    return None;
                }
            }
        }
    }
    Some(7 * r * table.membership / 6)
}

// In the split-syndrome inequality take j=k-2. A tight three is
// charged to both sides, a slack three to at least one. This avoids
// enumerating rank-two graphs in the auxiliary projections.
pub(super) fn split(t: &TensorF2, r: usize, stop: &dyn Fn() -> bool) -> Option<bool> {
    if r < 3 || r <= t.dims[2] {
        return Some(false);
    }
    let bins = (1usize << (r - t.dims[2])) - 1;
    let pairs = r * (r - 1) / 2;
    let threshold = (2..=r + 1)
        .map(|k| (k * pairs + (2 * k - 1) * r).saturating_sub((k * (k + 1) / 2) * bins))
        .max()?;
    if threshold == 0 {
        return Some(false);
    }
    let c = census(t, 3, stop)?;
    let left = short_side(t, r, 0, &c.masks[3], stop)?;
    let right = short_side(t, r, 1, &c.masks[3], stop)?;
    if 3 * (left + right) >= threshold {
        return Some(false);
    }
    let four = prices::tight(t, &c.masks[4], 4, r, &[], stop)?;
    Some(3 * (left + right + four) < threshold)
}

fn outside(q: &TensorF2, r: usize, stop: &dyn Fn() -> bool) -> Option<bool> {
    if basic(q, r, stop)? {
        return Some(true);
    }
    split(q, r, stop)
}

// For each regular group G prove t<=6. If t>=7 the outside map
// leaves an internal subspace of dimension >=3, forcing t>=9.
// The one-dimensional extensions need only rule out the entire G.
// Replaying all of them is independent of the symmetry search.
pub(super) fn side(
    t: &TensorF2,
    side: usize,
    r: usize,
    hs: &[u32],
    small_excess: bool,
    stop: &dyn Fn() -> bool,
) -> Option<(usize, usize)> {
    let table = profile(t, side, hs, 4)?;
    let mut low = 0;
    for g in &table.groups {
        if g.need.len() == 2 {
            low += 1;
            continue;
        }
        if r < 9 || g.need.len() != 5 || g.need[2] < 7 || g.need[3] < 9 || stop() {
            return None;
        }
        let q = project(t, side, &g.space)?;
        if !outside(&q, r - 9, stop)? {
            return None;
        }
        if !small_excess {
            continue;
        }
        // The opposite support of G needs need[4] independent factors.
        // If one extension contains all words there are >=3 independent
        // relations among them. Rule that out with a second projection.
        let mut cap = 15;
        if g.need[4] + 3 > r {
            cap = 9
        } else if q.dims[side] <= 8 {
            cap = 9;
            for x in 1..1 << q.dims[side] {
                if !basic(&project(&q, side, &[x])?, r - g.need[4] - 3, stop)? {
                    cap = 15;
                    break;
                }
            }
        }
        low += cap;
    }
    Some((table.groups.len().min(r * table.membership / 4), low))
}
