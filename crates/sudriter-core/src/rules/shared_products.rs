//! Joint restrictions on first-factor multiplicities across contractions.
//! Enumerating compatible support sets and finding integer dual prices can
//! be expensive, so only use full root budgets for this search.
use super::*;
use std::collections::{BTreeMap, HashMap};
use sudriter_cert::{
    factor_rank_coverage::flat,
    inverse_triple::oriented,
    shared_products::{self as replay, Witness},
};

#[path = "shared_products/search.rs"]
mod search;
use search::{Action, Problem, Row};

pub struct SharedProducts;

// Seven compatible triples on a binary plane can demand 21d with peak
// charge 11. A pair conflict from such a plane needs cap - 2 < 21d/11.
// This is a search heuristic. Each actual peak is recomputed in replay.
fn plane_target(d: usize) -> usize {
    (21 * d).div_ceil(11) + 1
}

fn grids(n: usize) -> impl Iterator<Item = (usize, usize)> {
    (2..=8).filter_map(move |m| {
        let k = n / m;
        (n % m == 0 && (2..=8).contains(&k)).then_some((m, k))
    })
}

fn eligible([n, d, e]: [usize; 3], r: usize) -> bool {
    (2..=10).contains(&n)
        && r >= 2
        && r <= 128
        && ((n <= 6 && n * d.max(e) <= 128 && r <= 2 * d.min(e) + 1)
            || (d == e
                && r <= plane_target(d)
                && grids(n).any(|(m, k)| m.min(k) * d > r && m.max(k) * d <= 128)))
}

fn shape(dims: [usize; 3], a: usize) -> [usize; 3] {
    [dims[a], dims[(a + 1) % 3], dims[(a + 2) % 3]]
}

fn units(n: usize) -> Vec<u32> {
    (0..n).map(|i| 1 << i).collect()
}

// Fit a coordinate change by simultaneous elimination of the slices. The
// solver proposes symmetries only. Replay checks every transformed entry.
fn fit(src: &TensorF2, dst: &TensorF2, a: usize) -> Option<Vec<u32>> {
    let n = src.dims[a];
    let mut pivot = std::collections::BTreeMap::new();
    for x in units(n) {
        let mut v = src.contraction(a, x);
        let mut mask = x;
        loop {
            let i = v.iter().position(|&y| y != 0)?;
            let pos = (i, v[i].trailing_zeros());
            let Some((u, add)) = pivot.get(&pos) else {
                pivot.insert(pos, (v, mask));
                break;
            };
            for (p, &q) in v.iter_mut().zip(u) {
                *p ^= q;
            }
            mask ^= add;
        }
    }
    units(n)
        .into_iter()
        .map(|x| {
            let mut v = dst.contraction(a, x);
            let mut mask = 0;
            while let Some(i) = v.iter().position(|&y| y != 0) {
                let (u, add) = pivot.get(&(i, v[i].trailing_zeros()))?;
                for (p, &q) in v.iter_mut().zip(u) {
                    *p ^= q;
                }
                mask ^= add;
            }
            Some(mask)
        })
        .collect()
}

fn transpose(rows: &[u32]) -> Vec<u32> {
    let mut cols = vec![0; rows.len()];
    for (i, &row) in rows.iter().enumerate() {
        for j in ones(row) {
            cols[j] |= 1 << i;
        }
    }
    cols
}

// Propose elementary row and column transformations of the chosen grid.
// Fit the other mode from the input itself. The witness stores columns.
fn actions(t: &TensorF2, phi: &[Vec<u32>]) -> Vec<Action> {
    let (m, k) = (phi.len(), phi[0].len());
    let mut maps = vec![];
    let mut add = |first: Vec<u32>, swap: bool| {
        let src = t.map(0, &transpose(&first));
        let dst = if swap {
            t.permute([0, 2, 1])
        } else {
            t.clone()
        };
        let mut cols = t.dims.map(units);
        cols[0] = first;
        if src != dst {
            let Some((axis, rows)) = (1..=2).find_map(|axis| {
                let rows = fit(&src, &dst, axis)?;
                (rank(rows.iter().copied()) == rows.len() && src.map(axis, &rows) == dst)
                    .then_some((axis, rows))
            }) else {
                return;
            };
            cols[axis] = transpose(&rows);
        }
        maps.push((
            swap,
            cols.map(|v| v.into_iter().map(|x| x as usize).collect()),
        ));
    };
    for rows in [true, false] {
        let (p, q) = if rows { (m, k) } else { (k, m) };
        let bit = |i: usize, j: usize| if rows { phi[i][j] } else { phi[j][i] };
        for shear in [false, true] {
            let mut first = units(t.dims[0]);
            for i in 0..p {
                for j in 0..q {
                    let slot = bit(i, j).trailing_zeros() as usize;
                    if !shear {
                        first[slot] = bit((i + p - 1) % p, j);
                    } else if i == 0 {
                        first[slot] ^= bit(1, j);
                    }
                }
            }
            add(first, false);
        }
    }
    if m == k && t.dims[1] == t.dims[2] {
        let mut first = units(t.dims[0]);
        for i in 0..m {
            for j in 0..m {
                first[phi[i][j].trailing_zeros() as usize] = phi[j][i];
            }
        }
        add(first, true);
    }
    maps
}

fn inner(m: &[u32], g: &[u32]) -> bool {
    let product = |x: u32, rows: &[u32]| ones(x).fold(0, |v, i| v ^ rows[i]);
    m.iter().all(|&x| product(product(x, g), m) == x)
}

// Equal inverse sums share the scan for a third, possibly singular,
// contraction. Only M G M = M is needed on that third slice.
fn triples(p: &mut Problem, matrices: &[Vec<u32>], ranks: &[usize], b: &Budget) -> Option<()> {
    let d = matrices[0].len();
    let full: Vec<_> = (1..matrices.len()).filter(|&x| ranks[x] == d).collect();
    if full.len() < 3 {
        return Some(());
    }
    let mut inverses = vec![vec![]; matrices.len()];
    let mut inverse_masks = HashMap::new();
    for &x in &full {
        inverses[x] = generate::inverse(&matrices[x])?;
        inverse_masks.insert(inverses[x].clone(), x);
    }
    let sum = |x: usize, y: usize| {
        inverses[x]
            .iter()
            .zip(&inverses[y])
            .map(|(i, j)| i ^ j)
            .collect::<Vec<_>>()
    };
    let mut groups = BTreeMap::<_, Vec<Row>>::new();
    for (i, &x) in full.iter().enumerate() {
        if b.expired() {
            return None;
        }
        for &y in &full[..i] {
            if let Some(&z) = inverse_masks.get(&sum(x, y))
                && z < y
                && x ^ y != z
            {
                let mut plane = [x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z];
                plane.sort_unstable();
                let row = ([x, y, z], 3 * d);
                groups.entry(plane).or_default().push(row);
                p.base.push(row);
                if p.base.len() > 4096 {
                    return None;
                }
            }
        }
    }
    for group in groups.into_values() {
        if b.expired() {
            return None;
        }
        if search::useful(&group, p.costs.len(), p.cap) {
            p.groups.push(group);
        }
    }
    if p.groups.is_empty() {
        return Some(());
    }
    let Some(best) = ranks.iter().copied().filter(|&k| k < d && k > 0).max() else {
        return Some(());
    };
    let singular: Vec<_> = (1..matrices.len()).filter(|&x| ranks[x] == best).collect();
    let mut cache = HashMap::new();
    for (i, &x) in full.iter().enumerate() {
        if b.expired() || cache.len() > 4096 {
            return None;
        }
        for &y in &full[i + 1..] {
            let g = sum(x, y);
            let zs = cache.entry(g).or_insert_with_key(|v| {
                singular
                    .iter()
                    .copied()
                    .filter(|&z| inner(&matrices[z], v))
                    .collect::<Vec<_>>()
            });
            for &z in zs.iter() {
                p.extra.push(([x, y, z], 2 * d + best));
                if p.extra.len() > 500_000 {
                    return None;
                }
            }
        }
    }
    Some(())
}

fn problem(t: &TensorF2, r: usize, phi: Vec<Vec<u32>>, grid: bool, b: &Budget) -> Option<Problem> {
    let f = flat(t, &phi)?;
    if f <= r || b.expired() {
        return None;
    }
    let [a, d, e] = t.dims;
    let n = 1usize << a;
    let costs = (0..n)
        .map(|x| rank(phi.iter().map(|row| sudriter_cert::image(row, x as u32))))
        .collect();
    let matrices: Vec<_> = (0..n).map(|h| t.contraction(0, h as u32)).collect();
    let ranks: Vec<_> = matrices
        .iter()
        .map(|row| rank(row.iter().copied()))
        .collect();
    if ranks[1..].contains(&0) {
        return None;
    }
    let base = (1..n).map(|h| ([h, 0, 0], ranks[h])).collect();
    let mut p = Problem {
        cap: r,
        flat: f,
        costs,
        base,
        extra: vec![],
        groups: vec![],
        actions: if grid { actions(t, &phi) } else { vec![] },
        phi: phi
            .into_iter()
            .map(|row| row.into_iter().map(|x| x as usize).collect())
            .collect(),
    };
    if d == e {
        triples(&mut p, &matrices, &ranks, b)?;
    }
    // Small modes also admit cheap conflicts by pricing every nonzero
    // contraction in the annihilator of a single high label.
    if a <= 6 {
        for x in 1..n {
            if p.costs[x] <= 1 {
                continue;
            }
            let group: Vec<_> = p.base[..n - 1]
                .iter()
                .copied()
                .filter(|&(h, _)| search::load(x, h) == 0)
                .collect();
            if search::useful(&group, n, r) {
                p.groups.push(group);
            }
        }
    }
    if p.groups.is_empty() {
        return None;
    }
    Some(p)
}

fn seek(t: &TensorF2, axis: usize, r: usize, b: &Budget) -> Option<Step> {
    let u = oriented(t, axis);
    let [n, d, e] = u.dims;
    let attempt = |phi, grid| {
        let p = problem(&u, r, phi, grid, b)?;
        let w = Witness::new(search::propose(&p, b)?).ok()?;
        if b.expired() {
            return None;
        }
        replay::verify(t, axis, r, &w).ok()?;
        Some(Step::SharedProducts(axis as u8, w))
    };
    for (m, k) in grids(n) {
        for column_major in [false, true] {
            if b.expired() {
                return None;
            }
            let phi = (0..m)
                .map(|i| {
                    (0..k)
                        .map(|j| 1 << if column_major { j * m + i } else { i * k + j })
                        .collect()
                })
                .collect();
            if let Some(step) = attempt(phi, true) {
                return Some(step);
            }
        }
    }
    if n <= 6 && n * d.max(e) <= 128 {
        let phi = (0..n)
            .map(|i| (0..n).map(|j| if i == j { 1 << i } else { 0 }).collect())
            .collect();
        return attempt(phi, false);
    }
    None
}

/// A separate proof at a lower cap can improve an open rank interval.
/// Only an original input may use this result as a global lower bound.
pub fn partial(
    t: &TensorF2,
    target: usize,
    known: usize,
    b: &Budget,
) -> Option<(usize, u8, Witness)> {
    let mut axes = vec![];
    for axis in 0..3 {
        let [n, d, e] = shape(t.dims, axis);
        let cap = plane_target(d);
        if d == e
            && known <= cap
            && cap < target
            && eligible([n, d, e], cap)
            && grids(n).any(|(m, k)| m.min(k) * d > cap)
        {
            axes.push((cap, axis));
        }
    }
    if axes.is_empty() || b.frontier || b.expired() {
        return None;
    }
    axes.sort_by_key(|&(cap, _)| std::cmp::Reverse(cap));
    // A verified lower bound below the active target is not a prune.
    measured(
        b,
        RuleId::SharedProducts,
        || {
            for (cap, axis) in axes {
                if b.expired() {
                    break;
                }
                if let Some(Step::SharedProducts(a, w)) = seek(t, axis, cap, b) {
                    return Some((cap + 1, a, w));
                }
            }
            None
        },
        |_| false,
    )
}

impl Rule for SharedProducts {
    fn id(&self) -> RuleId {
        RuleId::SharedProducts
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        app(e.has(EventMask::ROOT) && (0..3).any(|a| eligible(shape(s.tensor().dims, a), s.cap())))
    }
    fn probe_with_budget(&self, s: &NodeState, e: EventMask, b: &Budget) -> Applicability {
        if b.frontier {
            Applicability::Skip
        } else {
            self.probe(s, e)
        }
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        for a in 0..3 {
            if b.expired() {
                break;
            }
            if eligible(shape(s.tensor().dims, a), s.cap())
                && let Some(step) = seek(s.tensor(), a, s.cap(), &b)
            {
                return Excluded(step);
            }
        }
        Open
    }
}

#[cfg(test)]
#[path = "shared_products/tests.rs"]
mod tests;
