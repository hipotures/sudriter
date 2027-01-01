//! Candidate search follows the incidence construction in frontier/orbit.
//! Replay independently checks invertibility and every tensor coefficient.
//! This is an acceleration only. Missing generators leave smaller orbits.
use crate::{TensorF2, image, insert, ones, rank};
/// Fit a linear map to a spanning set of (input, output) pairs. Return
/// the images of the coordinate vectors, rejecting inconsistent pairs.
fn fit(n: usize, pairs: impl IntoIterator<Item = (u32, u32)>) -> Option<Vec<u32>> {
    let mut pivots = [(0, 0); 32];
    for (mut x, mut y) in pairs {
        loop {
            if x == 0 {
                if y != 0 {
                    return None;
                }
                break;
            }
            let p = &mut pivots[x.trailing_zeros() as usize];
            if p.0 == 0 {
                *p = (x, y);
                break;
            }
            x ^= p.0;
            y ^= p.1;
        }
    }
    let mut columns = vec![0; n];
    for i in (0..n).rev() {
        let (x, y) = pivots[i];
        if x == 0 {
            return None;
        }
        columns[i] = ones(x & (x - 1)).fold(y, |acc, j| acc ^ columns[j]);
    }
    Some(columns)
}

fn units(n: usize) -> Vec<u32> {
    (0..n).map(|i| 1 << i).collect()
}

struct Point {
    mask: u32,
    space: Vec<u32>,
}

// Infer involutions on contraction labels. Independent low-rank row spaces
// give anchors. If a pair spans exactly one further low-rank space, that
// third point must follow the pair under any automorphism of the incidence
// structure. Substitute one anchor by a third point and propagate through
// all pairs to determine a candidate linear map on the original labels.
fn candidates(t: &TensorF2, a: usize, stop: &dyn Fn() -> bool) -> Vec<Vec<u32>> {
    // Limit discovery work, never the number of coordinates verified.
    const PROBES: usize = 2048;
    const POINTS: usize = 64;
    let n = t.dims[a];
    let mut result = vec![units(n)];
    let mut points = Vec::new();
    let mut best = usize::MAX;
    let end = (1u64 << n).min(PROBES as u64);
    for mask in units(n)
        .into_iter()
        .chain((1..end as u32).filter(|x| !x.is_power_of_two()))
    {
        if stop() {
            return result;
        }
        let mut basis = [0; 32];
        let r = t
            .contraction(a, mask)
            .into_iter()
            .filter(|&x| insert(&mut basis, x))
            .count();
        if r == 0 || r > best || 2 * r > t.dims[2] {
            continue;
        }
        if r < best {
            points.clear();
            best = r;
        }
        if points.len() < POINTS {
            points.push(Point {
                mask,
                space: basis.into_iter().filter(|&x| x != 0).collect(),
            });
        }
    }
    if rank(points.iter().map(|p| p.mask)) < n {
        return result;
    }
    let mut span = [0; 32];
    let mut anchors = Vec::new();
    for (i, p) in points.iter().enumerate() {
        let mut next = span;
        if p.space.iter().all(|&x| insert(&mut next, x)) {
            anchors.push(i);
            span = next;
        }
    }
    if anchors.len() == n {
        // The labels already form a basis. Adjacent exchanges generate
        // all permutations when they extend to tensor automorphisms.
        for pair in anchors.windows(2) {
            if let Some(rows) = fit(
                n,
                anchors.iter().map(|&i| {
                    let j = if i == pair[0] {
                        pair[1]
                    } else if i == pair[1] {
                        pair[0]
                    } else {
                        i
                    };
                    (points[i].mask, points[j].mask)
                }),
            ) {
                result.push(rows);
            }
        }
        return result;
    }
    if anchors.len() * (anchors.len() + 1) / 2 < n {
        return result;
    }
    let mut joins = vec![vec![None; points.len()]; points.len()];
    for (i, p) in points.iter().enumerate() {
        if stop() {
            return result;
        }
        for (j, q) in points[..i].iter().enumerate() {
            let mut span = [0; 32];
            if !p
                .space
                .iter()
                .chain(&q.space)
                .all(|&x| insert(&mut span, x))
            {
                continue;
            }
            let mut third = points.iter().enumerate().filter(|(k, r)| {
                let mut tmp = span;
                *k != i && *k != j && r.space.iter().all(|&x| !insert(&mut tmp, x))
            });
            if let Some((k, _)) = third.next()
                && third.next().is_none()
            {
                joins[i][j] = Some(k);
                joins[j][i] = Some(k);
            }
        }
    }
    let labels = |base: &[usize]| {
        let mut labels: Vec<_> = base.iter().map(|&i| points[i].mask).collect();
        for (k, &i) in base.iter().enumerate() {
            for &j in &base[..k] {
                labels.push(joins[i][j].map_or(0, |p| points[p].mask));
            }
        }
        labels
    };
    let before = labels(&anchors);
    for (k, &i) in anchors.iter().enumerate() {
        // The two contraction bases may have been chosen independently.
        // Allow a third point from any incident line, even when its other
        // endpoint is not itself a selected anchor.
        for &replacement in joins[i].iter().flatten() {
            if anchors.contains(&replacement) {
                continue;
            }
            let mut after = anchors.clone();
            after[k] = replacement;
            // A map on contraction labels acts by its transpose on terms.
            if let Some(rows) = fit(n, before.iter().copied().zip(labels(&after)))
                && rank(rows.iter().copied()) == n
            {
                result.push(rows);
            }
        }
    }
    result
}

pub(crate) struct Action {
    pub left: Vec<usize>,
    pub right: Vec<usize>,
    pub mask: Vec<u32>,
}

pub(crate) fn verified(t: &TensorF2, stop: &dyn Fn() -> bool) -> Vec<Action> {
    let [a, b, n] = t.dims;
    let mut out = vec![];
    let right = candidates(t, 1, stop);
    for l in candidates(t, 0, stop).iter().take(128) {
        let v = t.map(0, l);
        for z in right.iter().take(128) {
            if stop() || out.len() >= 32 {
                return out;
            }
            if rank(l.iter().copied()) != a || rank(z.iter().copied()) != b {
                continue;
            }
            let w = v.map(1, z);
            // w = (L,R) t. Fitting the forward action on output vectors
            // yields its transpose on contraction masks.
            let Some(cols) = fit(n, t.bits.iter().copied().zip(w.bits.iter().copied())) else {
                continue;
            };
            if rank(cols.iter().copied()) != n || cols == units(n) {
                continue;
            }
            let rows: Vec<_> = units(n).iter().map(|&x| image(&cols, x)).collect();
            if t.map(2, &rows) != w {
                continue;
            }
            out.push(Action {
                left: (0..1 << a).map(|x| image(l, x) as usize).collect(),
                right: (0..1 << b).map(|x| image(z, x) as usize).collect(),
                mask: cols,
            });
        }
    }
    out
}

pub(crate) fn orbit(
    x: usize,
    seen: &mut [bool],
    g: &[Action],
    f: impl Fn(&Action, usize) -> usize,
) -> Vec<usize> {
    seen[x] = true;
    let mut v = vec![x];
    let mut i = 0;
    while i < v.len() {
        for a in g {
            let y = f(a, v[i]);
            if !seen[y] {
                seen[y] = true;
                v.push(y)
            }
        }
        i += 1;
    }
    v
}
