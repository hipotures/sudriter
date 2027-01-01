//! Independent arithmetic audit of the proposed SS4 lower bound.
//! The proof text defines the counting arguments. The search here uses
//! actual matrix additions and ranks, without constructing dual bases.
use std::collections::{BTreeMap, BTreeSet};
type Mat = [u16; 10];
type Pair = usize;
const SCALE: u64 = 1 << 30;
fn bits(mut x: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if x == 0 {
            None
        } else {
            let i = x.trailing_zeros();
            x &= x - 1;
            Some(i as usize)
        }
    })
}
fn reduce(mut x: u16, b: &[u16; 16]) -> u16 {
    for i in (0..16).rev() {
        if (x >> i) & 1 != 0 {
            x ^= b[i];
        }
    }
    x
}
fn basis(v: impl IntoIterator<Item = u16>) -> [u16; 16] {
    let mut b = [0; 16];
    for x in v {
        let y = reduce(x, &b);
        if y != 0 {
            b[y.ilog2() as usize] = y;
        }
    }
    b
}
fn dim(v: impl IntoIterator<Item = u16>) -> usize {
    let mut b = [0; 16];
    let mut k = 0;
    for mut x in v {
        while x != 0 {
            let t = x.ilog2() as usize;
            if b[t] == 0 {
                b[t] = x;
                k += 1;
                break;
            }
            x ^= b[t];
        }
    }
    k
}
fn span(v: impl IntoIterator<Item = u16>) -> Vec<u16> {
    let mut out = vec![0];
    for x in basis(v).into_iter().filter(|&x| x != 0) {
        for j in 0..out.len() {
            out.push(out[j] ^ x)
        }
    }
    out.sort_unstable();
    out
}
fn tr(m: Mat) -> Mat {
    let mut a = [0; 10];
    for (i, x) in m.into_iter().enumerate() {
        for j in bits(x) {
            a[j] |= 1 << i
        }
    }
    a
}
fn add(a: Mat, b: Mat) -> Mat {
    std::array::from_fn(|i| a[i] ^ b[i])
}
fn removed(mut m: Mat, p: Pair) -> Mat {
    for i in bits((p >> 10) as u16) {
        m[i] ^= (p & 1023) as u16;
    }
    m
}
// Take a coordinate section of the output after each projection.
fn section(cols: impl IntoIterator<Item = Mat>) -> Vec<Mat> {
    let mut b = [None; 100];
    let mut out = vec![[0; 10]];
    for orig in cols {
        let mut m = orig;
        for i in (0..10).rev() {
            while m[i] != 0 {
                let j = 10 * i + m[i].ilog2() as usize;
                if let Some(q) = b[j] {
                    m = add(m, q)
                } else {
                    b[j] = Some(m);
                    for l in 0..out.len() {
                        out.push(add(out[l], orig))
                    }
                    m = [0; 10];
                    break;
                }
            }
        }
    }
    out
}
fn project(ms: &[Mat], side: usize, u: &[u16]) -> Vec<Mat> {
    let pivots = basis(u.iter().copied());
    let proj = |m: Mat| m.map(|x| reduce(x, &pivots));
    section((0..ms.len().ilog2()).map(|i| {
        let m = ms[1 << i];
        if side == 1 { proj(m) } else { tr(proj(tr(m))) }
    }))
}
fn ix(i: usize, j: usize) -> usize {
    let a = i.min(j);
    let b = i.max(j);
    4 * a - a * (a + 1) / 2 + b
}
// Place a product of the symmetric input variables in output (i,j).
fn tensor() -> Vec<Mat> {
    let units: Vec<_> = (0..16)
        .map(|h| {
            let mut m = [0u16; 10];
            for k in 0..4 {
                m[ix(h / 4, k)] ^= 1 << ix(k, h % 4);
            }
            m
        })
        .collect();
    let t = section(units.clone());
    assert_eq!(t.len(), 65536);
    for h in 0..16 {
        assert_eq!(t[1 << h], units[h]);
        assert_eq!(tr(units[h]), units[(h % 4) * 4 + h / 4]);
    }
    t
}
fn linear(images: &[u16], x: u16) -> u16 {
    bits(x).fold(0, |s, i| s ^ images[i])
}
struct Action {
    a: Vec<u16>,
    b: Vec<u16>,
    h: Vec<u16>,
}
fn substitutions(t: &[Mat]) -> Vec<Action> {
    // Independently verify the three generators on all tensor coordinates.
    // The transvection and coordinate permutations generate GL(4,2).
    let mut out = vec![];
    for (x, y) in [
        ([3, 2, 4, 8], [1, 3, 4, 8]),
        ([2, 4, 8, 1], [2, 4, 8, 1]),
        ([2, 1, 4, 8], [2, 1, 4, 8]),
    ] {
        let factor = |z: [u16; 4]| {
            let mut images = [0; 10];
            for i in 0..4 {
                for j in i..4 {
                    for a in bits(z[i]) {
                        for b in bits(z[j]) {
                            images[ix(i, j)] ^= 1 << ix(a, b);
                        }
                    }
                }
            }
            assert_eq!(dim(images), 10);
            (0..1024).map(|p| linear(&images, p)).collect::<Vec<_>>()
        };
        let a = factor(x);
        let b = factor(y);
        let mut h = vec![];
        for i in 0..4 {
            for j in 0..4 {
                let mut k = 0;
                for r in bits(x[i]) {
                    for s in bits(y[j]) {
                        k ^= 1 << (r * 4 + s)
                    }
                }
                let mut m = [0; 10];
                for (p, row) in t[1 << (4 * i + j)].iter().enumerate() {
                    for q in bits(a[1 << p]) {
                        m[q] ^= b[*row as usize];
                    }
                }
                assert_eq!(t[k], m);
                h.push(k as u16);
            }
        }
        assert_eq!(dim(h.iter().copied()), 16);
        out.push(Action { a, b, h });
    }
    out
}
fn orbit(
    x: usize,
    g: &[Action],
    f: impl Fn(&Action, usize) -> usize,
    used: &mut [bool],
) -> Vec<usize> {
    let mut todo = vec![x];
    used[x] = true;
    let mut i = 0;
    while i < todo.len() {
        for a in g {
            let y = f(a, todo[i]);
            if !used[y] {
                todo.push(y);
                used[y] = true;
            }
        }
        i += 1;
    }
    todo
}
fn candidates(m: Mat, k: usize) -> Vec<Pair> {
    let mut a = vec![];
    let ys = span(m);
    for x in span(tr(m)).into_iter().skip(1) {
        for y in &ys[1..] {
            let p = ((x as usize) << 10) | (*y as usize);
            if dim(removed(m, p)) == k - 1 {
                a.push(p)
            }
        }
    }
    assert_eq!(a.len(), ((1 << k) - 1) * (1 << (k - 1)));
    a
}
fn cap(v: &mut [u64], n: usize) -> usize {
    v.sort_unstable();
    let mut b = SCALE * n as u64;
    for (i, &c) in v.iter().enumerate() {
        if b < c {
            // A cutoff inequality certifies the cap without trusting the sort.
            let deficit = v.iter().map(|&x| c.saturating_sub(x)).sum::<u64>();
            assert!(SCALE * n as u64 + deficit < (i as u64 + 1) * c);
            return i;
        }
        b -= c
    }
    v.len()
}
// Any shortest decomposition of a residual matrix only uses rank-dropping
// terms. Recurse on the actual residual, sorting the chosen terms by index.
// A lower bound from the next d eligible prices suffices to cut a branch.
fn minimum(m: Mat, d: usize, mut choices: Vec<(u64, Pair)>) -> u64 {
    choices.sort_unstable();
    fn visit(m: Mat, d: usize, t: &[(u64, Pair)], sum: u64, best: &mut u64) {
        if d == 0 {
            assert_eq!(m, [0; 10]);
            *best = (*best).min(sum);
            return;
        }
        let mut possible = vec![];
        let mut lower = sum;
        for &(cost, p) in t {
            if possible.len() < d && lower + cost * (d - possible.len()) as u64 >= *best {
                return;
            }
            if dim(removed(m, p)) == d - 1 {
                if possible.len() < d {
                    lower += cost
                }
                possible.push((cost, p));
            }
        }
        if possible.len() < d {
            return;
        }
        for i in 0..=possible.len() - d {
            if sum + possible[i..i + d].iter().map(|z| z.0).sum::<u64>() >= *best {
                break;
            }
            let (c, p) = possible[i];
            visit(removed(m, p), d - 1, &possible[i + 1..], sum + c, best)
        }
    }
    let mut best = u64::MAX;
    visit(m, d, &choices, 0, &mut best);
    assert_ne!(best, u64::MAX);
    best
}
fn pricing(t: &[Mat], k: usize, n: usize, threshold: usize, g: &[Action]) -> usize {
    let mut lists = vec![Vec::<u16>::new(); 1 << 20];
    let mut arcs = vec![Vec::new(); t.len()];
    let masks: Vec<_> = (1..t.len()).filter(|&h| dim(t[h]) == k).collect();
    for &h in &masks {
        arcs[h] = candidates(t[h], k);
        for &p in &arcs[h] {
            lists[p].push(h as u16);
        }
    }
    let mut through: Vec<_> = lists.iter().map(|v| v.len()).collect();
    let mut seen = vec![false; 1 << 20];
    let mut inner = 0;
    for p in 0..lists.len() {
        if seen[p] || lists[p].len() <= threshold {
            continue;
        }
        let orb = orbit(
            p,
            g,
            |s, p| ((s.a[p >> 10] as usize) << 10) + s.b[p & 1023] as usize,
            &mut seen,
        );
        let mut multi = BTreeMap::new();
        let mut rows = vec![];
        for &h in &lists[p] {
            let m = removed(t[h as usize], p);
            let opts = candidates(m, k - 1);
            for &q in &opts {
                *multi.entry(q).or_insert(0u64) += 1;
            }
            rows.push((m, opts))
        }
        let mut bills: Vec<_> = rows
            .into_iter()
            .map(|(m, opts)| {
                minimum(
                    m,
                    k - 1,
                    opts.into_iter().map(|q| (SCALE / multi[&q], q)).collect(),
                )
            })
            .collect();
        let limit = cap(&mut bills, n - 1);
        for y in orb {
            assert_eq!(lists[p].len(), lists[y].len());
            through[y] = limit;
        }
        inner += 1;
    }
    let mut used = vec![false; t.len()];
    let mut values = vec![];
    let mut outer = 0;
    for &h in &masks {
        if used[h] {
            continue;
        }
        let orb = orbit(h, g, |a, h| linear(&a.h, h as u16) as usize, &mut used);
        let value = minimum(
            t[h],
            k,
            arcs[h]
                .iter()
                .map(|&p| (SCALE / through[p] as u64, p))
                .collect(),
        );
        for x in orb {
            assert_eq!(dim(t[x]), k);
            values.push(value);
        }
        outer += 1;
    }
    assert_eq!(masks.len(), values.len());
    let c = cap(&mut values, n);
    let price = values[..=c].iter().sum::<u64>();
    assert!(price > n as u64 * SCALE);
    println!(
        "dimension {} rank {k}, masks {}, {inner} inner / {outer} outer cases, cap {c}, first {} cost {price} > {}",
        t.len().ilog2(),
        masks.len(),
        c + 1,
        n as u64 * SCALE
    );
    c
}

fn census(t: &[Mat]) -> [usize; 11] {
    let mut cnt = [0usize; 11];
    for &m in &t[1..] {
        cnt[dim(m)] += 1;
    }
    cnt
}
fn two_graph(t: &[Mat]) {
    assert_eq!(t.len(), 512);
    let mut graph = BTreeMap::<Pair, BTreeMap<Pair, u16>>::new();
    for h in 1..t.len() {
        if dim(t[h]) != 2 {
            continue;
        }
        for p in candidates(t[h], 2) {
            let mut qs = candidates(removed(t[h], p), 1);
            let q = qs.pop().unwrap();
            assert!(qs.is_empty());
            assert_eq!(removed(removed(t[h], p), q), [0; 10]);
            assert!(graph.entry(p).or_default().insert(q, h as u16).is_none());
        }
    }
    let mut stars = vec![];
    for (&x, neighbors) in &graph {
        assert!(neighbors.len() <= 3);
        for (&y, &h) in neighbors {
            assert_eq!(graph[&y][&x], h);
        }
        if neighbors.len() == 3
            && neighbors
                .keys()
                .all(|i| neighbors.keys().all(|j| i == j || graph[i].contains_key(j)))
        {
            stars.extend(neighbors.values().copied());
        }
    }
    // A length-11 word space of dimension nine and distance two would
    // require at least two four-cliques with independent three-edge stars.
    assert_eq!(dim(stars), 4);
    assert!(4 + 3 + 3 < 11);
}
fn groups(t: &[Mat], side: usize, k: usize) -> BTreeMap<Vec<u16>, Vec<u16>> {
    let mut by = BTreeMap::<_, Vec<_>>::new();
    for h in 1..t.len() {
        let m = t[h];
        if dim(m) == k {
            let support = span(if side == 0 { tr(m) } else { m });
            by.entry(support[1..].to_vec()).or_default().push(h as u16);
        }
    }
    let mut membership = BTreeMap::new();
    for u in by.keys() {
        for &v in u {
            *membership.entry(v).or_insert(0) += 1;
        }
    }
    assert!(membership.values().all(|&m| m <= 2));
    by
}
fn shape(t: &[Mat], side: usize, hs: &[u16], required: &[usize]) {
    let k = required.len() - 1;
    assert_eq!(hs.len() + 1, 1 << k);
    assert_eq!(dim(hs.iter().copied()), k);
    // Enumerate all additive subspaces by extending each by one direction.
    let mut lat = BTreeSet::from([vec![0]]);
    for &r in &required[1..] {
        let mut next = BTreeSet::new();
        for w in &lat {
            for &h in hs {
                if w.contains(&h) {
                    continue;
                }
                let mut s = w.clone();
                s.extend(w.iter().map(|x| x ^ h));
                s.sort_unstable();
                next.insert(s);
            }
        }
        let mut least = usize::MAX;
        for sub in &next {
            let z = dim(sub.iter().flat_map(|&h| {
                if side == 0 {
                    t[h as usize]
                } else {
                    tr(t[h as usize])
                }
            }));
            least = least.min(z);
        }
        assert_eq!(least, r);
        lat = next;
    }
    assert_eq!(lat.len(), 1);
}
fn projection(t: &[Mat]) {
    assert_eq!(census(t), [0, 0, 0, 106, 175, 1582, 2232, 0, 0, 0, 0]);
    let mut exceptions = BTreeSet::new();
    let mut caps = vec![];
    for side in 0..=1 {
        let mut dp = [0; 35];
        let mut count = 0;
        let mut subcounts = BTreeMap::new();
        for (u, labels) in groups(t, side, 3) {
            if labels.len() == 1 {
                exceptions.insert(labels[0]);
                continue;
            }
            count += 1;
            let q = project(t, side, &u);
            let n = q.len().ilog2() as usize;
            let d = q[1..].iter().map(|&m| dim(m)).min().unwrap();
            *subcounts.entry((n, d)).or_insert(0) += 1;
            let need = match (n, d) {
                (8, 2) => 9,
                (9, 3) => {
                    assert!(13 > 1 << (12 - 9));
                    13
                }
                (9, 2) => {
                    two_graph(&q);
                    12
                }
                _ => panic!("unexpected quotient"),
            };
            let cost = if side == 0 {
                &[0, 3, 5, 6, 9][..]
            } else {
                &[0, 3, 5, 6][..]
            };
            shape(t, side, &labels, cost);
            let before = dp;
            for budget in 0..dp.len() {
                for (d, &c) in cost.iter().enumerate() {
                    if c <= budget && c + need <= 17 {
                        dp[budget] = dp[budget].max(before[budget - c] + (1 << d) - 1);
                    }
                }
            }
        }
        println!(
            "projection side {side}: {count} groups, profiles {subcounts:?}, supported rank-3 cap {}",
            dp[34]
        );
        caps.push(dp[34]);
    }
    assert_eq!(caps, [36, 19]);
    assert_eq!(exceptions.len(), 1);
    let four = pricing(t, 4, 17, 3, &[]);
    assert_eq!(four, 39);
    let upper = 3 * (four + caps.iter().sum::<usize>() + exceptions.len());
    let errors = 1 + 17 + 17 * 16 / 2;
    let need = 4 * errors - 10 * 32;
    assert!(upper < need);
    println!("projected rank >=18: radius-two upper {upper} < {need}");
}
fn leakage(t: &[Mat], actions: &[Action]) -> usize {
    let mut orbit = BTreeSet::from([(1..16u16).collect::<Vec<_>>()]);
    loop {
        let prev = orbit.len();
        for g in actions {
            let more: Vec<_> = orbit
                .iter()
                .map(|u| {
                    let mut a: Vec<_> = u.iter().map(|&x| g.a[x as usize]).collect();
                    a.sort_unstable();
                    a
                })
                .collect();
            orbit.extend(more);
        }
        if orbit.len() == prev {
            break;
        }
    }
    let expected = [0, 4, 7, 9, 10];
    for side in 0..=1 {
        let mut regs = BTreeSet::new();
        let mut one = 0;
        for (u, labels) in groups(t, side, 4) {
            if labels.len() == 1 {
                one += 1;
                continue;
            }
            shape(t, side, &labels, &expected);
            regs.insert(u);
        }
        assert_eq!(one, 1);
        assert_eq!(regs.len(), 15);
        if side == 0 {
            assert_eq!(regs, orbit);
        }
    }
    let p = project(t, 0, &[1, 2, 4, 8]);
    projection(&p);
    for inside in 7..=8 {
        let d = 4 - (26 - inside - 18);
        assert!(expected[d] > inside);
    }
    for line in 1..64 {
        let q = project(&p, 0, &[line << 4]);
        let hist = census(&q);
        assert_eq!(q.len(), 4096);
        assert_eq!(hist[0] + hist[1], 0);
        let mut occ = BTreeMap::new();
        for &m in &q[1..] {
            if dim(m) == 2 {
                for a in candidates(m, 2) {
                    *occ.entry(a).or_insert(0) += 1;
                }
            }
        }
        assert!(occ.values().all(|&d| d <= 2));
    }
    let c2 = |x: usize| x * x.saturating_sub(1) / 2;
    for x in 0..=14 {
        for y in 0..=14 - x {
            assert!(c2(x) + c2(y) + c2(14 - x - y) > 14);
        }
    }
    // Independently enumerate feasible dimensions of quotient restrictions.
    let mut bounds = [0; 2];
    for z in 0..=1 {
        for a in 0..=4 - z {
            for b in 0..=4 - z - a {
                for c in 0..=4 - z - a - b {
                    for d in 0..=4 - z - a - b - c {
                        let parts = [a, b, c, d];
                        if parts.iter().all(|&k| expected[k + z] + k <= 11) {
                            let v =
                                ((1 + parts.iter().map(|k| (1 << k) - 1).sum::<usize>()) << z) - 1;
                            bounds[z] = bounds[z].max(v);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(bounds, [6, 9]);
    let supported = 2 * 26 / 4;
    let total = (15 - supported) * bounds[0] + supported * bounds[1] + 1;
    println!(
        "63 extensions checked, leakage caps {bounds:?}, one side <= {total}, full support <= {supported}"
    );
    total
}
fn main() {
    let t = tensor();
    let g = substitutions(&t);
    assert_eq!(
        census(&t),
        [0, 0, 0, 0, 226, 0, 4145, 6160, 24892, 20320, 9792]
    );
    let leaked = leakage(&t, &g);
    let tight = pricing(&t, 6, 26, 20, &g);
    assert_eq!((leaked, tight), (130, 123));
    let coeff = [1254i64, 446, 234, 101, 47, 15, 5];
    let mut dual = vec![];
    for i in 0i64..=26 {
        let y = 26 - 2 * i;
        let mut vals = vec![1, y];
        for k in 1..6 {
            let n = y * vals[k] - (27 - k as i64) * vals[k - 1];
            assert_eq!(n % (k as i64 + 1), 0);
            vals.push(n / (k as i64 + 1));
        }
        let value = coeff.iter().zip(vals).map(|(c, v)| *c * v).sum::<i64>();
        assert!(value >= 0);
        dual.push(value);
    }
    let mut worst = (0, 0, 0, 0);
    for f in 0..=13 {
        for h in 0..=26 - 2 * f {
            let six = leaked + 13 - 2 * f - h + tight;
            let lhs = coeff[0] + 47 * f as i64 + 15 * h as i64 + 5 * six as i64;
            worst = worst.max((lhs, f, h, six));
        }
    }
    let gap = dual[0] - 1024 * worst.0;
    assert_eq!(dual[0], 3_192_000);
    assert_eq!(worst, (3065, 13, 0, 240));
    assert_eq!(gap, 53_440);
    println!(
        "upper (including 0), W4,W5,W6 = {worst:?}; dual at zero {}, gap {gap}",
        dual[0]
    );
    assert!(gap > 0);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compare_all_binary_three_by_three_matrices() {
        // Generate every short sum first. Neither rank tests nor the candidate
        // filter participate in the reference calculation.
        let pairs = (1..8)
            .flat_map(|x| (1..8).map(move |y| (x << 10) | y))
            .collect::<Vec<Pair>>();
        for modulus in [1, 23] {
            let cost = |p: Pair| (p * p + 33 * p + 7) as u64 % modulus;
            let mut table = BTreeMap::new();
            table.insert([0; 10], (0, 0));
            for d in 1..=3 {
                for (m, (r, c)) in table.clone() {
                    if d != r + 1 {
                        continue;
                    }
                    for &p in &pairs {
                        let next = (d, c + cost(p));
                        let e = table.entry(removed(m, p)).or_insert(next);
                        *e = (*e).min(next);
                    }
                }
            }
            assert_eq!(table.len(), 512);
            for (m, (d, c)) in table {
                assert_eq!(dim(m), d);
                if d != 0 {
                    let offers = candidates(m, d).into_iter().map(|p| (cost(p), p)).collect();
                    assert_eq!(minimum(m, d, offers), c);
                }
            }
        }
    }

    #[test]
    fn prefix_budget_includes_equality_and_zero_prices() {
        assert_eq!(cap(&mut [SCALE, 0, SCALE, SCALE], 2), 3);
        assert_eq!(cap(&mut [1, 0, 1, 0], 0), 2);
        assert_eq!(cap(&mut [0, SCALE, SCALE], 2), 3);
    }
}
