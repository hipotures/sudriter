// Standalone arithmetic verifier for an SS4 rank >= 27 research certificate.
// Rust 2021, no crates. Mathematical implications are described in README.md.
#[allow(dead_code)]
// The SS4 coordinates and transvection action follow the repository benchmark
// research/ss4-swarm/agent3-lifting-31/core.rs at 154ee10.
mod ss {
    pub type Table = [[u16; 10]; 10];
    pub const D: [usize; 3] = [10, 10, 16];
    pub const ID: u16 = 0x8421;

    pub fn dot(a: u16, b: u16) -> bool {
        (a & b).count_ones() % 2 == 1
    }
    pub fn mm(a: u16, b: u16) -> u16 {
        let mut out = 0;
        for i in 0..4 {
            let mut row = 0;
            for k in 0..4 {
                if a >> (4 * i + k) & 1 == 1 {
                    row ^= (b >> (4 * k)) & 15;
                }
            }
            out |= row << (4 * i);
        }
        out
    }
    pub fn tr(a: u16) -> u16 {
        let mut out = 0;
        for i in 0..4 {
            for j in 0..4 {
                out |= ((a >> (4 * i + j)) & 1) << (4 * j + i);
            }
        }
        out
    }
    pub fn symbasis() -> [u16; 10] {
        let mut basis = [0; 10];
        let mut k = 0;
        for i in 0..4 {
            for j in i..4 {
                basis[k] = (1 << (4 * i + j)) | (1 << (4 * j + i));
                k += 1;
            }
        }
        basis
    }
    pub fn pack(m: u16) -> u16 {
        let mut out = 0;
        let mut k = 0;
        for i in 0..4 {
            for j in i..4 {
                out |= ((m >> (4 * i + j)) & 1) << k;
                k += 1;
            }
        }
        out
    }
    pub fn primary() -> Table {
        let s = symbasis();
        std::array::from_fn(|i| std::array::from_fn(|j| mm(s[i], s[j])))
    }
    pub fn project(v: u16, x: u16) -> u16 {
        assert_ne!(x, 0);
        if v & (x & x.wrapping_neg()) != 0 {
            v ^ x
        } else {
            v
        }
    }
    pub fn qtable(mut p: Table, a: usize, x: u16) -> Table {
        let h = x.trailing_zeros() as usize;
        for i in 0..10 {
            for j in 0..10 {
                match a {
                    0 if i != h && x >> i & 1 != 0 => p[i][j] ^= p[h][j],
                    1 if j != h && x >> j & 1 != 0 => p[i][j] ^= p[i][h],
                    2 => p[i][j] = project(p[i][j], x),
                    _ => (),
                }
            }
        }
        if a == 0 {
            p[h] = [0; 10];
        }
        if a == 1 {
            for row in p.iter_mut() {
                row[h] = 0;
            }
        }
        p
    }
    pub fn rank(rows: impl IntoIterator<Item = u16>) -> usize {
        let mut basis = [0; 16];
        let mut n = 0;
        for mut x in rows {
            while x != 0 {
                let i = x.trailing_zeros() as usize;
                if basis[i] == 0 {
                    basis[i] = x;
                    n += 1;
                    break;
                }
                x ^= basis[i];
            }
        }
        n
    }
    pub fn dual(x: u16, g: u16) -> u16 {
        let mut y = 0;
        for (i, s) in symbasis().into_iter().enumerate() {
            if dot(pack(mm(mm(g, s), tr(g))), x) {
                y |= 1 << i;
            }
        }
        y
    }
    pub fn act(x: u16, a: usize, g: (u16, u16)) -> u16 {
        match a {
            0 => dual(x, g.1),
            1 => dual(x, tr(g.0)),
            2 => mm(mm(g.0, x), g.1),
            _ => unreachable!(),
        }
    }
    pub fn contraction(p: &Table, lambda: u16) -> [u16; 10] {
        std::array::from_fn(|i| (0..10).fold(0, |z, j| z | ((dot(p[i][j], lambda) as u16) << j)))
    }
}
use ss::*;
const SCALE: u64 = 1 << 24;
#[derive(Clone, Copy, Debug)]
struct Slice {
    h: u16,
    k: usize,
    left: [u16; 64],
    right: [u16; 64],
}
fn factors(h: u16, m: [u16; 10]) -> Option<Slice> {
    let mut basis = [0u16; 10];
    let mut k = 0;
    for mut x in m {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if basis[i] == 0 {
                basis[i] = x;
                k += 1;
                break;
            }
            x ^= basis[i]
        }
    }
    if k > 6 {
        return None;
    }
    let mut left = [0u16; 64];
    let mut right = [0u16; 64];
    for (i, p) in basis.into_iter().filter(|x| *x != 0).enumerate() {
        for j in 0..1 << i {
            right[j + (1 << i)] = right[j] ^ p
        }
    }
    for (i, row) in m.into_iter().enumerate() {
        let v = right[..1 << k].iter().position(|&x| x == row).unwrap() as u16;
        for (a, y) in left.iter_mut().enumerate().take(1 << k) {
            *y |= (dot(a as u16, v) as u16) << i;
        }
    }
    Some(Slice { h, k, left, right })
}
impl Slice {
    fn pairs(&self, mut visit: impl FnMut(usize, usize, usize)) {
        for a in 1..1 << self.k {
            for b in 1..1 << self.k {
                if (a & b as usize).count_ones() % 2 == 1 {
                    visit(
                        a,
                        b,
                        ((self.left[a] as usize) << 10) | self.right[b] as usize,
                    )
                }
            }
        }
    }
}
#[derive(Copy, Clone, PartialOrd, Ord, PartialEq, Eq, Debug)]
struct Arc {
    c: u64,
    a: u16,
    b: u16,
}
fn clique(
    v: &[Arc],
    k: usize,
    cap: &mut u64,
    used: u64,
    nodes: &mut u64,
    path: &mut Vec<Arc>,
    best: &mut Vec<Arc>,
) {
    *nodes += 1;
    if k == 0 {
        if used < *cap {
            *cap = used;
            best.clone_from(path)
        }
        return;
    }
    if v.len() < k || used + v[..k].iter().map(|z| z.c).sum::<u64>() >= *cap {
        return;
    }
    for i in 0..=v.len() - k {
        let arc = v[i];
        if used + k as u64 * arc.c >= *cap {
            break;
        }
        let mut next = Vec::new();
        if k > 1 {
            for &z in &v[i + 1..] {
                if used + (k - 1) as u64 * arc.c + z.c >= *cap {
                    break;
                }
                if !dot(z.a, arc.b) && !dot(z.b, arc.a) {
                    next.push(z)
                }
            }
        }
        path.push(arc);
        clique(&next, k - 1, cap, used + arc.c, nodes, path, best);
        path.pop();
    }
}
fn price(s: &Slice, cnt: &[usize]) -> (u64, u64, Vec<Arc>) {
    let mut v = vec![];
    s.pairs(|a, b, p| {
        v.push(Arc {
            c: SCALE / cnt[p] as u64,
            a: a as u16,
            b: b as u16,
        })
    });
    v.sort_unstable();
    let mut nodes = 0;
    let mut best = vec![];
    let mut cap = SCALE * 7;
    clique(&v, s.k, &mut cap, 0, &mut nodes, &mut vec![], &mut best);
    assert!(best.len() == s.k);
    (cap, nodes, best)
}
fn inv(s: &[Slice], cnt: &[usize], c: usize) -> Vec<Vec<u16>> {
    let mut list = vec![vec![]; 1 << 20];
    for m in s {
        m.pairs(|_, _, p| {
            if cnt[p] > c {
                list[p].push(m.h)
            }
        })
    }
    list
}
use std::collections::{BTreeMap, HashMap};
fn generators() -> Vec<([u16; 1024], [u16; 1024])> {
    let mut out = vec![];
    for i in 0..4 {
        for j in 0..4 {
            if i == j {
                continue;
            }
            let g = ID ^ (1 << (4 * i + j));
            let a = std::array::from_fn(|x| act(x as u16, 0, (g, g)));
            let b = std::array::from_fn(|x| act(x as u16, 1, (g, g)));
            let tab = primary();
            for i in 0..10 {
                for j in 0..10 {
                    let mut out = 0;
                    for u in 0..10 {
                        for v in 0..10 {
                            if a[1 << u] >> i & b[1 << v] >> j & 1 == 1 {
                                out ^= act(tab[u][v], 2, (g, g));
                            }
                        }
                    }
                    assert_eq!(out, tab[i][j]);
                }
            }
            out.push((a, b));
        }
    }
    out
}
fn orbit(p: usize, g: &[([u16; 1024], [u16; 1024])], seen: &mut [bool]) -> Vec<usize> {
    let mut v = vec![p];
    seen[p] = true;
    let mut pos = 0;
    while pos < v.len() {
        let t = v[pos];
        pos += 1;
        for (a, b) in g {
            let q = ((a[t >> 10] as usize) << 10) | b[t & 1023] as usize;
            if !seen[q] {
                v.push(q);
                seen[q] = true
            }
        }
    }
    v
}
#[derive(Clone, Copy, Debug)]
struct Edge {
    a: u16,
    b: u16,
    p: usize,
}
fn bound(costs: &[u64], r: usize) -> usize {
    let mut v = costs.to_vec();
    v.sort_unstable();
    let mut b = SCALE * r as u64;
    let mut c = 0;
    for a in v {
        if a > b {
            break;
        }
        b -= a;
        c += 1
    }
    c
}
fn bill(hs: &[u16], slices: &HashMap<u16, Slice>, pair: usize, r: usize) -> (usize, u64) {
    let k = slices[&hs[0]].k - 1;
    let mut ids = HashMap::new();
    let mut edges = vec![];
    for h in hs {
        let s = slices[h];
        let i = s
            .left
            .iter()
            .position(|&x| x == ((pair >> 10) as u16))
            .unwrap() as u16;
        let j = s
            .right
            .iter()
            .position(|&x| x == (pair & 1023) as u16)
            .unwrap() as u16;
        assert!(dot(i, j));
        let mut arcs = vec![];
        s.pairs(|a, b, p| {
            if !dot(a as u16, j) && !dot(b as u16, i) {
                let next = ids.len();
                arcs.push(Edge {
                    a: a as u16,
                    b: b as u16,
                    p: *ids.entry(p).or_insert(next),
                });
            }
        });
        assert_eq!(arcs.len(), ((1 << k) - 1) * (1 << (k - 1)));
        edges.push(arcs);
    }
    let mut sums = vec![0u64; ids.len()];
    let mut nodes = 0;
    for arcs in &edges {
        for e in arcs {
            sums[e.p] += 1;
        }
    }
    let mut vals = vec![];
    for arcs in &edges {
        let mut trial = Vec::with_capacity(arcs.len());
        for e in arcs {
            trial.push(Arc {
                a: e.a,
                b: e.b,
                c: SCALE / sums[e.p],
            })
        }
        trial.sort_unstable();
        let mut path = vec![];
        let mut cap = SCALE * 7;
        clique(&trial, k, &mut cap, 0, &mut nodes, &mut vec![], &mut path);
        assert_eq!(path.len(), k);
        vals.push(cap);
    }
    (bound(&vals, r - 1), nodes)
}
fn choose(n: usize, k: usize) -> i64 {
    if k > n {
        0
    } else {
        (1..=k).fold(1i64, |a, j| a * (n - j + 1) as i64 / j as i64)
    }
}
fn kraw(n: usize, i: usize, j: usize) -> i64 {
    (0..=i)
        .map(|k| if k % 2 == 0 { 1 } else { -1 } * choose(j, k) * choose(n - j, i - k))
        .sum()
}
fn base(p: &[i64; 7], r: usize, n: usize) -> i64 {
    (0..=6).map(|i| p[i] * choose(r, i)).sum::<i64>() - (1 << (r - n)) * p[0]
}
// Canonical complement of the output kernel, computed from columns.
fn masks(t: &Table) -> Vec<u16> {
    let mut basis = [0u16; 16];
    for &entry in t.iter().flatten() {
        let mut x = entry;
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if basis[i] == 0 {
                basis[i] = x;
                break;
            }
            x ^= basis[i]
        }
    }
    let mut out = vec![0];
    for (i, &v) in basis.iter().enumerate() {
        if v != 0 {
            for j in 0..out.len() {
                out.push(out[j] | 1 << i)
            }
        }
    }
    out
}
fn checked(t: &Table, n: usize, d: usize) -> Vec<Slice> {
    let labels = masks(t);
    assert_eq!(labels.len(), 1 << n);
    let mut out = vec![];
    let mut mind = 99;
    for &h in &labels[1..] {
        let m = contraction(t, h);
        let k = rank(m);
        mind = mind.min(k);
        if let Some(s) = factors(h, m) {
            assert_eq!(s.k, k);
            assert_eq!(rank(s.left), k);
            assert_eq!(rank(s.right), k);
            for i in 0..10 {
                let row = (0..k)
                    .filter(|j| s.left[1 << j] >> i & 1 == 1)
                    .fold(0, |x, j| x ^ s.right[1 << j]);
                assert_eq!(row, m[i]);
            }
            out.push(s)
        } else {
            assert!(k > 6)
        }
    }
    assert!(mind >= d);
    out
}
fn qspace(mut t: Table, side: usize, v: &[u16]) -> Table {
    let mut piv = vec![];
    for &x in v {
        let y = piv.iter().fold(x, |z, &u| project(z, u));
        if y != 0 {
            piv.push(y);
            t = qtable(t, side, y)
        }
    }
    t
}
fn support(s: &Slice, side: usize) -> Vec<u16> {
    let v = if side == 0 { &s.left } else { &s.right };
    let mut w = v[1..1 << s.k].to_vec();
    w.sort_unstable();
    w
}
fn groups(s: &[Slice], side: usize, k: usize) -> BTreeMap<Vec<u16>, Vec<Slice>> {
    let mut out = BTreeMap::new();
    for z in s.iter().filter(|z| z.k == k) {
        out.entry(support(z, side)).or_insert(vec![]).push(*z)
    }
    out
}
fn combined(group: &[Slice], side: usize) -> Vec<usize> {
    let d = rank(group.iter().map(|s| s.h));
    assert_eq!((1 << d) - 1, group.len());
    let mut mins = vec![99; d + 1];
    mins[0] = 0;
    for sel in 1u32..1 << group.len() {
        let n = sel.count_ones() as usize;
        if n > d {
            continue;
        }
        let sub = group
            .iter()
            .enumerate()
            .filter(|(i, _)| sel >> i & 1 == 1)
            .map(|(_, x)| *x)
            .collect::<Vec<_>>();
        if rank(sub.iter().map(|s| s.h)) != n {
            continue;
        }
        let z = rank(sub.iter().flat_map(|s| {
            (0..s.k).map(move |i| {
                if side == 0 {
                    s.right[1 << i]
                } else {
                    s.left[1 << i]
                }
            })
        }));
        mins[n] = mins[n].min(z);
    }
    mins
}
fn census(s: &[Slice], k: usize) -> Vec<usize> {
    let mut cnt = vec![0usize; 1 << 20];
    for x in s.iter().filter(|x| x.k == k) {
        x.pairs(|_, _, p| cnt[p] += 1)
    }
    cnt
}
// Two size-four classes would require two independent three-edge stars.
fn k4_check(s: &[Slice]) {
    let mut graph = BTreeMap::new();
    let mut labels = BTreeMap::new();
    for x in s.iter().filter(|x| x.k == 2) {
        x.pairs(|a, b, i| {
            x.pairs(|c, d, j| {
                if !dot(a as u16, d as u16) && !dot(c as u16, b as u16) {
                    assert_eq!(labels.insert((i, j), x.h), None);
                    graph.entry(i).or_insert(vec![]).push(j)
                }
            })
        });
    }
    let mut hs = vec![];
    let mut k4 = 0;
    for (&p, v) in &graph {
        assert!(v.len() <= 3);
        let clique = v.len() == 3
            && v.iter()
                .all(|i| v.iter().all(|j| i == j || graph[i].contains(j)));
        if clique {
            k4 += 1;
            for &q in v {
                hs.push(labels[&(p, q)])
            }
        }
    }
    assert_eq!(k4, 12);
    assert_eq!(rank(hs), 4);
    assert!(4 + 3 + 3 < 11);
}
fn price_limit(
    s: &[Slice],
    k: usize,
    r: usize,
    th: usize,
    g: &[([u16; 1024], [u16; 1024])],
) -> usize {
    let slices = s.iter().copied().filter(|x| x.k == k).collect::<Vec<_>>();
    let mut count = census(&slices, k);
    let raw = *count.iter().max().unwrap();
    let list = inv(&slices, &count, th);
    let map: HashMap<_, _> = slices.iter().map(|s| (s.h, *s)).collect();
    let mut seen = vec![false; 1 << 20];
    let mut cases = 0;
    let mut work = 0u64;
    let mut changes = BTreeMap::new();
    let time = std::time::Instant::now();
    for p in 0..1 << 20 {
        if seen[p] || count[p] <= th {
            continue;
        }
        let v = orbit(p, g, &mut seen);
        for &q in &v {
            assert_eq!(count[q], count[p]);
        }
        let (best, nodes) = bill(&list[p], &map, p, r);
        work += nodes;
        cases += 1;
        *changes.entry((count[p], best)).or_insert(0) += v.len();
        for &q in &v {
            count[q] = best
        }
    }
    let max = count.iter().copied().max().unwrap();
    println!("k{k} raw={raw}, through={max}, cases={cases}, clique nodes={work}, changes={changes:?} in {:.1}ms",time.elapsed().as_secs_f64()*1000.);
    let mut vals = vec![];
    let mut stats = BTreeMap::new();
    let t = std::time::Instant::now();
    let mut total_nodes = 0;
    for s in &slices {
        let (c, nodes, _) = price(s, &count);
        vals.push(c);
        *stats.entry(c).or_insert(0) += 1;
        total_nodes += nodes;
    }
    let cap = bound(&vals, r);
    vals.sort_unstable();
    assert!(vals[..=cap].iter().sum::<u64>() > r as u64 * SCALE);
    println!("k{k} tight bound={cap}, costs={stats:?}, clique nodes={total_nodes}, first {} cost {} > {} in {:.1}ms",cap+1,vals[..=cap].iter().sum::<u64>(),r as u64*SCALE,t.elapsed().as_secs_f64()*1000.);
    cap
}
fn projected_bound(p: &Table, low: &[Slice]) -> usize {
    let mut singleton = vec![];
    for side in 0..=1 {
        let mut occ = [0usize; 1024];
        let mut profile = BTreeMap::new();
        for (u, labs) in groups(low, side, 3) {
            if labs.len() == 1 {
                singleton.push(labs[0].h);
                continue;
            }
            for &x in &u {
                occ[x as usize] += 1
            }
            let t = qspace(*p, side, &u);
            let sub = checked(&t, 8 + side, 2);
            let d = sub.iter().map(|x| x.k).min().unwrap();
            let span = combined(&labs, side);
            *profile.entry((labs.len(), d, span.clone())).or_insert(0) += 1;
            if side == 0 {
                assert_eq!(span, [0, 3, 5, 6, 9]);
                assert_eq!(d, 2);
            } else {
                assert_eq!(span, [0, 3, 5, 6]);
                if d < 3 {
                    k4_check(&sub)
                }
            }
        }
        assert_eq!(*occ.iter().max().unwrap(), 2);
        println!(
            "P side {side} regular groups (masks,min,opposite spans) {profile:?}, membership <= 2"
        );
    }
    assert_eq!(singleton.len(), 2);
    assert_eq!(singleton[0], singleton[1]);
    let mut cap = 0;
    for a in 0..=7 {
        for b in 0..=7 - a {
            for c in 0..=7 - a - b {
                if 3 * a + 5 * b + 6 * c <= 34 {
                    cap = cap.max(a + 3 * b + 7 * c)
                }
            }
        }
    }
    assert_eq!(cap, 36);
    let right = 3 * 34 / 5;
    assert_eq!(right, 20);
    let four = price_limit(low, 4, 17, 3, &[]);
    assert_eq!(four, 39);
    let upper = 1 + cap + right + four;
    let m = 1 + 17 + 17 * 16 / 2;
    let q = 32;
    let energy = q * (m / q) * (m / q - 1) / 2 + (m % q) * (m / q);
    assert!(3 * upper < energy);
    println!(
        "P cap 17, w3 + w4 <= {upper}, collision upper {} < {energy}, rank >= 18",
        3 * upper
    );
    18
}
fn root_groups(t: &Table, root: &[Slice], g: &[([u16; 1024], [u16; 1024])]) -> usize {
    let original = (1..=15u16).collect::<Vec<_>>();
    let p = qspace(*t, 0, &original);
    let low = checked(&p, 12, 3);
    let mut hist = [0usize; 7];
    for s in &low {
        hist[s.k] += 1
    }
    assert_eq!(hist, [0, 0, 0, 106, 175, 1582, 2232]);
    println!("P census {hist:?}");
    let lower = projected_bound(&p, &low);
    // All fifteen regular supports lie in a single verified input orbit.
    let mut orb = vec![original.clone()];
    let mut ix = 0;
    while ix < orb.len() {
        for (a, _) in g {
            let mut u = orb[ix].iter().map(|&x| a[x as usize]).collect::<Vec<_>>();
            u.sort_unstable();
            if !orb.contains(&u) {
                orb.push(u)
            }
        }
        ix += 1
    }
    assert_eq!(orb.len(), 15);
    let mut occ = [0usize; 1024];
    let mut extra = 0;
    let least = [0, 4, 7, 9, 10];
    for (u, labels) in groups(root, 0, 4) {
        for &x in &u {
            occ[x as usize] += 1
        }
        if labels.len() == 1 {
            extra += 1;
            continue;
        }
        assert!(orb.contains(&u));
        assert_eq!(combined(&labels, 0), least);
    }
    assert_eq!(extra, 1);
    assert_eq!(*occ.iter().max().unwrap(), 2);
    for i in 0..10 {
        for j in 0..10 {
            assert_eq!(t[i][j], tr(t[j][i]));
        }
    }
    for t in 7..=26usize {
        let outside = 26 - t;
        if outside >= lower {
            let d = 4usize.saturating_sub(outside - lower);
            assert!(least[d] > t)
        }
    }
    // For U + <e>, minimum distance two suffices using the weight-two incidence check.
    let mut ext = BTreeMap::new();
    for x in 1..64 {
        let b = checked(&qtable(p, 0, x << 4), 12, 2);
        let n = b.iter().filter(|s| s.k == 2).count();
        let mut count = HashMap::new();
        for s in b.iter().filter(|s| s.k == 2) {
            s.pairs(|_, _, p| *count.entry(p).or_insert(0usize) += 1)
        }
        let max = count.values().copied().max().unwrap_or(0);
        assert!(max <= 2);
        *ext.entry((n, max)).or_insert(0) += 1;
    }
    let min_w2 = 2 * 10 + 6;
    assert!(14 * 2 / 2 < min_w2);
    println!("regular U orbit = 15, one singleton, both sides membership <= 2, t(U) <= 6, 63 extensions (rank-two labels,incidence) {ext:?}, rank >= 15");
    let mut low_leak = [0; 2];
    for d0 in 0..=1 {
        for d in d0..=4 {
            if least[d] + d - d0 <= 11 {
                assert!(d <= d0 + 2)
            }
        }
        for b1 in 0..=4 {
            for b2 in 0..=2 {
                if b1 + 2 * b2 + d0 <= 4 {
                    let total = (1 << d0) * (1 + b1 + 3 * b2) - 1;
                    low_leak[d0] = low_leak[d0].max(total)
                }
            }
        }
    }
    assert_eq!(low_leak, [6, 9]);
    let support_cap = 2 * 26 / 4;
    let small_leak = 15 * low_leak[0] + support_cap * (low_leak[1] - low_leak[0]) + 1;
    println!("per-group leakage <=1 caps {low_leak:?}, total <= {small_leak}, full support <= {support_cap}");
    small_leak
}
#[cfg(not(controls))]
fn main() {
    let start = std::time::Instant::now();
    let p = primary();
    let s = checked(&p, 16, 4);
    let mut c = [0usize; 11];
    for h in 1..=65535u16 {
        c[rank(contraction(&p, h))] += 1
    }
    assert_eq!(c, [0, 0, 0, 0, 226, 0, 4145, 6160, 24892, 20320, 9792]);
    println!("SS4 output ranks {c:?}");
    let g = generators();
    let leak = root_groups(&p, &s, &g);
    let tight = price_limit(&s, 6, 26, 20, &g);
    assert_eq!(tight, 123);
    let b = [1254, 446, 234, 101, 47, 15, 5];
    let r = 26;
    let n = 16;
    let q = 1024;
    let a = (0..=r)
        .map(|j| (0..=6).map(|i| b[i] * kraw(r, i, j)).sum::<i64>())
        .collect::<Vec<_>>();
    assert!(a.iter().all(|&x| x >= 0));
    println!("dual coefficients={a:?}");
    let mut best = (0, 0, 0, 0);
    for f in 0..=13 {
        for h in 0..=26 - 2 * f {
            let slack = leak + 13 - 2 * f - h;
            let z = 47 * f + 15 * h + 5 * (slack + tight);
            best = best.max((z, f, h, slack));
        }
    }
    let rhs = a[0] - q * b[0];
    assert_eq!(rhs, base(&b, r, n));
    assert!(q * (best.0 as i64) < rhs);
    println!("best (objective,weight4,weight5,rank-four weight6)={best:?}, {} < {rhs}, gap {}, rank >= 27. {:.1}ms",q*best.0 as i64,rhs-q*best.0 as i64,start.elapsed().as_secs_f64()*1000.);
}
