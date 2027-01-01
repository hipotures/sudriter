use std::fs::File;
use std::io::{BufWriter, Write};
type Mask = usize;
const MAX: usize = 16;
#[derive(Clone, Copy, Debug, Default)]
struct Mat([Mask; MAX]);
impl Mat {
    fn add(&mut self, mut x: Mask) -> bool {
        while x > 0 {
            let b = &mut self.0[x.trailing_zeros() as usize];
            if *b == 0 {
                *b = x;
                return true;
            }
            x ^= *b;
        }
        false
    }
    fn span(&self) -> Vec<Mask> {
        let mut v = vec![0];
        for &x in &self.0 {
            if x != 0 {
                for i in 0..v.len() {
                    v.push(v[i] ^ x)
                }
            }
        }
        v
    }
    fn rank(&self) -> usize {
        let mut base = Mat::default();
        self.0.iter().filter(|&&x| base.add(x)).count()
    }
    fn transpose(&self) -> Mat {
        let mut m = Mat::default();
        for (i, &x) in self.0.iter().enumerate() {
            let mut t = x;
            while t > 0 {
                m.0[t.trailing_zeros() as usize] |= 1 << i;
                t &= t - 1;
            }
        }
        m
    }
    fn quotient(&self, x: usize, y: usize) -> Mat {
        let mut m = Mat::default();
        for (i, &row) in self.0.iter().enumerate() {
            let mut t = qvec(1 << i, x);
            while t > 0 {
                m.0[t.trailing_zeros() as usize] ^= qvec(row, y);
                t &= t - 1
            }
        }
        m
    }
    // Return a,b,lambda with a in the column space, b in the row space, lambda = b^T M^- a.
    fn pairs(&self) -> Vec<(Mask, Mask, bool)> {
        let mut cols = Mat::default();
        let mut inv = Mat::default();
        for (i, &v) in self.transpose().0.iter().enumerate() {
            let (mut a, mut u) = (v, 1 << i);
            while a != 0 {
                let p = a.trailing_zeros() as usize;
                if cols.0[p] == 0 {
                    cols.0[p] = a;
                    inv.0[p] = u;
                    break;
                }
                a ^= cols.0[p];
                u ^= inv.0[p];
            }
        }
        let mut rows = Mat::default();
        for &v in &self.0 {
            rows.add(v);
        }
        let mut vecs = vec![(0, 0)];
        for (&a, &u) in cols.0.iter().zip(inv.0.iter()) {
            if a != 0 {
                for i in 0..vecs.len() {
                    vecs.push((vecs[i].0 ^ a, vecs[i].1 ^ u))
                }
            }
        }
        let mut out = vec![];
        for b in rows.span().into_iter().skip(1) {
            for &(a, u) in &vecs[1..] {
                out.push((a, b, (b & u).count_ones() % 2 == 1));
            }
        }
        out
    }
}
fn qvec(mut a: Mask, x: Mask) -> Mask {
    if x == 0 {
        return a;
    }
    let p = x & x.wrapping_neg();
    if a & p != 0 {
        a ^= x
    }
    (a & (p - 1)) | ((a >> 1) & !(p - 1))
}
#[derive(Clone)]
struct Tensor {
    dim: [usize; 3],
    slices: [Mat; MAX],
}
impl Tensor {
    fn ss4() -> Self {
        let mut basis = vec![];
        for i in 0..4 {
            for j in i..4 {
                basis.push((1usize << (4 * i + j)) | (1usize << (4 * j + i)));
            }
        }
        let mut slices = [Mat::default(); MAX];
        for (a, &x) in basis.iter().enumerate() {
            for (b, &y) in basis.iter().enumerate() {
                for c in 0..16 {
                    for k in 0..4 {
                        slices[c].0[a] ^=
                            ((x >> (4 * (c / 4) + k)) & (y >> (4 * k + c % 4)) & 1) << b;
                    }
                }
            }
        }
        Tensor {
            dim: [10, 10, 16],
            slices,
        }
    }
    fn quotient(&self, x: Mask, y: Mask) -> Self {
        let [a, b, c] = self.dim;
        Tensor {
            dim: [a - (x != 0) as usize, b - (y != 0) as usize, c],
            slices: self.slices.map(|m| m.quotient(x, y)),
        }
    }
    fn rotate(&self) -> Self {
        let [a, b, c] = self.dim;
        let mut slices = [Mat::default(); MAX];
        for i in 0..a {
            for j in 0..b {
                for k in 0..c {
                    slices[i].0[j] |= ((self.slices[k].0[i] >> j) & 1) << k;
                }
            }
        }
        Tensor {
            dim: [b, c, a],
            slices,
        }
    }
    fn masks(&self) -> Vec<Mat> {
        let mut res = Vec::with_capacity(1 << self.dim[2]);
        res.push(Mat::default());
        for v in &self.slices[..self.dim[2]] {
            for i in 0..res.len() {
                let mut m = res[i];
                for j in 0..self.dim[0] {
                    m.0[j] ^= v.0[j]
                }
                res.push(m)
            }
        }
        res
    }
}
#[derive(Clone, Copy, Default)]
struct Hit {
    raw: [usize; 5],
    tight: [usize; 5],
}
fn rank(v: impl IntoIterator<Item = usize>) -> usize {
    let mut m = Mat::default();
    v.into_iter().filter(|&x| m.add(x)).count()
}
fn qmask(i: usize, k: usize) -> usize {
    i & ((1 << k) - 1)
}
fn bits(mut x: usize) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if x == 0 {
            None
        } else {
            let i = x.trailing_zeros() as usize;
            x &= x - 1;
            Some(i)
        }
    })
}
fn parity(x: usize) -> usize {
    x.count_ones() as usize % 2
}
fn vec_image(x: usize, v: &[usize]) -> usize {
    bits(x).fold(0, |s, i| s ^ v[i])
}
fn sym_product(u: usize, v: usize) -> usize {
    let mut x = 0;
    let mut k = 0;
    for i in 0..4 {
        for j in i..4 {
            let mut b = (u >> i) & (v >> j) & 1;
            if i != j {
                b ^= (u >> j) & (v >> i) & 1
            }
            x |= b << k;
            k += 1;
        }
    }
    x
}
fn action(g: &[usize]) -> Vec<usize> {
    let mut v = vec![];
    for i in 0..4 {
        for j in i..4 {
            v.push(sym_product(g[i], g[j]))
        }
    }
    v
}
// On A and B the two actions are G and G^{-T}, applied to both
// arguments of a bilinear form u^T S v. Stabilize the first quotient.
fn orbits(x: usize, axis: usize) -> Vec<Vec<usize>> {
    let mut group = vec![];
    for id in 0usize..65536 {
        let g: [usize; 4] = std::array::from_fn(|i| (id >> (4 * i)) & 15);
        if rank(g) != 4 {
            continue;
        }
        let a = action(&g);
        if vec_image(x, &a) != x {
            continue;
        }
        if axis == 0 {
            group.push(a)
        } else {
            let dual: Vec<_> = (0..4)
                .map(|k| {
                    (1..16)
                        .find(|&v| (0..4).all(|i| parity(g[i] & v) == (i == k) as usize))
                        .unwrap()
                })
                .collect();
            group.push(action(&dual))
        }
    }
    let mut seen = vec![false; 1 << (10 - (axis == 0) as usize)];
    let mut ans = vec![];
    for y in 1..seen.len() {
        if seen[y] {
            continue;
        }
        let mut orbit = vec![];
        for g in &group {
            let z = if axis == 0 {
                let u = (y & (x - 1)) | ((y & !(x - 1)) << 1);
                qvec(vec_image(u, g), x)
            } else {
                vec_image(y, g)
            };
            assert!(z > 0);
            orbit.push(z)
        }
        orbit.sort_unstable();
        orbit.dedup();
        for &z in &orbit {
            assert!(!seen[z]);
            seen[z] = true;
        }
        ans.push(orbit)
    }
    ans
}

fn subspaces(n: usize, masks: &[usize]) -> Vec<Vec<usize>> {
    // Enumerate all additive subspaces contained in the given set plus 0.
    fn extend(span: &mut Vec<usize>, list: &[usize], marked: &[bool], out: &mut Vec<Vec<usize>>) {
        let size = span.len();
        for &h in list {
            if h <= span[size - 1] || !span.iter().all(|&x| h ^ x >= h && marked[h ^ x]) {
                continue;
            }
            for i in 0..size {
                span.push(span[i] ^ h)
            }
            out.push(span[1..].to_vec());
            extend(span, list, marked, out);
            span.truncate(size)
        }
    }
    let mut marked = vec![false; 1 << n];
    for &h in masks {
        marked[h] = true
    }
    let mut ans = vec![];
    extend(&mut vec![0], masks, &marked, &mut ans);
    ans.sort_by_key(|s| std::cmp::Reverse(s.len()));
    ans
}
fn maximal(v: &[Vec<usize>]) -> Vec<&Vec<usize>> {
    let mut ans: Vec<&Vec<usize>> = vec![];
    for s in v {
        if !ans.iter().any(|t| s.iter().all(|x| t.contains(x))) {
            ans.push(s)
        }
    }
    ans
}
fn active(masks: &[Mat], sub: &[usize]) -> usize {
    let mut a = Mat::default();
    let mut b = a;
    for &h in sub {
        for y in masks[h].0 {
            b.add(y);
        }
        for x in masks[h].transpose().0 {
            a.add(x);
        }
    }
    a.rank().max(b.rank()).max((sub.len() + 1).ilog2() as usize)
}
fn short_loss(masks: &[Mat], groups: &[Vec<usize>], k: usize) -> usize {
    // Greedy lower bound on words heavier than k from short subcodes.
    let mut cuts: Vec<_> = groups
        .iter()
        .filter_map(|s| {
            let l = active(masks, s);
            if l <= k {
                return None;
            }
            let loss = s.len().saturating_sub((s.len() / 2) * l / (l - k));
            (loss > 0).then_some((s, loss))
        })
        .collect();
    let mut total = 0;
    while let Some((i, _)) = cuts.iter().enumerate().max_by_key(|(_, p)| p.1) {
        let (s, loss) = cuts.swap_remove(i);
        if loss == 0 {
            break;
        }
        total += loss;
        for (t, c) in &mut cuts {
            *c = c.saturating_sub(t.iter().filter(|h| s.contains(h)).count())
        }
    }
    total
}
// In a code of minimum distance at least two, weight-two words form
// disjoint complete graphs on equal nonzero parity-check columns.
fn weight2_limit(masks: &[Mat], groups: &[Vec<usize>], low: &[usize]) -> usize {
    let span = rank(low.iter().copied());
    if low.len() != (1 << span) - 1 {
        // A clique of order three forces a dependent triple, even if
        // the set of rank-two masks does not fill its linear span.
        // For a nonclosed set we retain only the trivial word count.
        return low.len() - short_loss(masks, groups, 2);
    }
    // Now all nonzero sums of weight-two labels have rank two, even
    // when the sum of the corresponding words has larger weight.
    let class = groups
        .iter()
        .filter_map(|s| {
            let size = (s.len() + 1).ilog2() as usize + 1;
            (active(masks, s) <= size).then_some(size)
        })
        .max()
        .unwrap_or(1);
    let mut cap = class * span / 2;
    if low.len() == (1 << span) - 1 && span > 0 {
        // If the weight-two words span all low masks, the union of
        // their classes must cover at least active(masks,low) positions.
        // For each component on a vertices, choose(a,2) <= (a-1)
        // + class*(a-2)/2. Sum a-2 <= 2*span - active.
        let need = active(masks, low);
        let full = if need <= 2 * span {
            span + class * (2 * span - need) / 2
        } else {
            0
        };
        cap = cap.min(full.max(class * (span - 1) / 2));
    }
    cap.min(low.len() - short_loss(masks, groups, 2))
}

fn support_rank(t: &Tensor, high: Mat, axis: usize) -> usize {
    let mut coeff = [[0; MAX]; MAX];
    for k in 0..t.dim[2] {
        let s = if axis == 0 {
            t.slices[k].transpose()
        } else {
            t.slices[k]
        };
        for (i, &v) in s.0.iter().enumerate() {
            let mut u = v;
            for j in 0..MAX {
                if (u >> j) & 1 != 0 {
                    u ^= high.0[j]
                }
            }
            for j in bits(u) {
                coeff[i][j] |= 1 << k;
            }
        }
    }
    rank(coeff.into_iter().flatten())
}
fn tight_cap(t: &Tensor, r: usize, hits: &[(usize, Hit)], d: usize) -> usize {
    let mut list: Vec<_> = hits
        .iter()
        .filter_map(|(id, h)| {
            let m = h.tight[d];
            (m > 0).then_some((m, *id))
        })
        .collect();
    list.sort_unstable();
    let mut a = Mat::default();
    let mut b = a;
    let mut sum = 0;
    while let Some((v, _)) = list.last().copied() {
        while list.last().is_some_and(|p| p.0 == v) {
            let id = list.pop().unwrap().1;
            a.add(id >> t.dim[1]);
            b.add(qmask(id, t.dim[1]));
        }
        let limit = r.saturating_sub(support_rank(t, a, 0).max(support_rank(t, b, 1)));
        sum += limit * (v - list.last().map_or(0, |p| p.0));
    }
    sum / d
}
struct Profile {
    hist: [usize; 17],
    low: [Vec<usize>; 5],
    hits: Vec<(usize, Hit)>,
    raw: [usize; 5],
    tight: [usize; 5],
}
fn profile(t: &Tensor, masks: &[Mat], cross_check: bool) -> Profile {
    let [a, b, _] = t.dim;
    let mut hist = [0; 17];
    let mut hits = vec![];
    let mut lookup = vec![0usize; 1 << (a + b)];
    let mut raw = [0; 5];
    let mut tight = raw;
    let mut low: [Vec<usize>; 5] = std::array::from_fn(|_| vec![]);
    for (h, m) in masks.iter().enumerate().skip(1) {
        let d = m.rank();
        hist[d] += 1;
        if d <= 4 {
            low[d].push(h);
            for (x, y, drop) in m.pairs() {
                if cross_check {
                    let mut alt = *m;
                    for i in bits(x) {
                        alt.0[i] ^= y
                    }
                    assert_eq!(alt.rank() + 1 == d, drop);
                }
                let id = (x << b) | y;
                if lookup[id] == 0 {
                    hits.push((id, Hit::default()));
                    lookup[id] = hits.len()
                }
                let v = &mut hits[lookup[id] - 1].1;
                v.raw[d] += 1;
                v.tight[d] += drop as usize;
                raw[d] = raw[d].max(v.raw[d]);
                tight[d] = tight[d].max(v.tight[d]);
            }
        }
    }
    Profile {
        hist,
        low,
        hits,
        raw,
        tight,
    }
}
fn energy(errors: usize, q: usize) -> usize {
    let x = errors / q;
    x * errors - q * (x * (x + 1) / 2)
}
struct Bounds {
    caps: [usize; 5],
    loss: usize,
    tight: [usize; 5],
    need: usize,
    simple: usize,
    upper: usize,
    split: i64,
    dl: i128,
}
// Separate double errors meeting occupied singleton syndromes.
// Returns lower minus upper. A positive value excludes the proposed r.
fn split_margin(r: usize, n: usize, caps: &[usize; 5]) -> i64 {
    let p = (r * (r - 1) / 2) as i64;
    let q = 1i64 << (r - n);
    let r = r as i64;
    let tri = |x: i64| x * (x + 1) / 2;
    let mut bestcase = i64::MAX;
    for w in 0..=(caps[2] as i64).min(p) {
        let w3max = caps[3] as i64 - w;
        let mut cut = i64::MIN;
        for k in 0..=r + 1 {
            for j in 0..=k {
                let lower = k * (p - w) - tri(k) * (q - 1)
                    + (tri(k) - tri(j)) * (r - w).max(0)
                    + tri(w - 1);
                let upper = (r - 2) * w + 3 * (caps[4] as i64 - w + (k - j - 1).max(0) * w3max);
                cut = cut.max(lower - upper);
            }
        }
        bestcase = bestcase.min(cut)
    }
    bestcase
}
fn choose(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    (1..=k).fold(1, |b, i| b * ((n - i + 1) as i128) / (i as i128))
}
fn dl_margin(r: usize, n: usize, hist: &[usize; 17], caps: &[usize; 5]) -> i128 {
    // Exact Krawtchouk transform of a nonnegative function on dual weights.
    // The binomial term charges every rank up through min(10,r).
    let s = r.min(10);
    let poly = |j: usize| {
        let x = (r + r % 2) as i128 - 2 * j as i128;
        (1i128 << 20) * (x * x - 16) * (x * x - 36) + (1i128 << s) * choose(r - j, s)
    };
    let mut beta = vec![0; r + 1];
    for w in 0..=r {
        for j in 0..=r {
            let mut k = 0;
            for a in 0..=j.min(w) {
                k += if a % 2 == 0 { 1 } else { -1 } * choose(w, a) * choose(r - w, j - a);
            }
            assert!(poly(j) >= 0);
            beta[w] += k * poly(j);
        }
        assert_eq!(beta[w] % (1 << r), 0);
        beta[w] >>= r;
    }
    for k in (1..r).rev() {
        beta[k] = beta[k].max(beta[k + 1]);
    }
    let mut value = beta[0] + ((1i128 << n) - 1) * beta[r];
    for k in 1..r {
        let cap = if k <= 4 {
            caps[k]
        } else {
            hist[1..=k.min(MAX)].iter().sum()
        };
        value += (beta[k] - beta[k + 1]) * (cap as i128);
    }
    poly(0) - (value << (r - n))
}
fn bounds(t: &Tensor, masks: &[Mat], p: &Profile, r: usize) -> Bounds {
    let n = t.dim[2];
    let h = &p.hist;
    assert!(r >= n && h[0] == 0 && r >= 3);
    let mut tight = [0; 5];
    for d in 1..=4 {
        tight[d] = h[d].min(tight_cap(t, r, &p.hits, d))
    }
    let low: Vec<usize> = p.low[1..=3].concat();
    let loss = short_loss(masks, &subspaces(n, &low), 4);
    let mut caps = [
        0,
        tight[1],
        h[1] + tight[2],
        h[1] + h[2] + tight[3],
        low.len() - loss + tight[4],
    ];
    if h[1] == 0 {
        caps[2] = caps[2].min(weight2_limit(masks, &subspaces(n, &p.low[2]), &p.low[2]))
    }
    for i in (1..4).rev() {
        caps[i] = caps[i].min(caps[i + 1])
    }
    let need = energy(1 + r + r * (r - 1) / 2, 1 << (r - n));
    let simple = 3 * (low.len() + h[4].min(r * p.tight[4] / 4))
        + (r - 3) * (h[1] + h[2].min(r * p.tight[2] / 2));
    let upper = 3 * caps[4] + (r - 3) * caps[2];
    let split = if h[1] == 0 {
        split_margin(r, n, &caps)
    } else {
        i64::MIN
    };
    let dl = dl_margin(r, n, h, &caps);
    Bounds {
        caps,
        loss,
        tight,
        need,
        simple,
        upper,
        split,
        dl,
    }
}
