#[allow(dead_code)]
#[path = "core.rs"]
pub mod ss;
use ss::*;
use std::collections::BTreeMap;

pub fn groups(t: &[Term]) -> Vec<Vec<Term>> {
    let mut groups = t.iter().copied().map(|u| vec![u]).collect::<Vec<_>>();
    'again: loop {
        for i in 0..groups.len() {
            for j in i + 1..groups.len() {
                let (f, g) = (&groups[i], &groups[j]);
                if (0..3).any(|a| {
                    rank(f.iter().chain(g).map(|p| p[a]))
                        < rank(f.iter().map(|p| p[a])) + rank(g.iter().map(|p| p[a]))
                }) {
                    let g = groups.remove(j);
                    groups[i].extend(g);
                    continue 'again;
                }
            }
        }
        return groups;
    }
}
// Encode a 10-by-16 matrix in ten row masks.
type Matrix = [u16; 10];
fn outer(u: u16, v: u16) -> Matrix {
    std::array::from_fn(|i| if u >> i & 1 != 0 { v } else { 0 })
}
fn xor(a: &mut Matrix, b: &Matrix) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= *y;
    }
}
#[derive(Clone, Default)]
struct Space(Vec<(usize, u16, Matrix)>);
impl Space {
    fn rem(&self, mut a: Matrix) -> Matrix {
        for (i, p, b) in &self.0 {
            if a[*i] & p != 0 {
                xor(&mut a, b);
            }
        }
        a
    }
    fn add(&mut self, v: Matrix) {
        let v = self.rem(v);
        if let Some(i) = v.iter().position(|&x| x != 0) {
            let p = v[i] & v[i].wrapping_neg();
            for (_, _, b) in &mut self.0 {
                if b[i] & p != 0 {
                    xor(b, &v);
                }
            }
            self.0.push((i, p, v));
        }
    }
    fn delta01(&self, m: Matrix) -> usize {
        let r = self.rem(m);
        if r == [0; 10] {
            return 0;
        }
        let mut other = Space::default();
        for b in 1..1024 {
            other.0.clear();
            for k in 0..16 {
                other.add(self.rem(outer(b, 1 << k)));
            }
            if other.rem(r) == [0; 10] {
                return 1;
            }
        }
        2
    }
    fn key(&self) -> Vec<Matrix> {
        let mut v = self.0.iter().map(|t| t.2).collect::<Vec<_>>();
        v.sort_unstable();
        v
    }
}
fn component_key(t: &[Term]) -> Vec<(u16, Matrix)> {
    let mut m = BTreeMap::new();
    for &[a, b, c] in t {
        xor(m.entry(a).or_insert([0; 10]), &outer(b, c));
    }
    m.into_iter().collect()
}
pub fn pair_minor(gs: &[Model], m: &Matrix) -> Option<[u16; 4]> {
    let image = |x: u16| {
        m.iter()
            .enumerate()
            .fold(0, |p, (i, y)| if x >> i & 1 != 0 { p ^ y } else { p })
    };
    let mut v = vec![];
    for f in 1u16..1024 {
        for g in f + 1..1024 {
            if f ^ g <= g {
                continue;
            }
            v.clear();
            for group in gs {
                if group.iter().any(|t| dot(t[1], f) || dot(t[1], g)) {
                    v.extend(group.iter().map(|t| t[2]));
                }
            }
            let u = image(f);
            let w = image(g);
            let r = rank(v.iter().copied());
            if r > 14 || rank(v.iter().copied().chain([u, w])) != r + 2 {
                continue;
            }
            let h = (1..=u16::MAX)
                .find(|&y| dot(y, u) && !dot(y, w) && v.iter().all(|&x| !dot(x, y)))
                .unwrap();
            let k = (1..=u16::MAX)
                .find(|&y| !dot(y, u) && dot(y, w) && v.iter().all(|&x| !dot(x, y)))
                .unwrap();
            return Some([f, g, h, k]);
        }
    }
    None
}
fn main() {
    use std::collections::BTreeSet;
    let p = primary();
    let group = gl();
    let mut seen = BTreeSet::new();
    let mut env = BTreeSet::new();
    let mut seeds = Vec::new();
    let mut transported = 0;
    let mut base_cases = 0;
    let mut positive = 0;
    for (m, t) in models().iter().enumerate() {
        let mut h = BTreeMap::<u16, usize>::new();
        for v in t {
            *h.entry(v[0]).or_default() += 1;
        }
        for (&x, &n) in &h {
            let q = quotient(t, 0, x);
            let mut s = Space::default();
            let mut e = Space::default();
            let m0 = p[x.trailing_zeros() as usize];
            assert_eq!(evaluate(&q), qtable(p, 0, x));
            for u in &q {
                s.add(outer(u[1], u[2]));
            }
            let mut mr = m0;
            for u in t {
                if u[0] != x && u[0] & (x & x.wrapping_neg()) != 0 {
                    xor(&mut mr, &outer(u[1], u[2]));
                }
            }
            assert_eq!(rank(mr), n);
            assert_eq!(s.delta01(m0), n);
            if n == 1 {
                positive += 1;
                continue;
            }
            assert_eq!(n, 2);
            base_cases += 1;
            let gs = groups(&q);
            let mut sizes = Vec::new();
            for g in &gs {
                sizes.push(g.len());
                assert_eq!(rank(g.iter().map(|u| u[0])), 1);
                for a in 1..=2 {
                    assert_eq!(rank(g.iter().map(|u| u[a])), g.len());
                }
                for u in g {
                    for v in g {
                        e.add(outer(u[1], v[2]));
                    }
                }
            }
            sizes.sort_unstable_by(|x, y| y.cmp(x));
            assert_eq!(sizes.len(), 25);
            assert_eq!(&sizes[..3], &[4, 2, 2]);
            assert_eq!(e.key().len(), 46);
            assert_eq!(e.delta01(m0), 2);
            let minor = pair_minor(&gs, &m0);
            let start = seen.len();
            for &g in &group {
                if act(x, 0, g) != 108 {
                    continue;
                }
                let qg = quotient(
                    &q.iter()
                        .map(|u| std::array::from_fn(|i| act(u[i], i, g)))
                        .collect::<Model>(),
                    0,
                    108,
                );
                assert_eq!(evaluate(&qg), qtable(p, 0, 108));
                transported += 1;
                if seen.insert(component_key(&qg)) {
                    let mut eg = Space::default();
                    for u in &qg {
                        for v in &qg {
                            if u[0] == v[0] {
                                eg.add(outer(u[1], v[2]));
                            }
                        }
                    }
                    env.insert(eg.key());
                    seeds.push(qg);
                }
            }
            println!(
                "Model {} x {} dim {} envelope {} minor {:?} new normalized components {}",
                m + 1,
                x,
                s.key().len(),
                e.key().len(),
                minor,
                seen.len() - start
            );
        }
    }
    let mut missing = BTreeMap::new();
    let mut candidates = vec![None; seeds.len()];
    let mut keys = Vec::new();
    for (i, t) in seeds.iter().enumerate() {
        let mut eg = Space::default();
        for u in t {
            for v in t {
                if u[0] == v[0] {
                    eg.add(outer(u[1], v[2]));
                }
            }
        }
        let mut h = BTreeSet::new();
        for (j, u) in seeds.iter().enumerate() {
            if i == j {
                continue;
            }
            let count = component_key(u)
                .into_iter()
                .filter(|(_, r)| eg.rem(*r) != [0; 10])
                .count();
            if count == 0 {
                assert!(candidates[i].is_none());
                candidates[i] = Some(j);
                h = retained(u, &eg, &group);
            }
            *missing.entry(count).or_insert(0usize) += 1;
        }
        keys.push(h);
    }
    let mut overlap = 0;
    for (i, j) in candidates.iter().enumerate() {
        if let Some(j) = *j {
            assert_eq!(candidates[j], Some(i));
            if i < j {
                overlap += keys[i].intersection(&keys[j]).count();
            }
        }
    }
    println!("Off-diagonal missing component sums {:?}", missing);
    let gl_count = |n: usize| (0..n).fold(1usize, |x, i| x * ((1 << n) - (1 << i)));
    let size = (gl_count(4) / 24) * (gl_count(2) / 2).pow(2);
    println!("Direct positive delta-one {} delta-two {} transports {} normalized components {} envelopes {}",positive,base_cases,transported,seeds.len(),env.len());
    println!(
        "Models per component {} projected witnesses over two axes {} liftable at cap 31 0",
        size,
        seen.len() * size * 105 * 2
    );
    println!(
        "Normalized overlap {} affine fibers per direction {} distinct fibers over two axes {}",
        overlap,
        seen.len() * size - overlap,
        (seen.len() * size - overlap) * 105 * 2
    );
}

use std::collections::BTreeSet;
// Discard any basis choice with a product outside the other component's envelope.
// For the remaining choices compare exact binary RREFs, without hashing.
fn retained(t: &[Term], e: &Space, gl: &[(u16, u16)]) -> BTreeSet<Vec<Matrix>> {
    let mut states = vec![Space::default()];
    for g in groups(t) {
        let n = g.len();
        if n == 1 {
            let v = outer(g[0][1], g[0][2]);
            assert_eq!(e.rem(v), [0; 10]);
            for s in &mut states {
                s.add(v);
            }
            continue;
        }
        let mut next = Vec::new();
        let mut count = 0;
        for &(x, y) in gl {
            if n == 2 && x & 0xffcc != 0x8400 {
                continue;
            }
            let code = |k: usize| (x >> (4 * k)) & 15;
            if (1..n).any(|k| code(k - 1) > code(k)) {
                continue;
            }
            count += 1;
            let col = |m: u16, a: usize| {
                g.iter()
                    .enumerate()
                    .fold(0, |p, (k, t)| if m >> k & 1 != 0 { p ^ t[a] } else { p })
            };
            let products = (0..n)
                .map(|k| outer(col(code(k), 1), col(tr(y) >> (4 * k), 2)))
                .collect::<Vec<_>>();
            if products.iter().any(|&v| e.rem(v) != [0; 10]) {
                continue;
            }
            for s in &states {
                let mut h = s.clone();
                for &v in &products {
                    h.add(v);
                }
                next.push(h);
            }
        }
        assert_eq!(count, if n == 2 { 3 } else { 840 });
        states = next;
    }
    let out = states.iter().map(|s| s.key()).collect::<BTreeSet<_>>();
    assert_eq!(out.len(), states.len());
    out
}

pub fn key_products(t: &[Term]) -> Vec<Matrix> {
    let mut s = Space::default();
    for u in t {
        s.add(outer(u[1], u[2]));
    }
    s.key()
}
