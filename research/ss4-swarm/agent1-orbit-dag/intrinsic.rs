mod common;
use common::*;
use std::collections::BTreeMap;
use std::io::Write;
type Color = u64;
fn mix(mut x: Color) -> Color {
    x = x.wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}
fn transform(c: &mut [Color]) {
    let mut n = 1;
    while n < c.len() {
        for chunk in c.chunks_exact_mut(2 * n) {
            let (l, r) = chunk.split_at_mut(n);
            for (p, q) in l.iter_mut().zip(r) {
                (*p, *q) = (p.wrapping_add(*q), p.wrapping_sub(*q));
            }
        }
        n *= 2;
    }
}
// A collision of the finite colors can only increase the candidate set.
fn colors(s: State, a: usize, steps: usize) -> Vec<Color> {
    let left = basis(&s.0[a]);
    let right = basis(&s.0[1 - a])
        .into_iter()
        .map(unpack)
        .collect::<Vec<_>>();
    let mut c = (0..1 << left.len())
        .map(|x| {
            let p = unpack(expand(x, &left));
            let k = rank(right.iter().map(|&r| mul(p, r)));
            mix(k as u64)
        })
        .collect::<Vec<_>>();
    for _ in 0..steps {
        let mut h = c.clone();
        transform(&mut h);
        for x in &mut h {
            *x = x.wrapping_mul(*x);
        }
        transform(&mut h);
        for (x, y) in c.iter_mut().zip(h) {
            *x = mix(*x ^ y);
        }
    }
    c
}
fn sig(s: State) -> [u64; 2] {
    [0, 1].map(|a| {
        let mut c = colors(s, a, 2);
        c.sort_unstable();
        c.iter().fold(0, |t, &x| mix(t ^ x))
    })
}
struct Maps<'a> {
    src: &'a [Color],
    dst: &'a [Color],
    basis: Vec<D>,
    buckets: &'a BTreeMap<Color, Vec<D>>,
    source: Vec<D>,
    target: Vec<D>,
    count: usize,
}
impl Maps<'_> {
    fn walk<F: FnMut(&[D], &[D])>(&mut self, i: usize, visit: &mut F, limit: usize) {
        if i == self.basis.len() {
            self.count += 1;
            visit(&self.source, &self.target);
            return;
        }
        let x = self.basis[i];
        let n = self.source.len();
        for j in 0..n {
            self.source.push(self.source[j] ^ x);
        }
        if let Some(options) = self.buckets.get(&self.src[x as usize]) {
            for &y in options {
                if self.count >= limit {
                    break;
                }
                let good = (0..n).all(|j| {
                    self.src[self.source[n + j] as usize] == self.dst[(self.target[j] ^ y) as usize]
                });
                if !good || self.target.contains(&y) {
                    continue;
                }
                for j in 0..n {
                    self.target.push(self.target[j] ^ y);
                }
                self.walk(i + 1, visit, limit);
                self.target.truncate(n);
            }
        }
        self.source.truncate(n);
    }
}
fn candidates(s: State, q: State, a: usize) -> Vec<[D; 10]> {
    let c = colors(s, a, 2);
    let dst = if s == q { c.clone() } else { colors(q, a, 2) };
    if dst.len() != c.len() {
        return vec![];
    }
    let mut groups = BTreeMap::<Color, Vec<D>>::new();
    let mut buckets = BTreeMap::<Color, Vec<D>>::new();
    for x in 1..c.len() {
        groups.entry(c[x]).or_default().push(x as D);
        buckets.entry(dst[x]).or_default().push(x as D);
    }
    let mut bb = groups.values().collect::<Vec<_>>();
    bb.sort_by_key(|v| v.len());
    let mut basis = vec![];
    for v in bb {
        for &x in v {
            if rank(basis.iter().copied().chain([x])) > basis.len() {
                basis.push(x);
            }
            if 1 << basis.len() == c.len() {
                break;
            }
        }
    }
    let mut m = Maps {
        src: &c,
        dst: &dst,
        basis,
        buckets: &buckets,
        source: vec![0],
        target: vec![0],
        count: 0,
    };
    let target = basis_of(q, a);
    let mut out = vec![];
    m.walk(
        0,
        &mut |from, to| {
            let mut b = [0; 10];
            for (&x, &y) in from.iter().zip(to) {
                if x.is_power_of_two() {
                    b[x.trailing_zeros() as usize] = unpack(expand(y, &target));
                }
            }
            out.push(b);
        },
        100_000,
    );
    assert!(m.count < 100_000);
    out
}
fn basis_of(s: State, a: usize) -> Vec<D> {
    basis(&s.0[a])
}
fn consistent(p: &[D], a: &[D], b: &[D]) -> bool {
    let mut i = 0;
    let mut src = [0; 16];
    let mut dst = [0; 16];
    for &x in a {
        for &y in b {
            let mut s: D = p[i];
            let mut t = mul(x, y);
            i += 1;
            loop {
                if s == 0 {
                    if t != 0 {
                        return false;
                    }
                    break;
                }
                let j = s.trailing_zeros() as usize;
                if src[j] == 0 {
                    src[j] = s;
                    dst[j] = t;
                    break;
                }
                s ^= src[j];
                t ^= dst[j];
            }
        }
    }
    assert!(src.iter().all(|&x| x != 0));
    rank(dst.into_iter()) == 16
}
fn exact(s: State, t: State) -> (usize, usize, usize) {
    let a = candidates(s, t, 0);
    let b = candidates(s, t, 1);
    let p = s.product();
    assert_eq!(rank(p.iter().copied()), 16);
    let mut count = 0;
    for x in &a {
        for y in &b {
            if consistent(&p, &x[..s.dim(0)], &y[..s.dim(1)]) {
                count += 1;
            }
        }
    }
    (count, a.len(), b.len())
}
fn main() {
    for d in if std::env::args().nth(1).is_some() {
        vec![4]
    } else {
        vec![2, 3]
    } {
        let path = &if d == 4 {
            String::from("leaves4-reps.csv")
        } else {
            format!("reps{d}.csv")
        };
        let reps = read_states(path);
        let ambient = std::fs::read_to_string(path)
            .unwrap()
            .lines()
            .skip(1)
            .map(|s| {
                s.split(',')
                    .nth(if d == 4 { 9 } else { 11 })
                    .unwrap()
                    .parse::<usize>()
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let mut groups = BTreeMap::<[u64; 2], Vec<usize>>::new();
        let mut w = file(
            &format!("invariants{d}.csv"),
            "G_id,axis_A,axis_B,candidates_A,candidates_B,ordered_aut,swapped_aut,G_order",
        );
        let mut count = 0;
        let mut total = 0;
        let mut extras = 0;
        for (i, &s) in reps.iter().enumerate() {
            let mut k = sig(s);
            let (n, a, b) = exact(s, s);
            let z = if k[0] == k[1] && s.dim(0) == s.dim(1) {
                exact(s, s.swap()).0
            } else {
                0
            };
            count += a * b;
            total += n + z;
            assert!(n + z >= ambient[i]);
            extras += usize::from(n + z > ambient[i]);
            if d < 4 && n + z > ambient[i] {
                println!(
                    "extra_id={} state={} ambient={} full={}",
                    i + 1,
                    s.csv(),
                    ambient[i],
                    n + z
                );
            }
            writeln!(
                w,
                "{},{},{},{a},{b},{n},{z},{}",
                i + 1,
                k[0],
                k[1],
                ambient[i]
            )
            .unwrap();
            k.sort_unstable();
            groups.entry(k).or_default().push(i);
        }
        let tied = groups.values().filter(|v| v.len() > 1).collect::<Vec<_>>();
        println!(
            "depth={d} states={} signatures={} tied={} checked_pairs={count} aut_sum={total} extra_stabilizers={extras}",
            reps.len(),
            groups.len(),
            tied.len()
        );
        let mut hits = 0;
        let mut labels = (0..reps.len()).collect::<Vec<_>>();
        let mut out = file(&format!("ties{d}.csv"), "left,right,swapped,iso_count");
        for group in tied {
            for (p, &x) in group.iter().enumerate() {
                for &y in &group[p + 1..] {
                    for swap in 0..2 {
                        let a = reps[x];
                        let b = if swap == 1 { reps[y].swap() } else { reps[y] };
                        if sig(a) != sig(b) || a.dim(0) != b.dim(0) {
                            continue;
                        }
                        let n = exact(a, b).0;
                        hits += usize::from(n != 0);
                        if n != 0 {
                            let a = labels[x];
                            let b = labels[y];
                            for k in &mut labels {
                                if *k == a {
                                    *k = b;
                                }
                            }
                        }
                        if d < 4 {
                            println!(
                                "tie_left={} right={} swap={swap} iso_count={n}",
                                x + 1,
                                y + 1
                            );
                        }
                        writeln!(out, "{},{},{swap},{n}", x + 1, y + 1).unwrap();
                    }
                }
            }
        }
        labels.sort_unstable();
        labels.dedup();
        println!("intrinsic_classes={} isomorphic_pairs={hits}", labels.len());
    }
}
