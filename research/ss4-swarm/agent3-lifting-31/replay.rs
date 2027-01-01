// Reuse the read-only orbit traversal and CPU walker. The adapter implements
// only the binary tensor operations needed by orbit.rs, without Cargo dependencies.
#![allow(dead_code)]
extern crate self as sudriter_cert;
#[path = "envelope.rs"]
mod envelope;
use envelope::ss;
#[path = "../../../crates/sudriter-core/src/frontier/orbit.rs"]
mod orbit;
#[path = "../../../crates/sudriter-search/src/rng.rs"]
mod rng;
#[path = "../../../crates/sudriter-search/src/walk.rs"]
mod walk;
use std::collections::{BTreeSet, HashSet};

pub type Term = [u32; 3];
pub struct Budget;
impl Budget {
    fn expired(&self) -> bool {
        false
    }
}
pub fn ones(x: u32) -> impl Iterator<Item = usize> {
    (0..32).filter(move |&i| x >> i & 1 != 0)
}
pub fn insert(b: &mut [u32; 32], mut x: u32) -> bool {
    while x != 0 {
        let i = x.trailing_zeros() as usize;
        if b[i] == 0 {
            b[i] = x;
            return true;
        }
        x ^= b[i];
    }
    false
}
pub fn rank(xs: impl IntoIterator<Item = u32>) -> usize {
    let mut b = [0; 32];
    xs.into_iter().filter(|&x| insert(&mut b, x)).count()
}
pub fn image(rows: &[u32], x: u32) -> u32 {
    rows.iter()
        .enumerate()
        .fold(0, |v, (i, r)| v | (((x & r).count_ones() & 1) << i))
}
pub fn quotient_map(d: usize, x: u32) -> Vec<u32> {
    let p = x.trailing_zeros() as usize;
    (0..d)
        .filter(|&i| i != p)
        .map(|i| (1 << i) | (((x >> i) & 1) << p))
        .collect()
}
pub struct TensorF2 {
    dims: [usize; 3],
    bits: Vec<u32>,
}
impl TensorF2 {
    fn validate(&self) -> Result<(), ()> {
        let [a, b, c] = self.dims;
        if self.bits.len() == a * b && self.bits.iter().all(|&x| x < 1 << c) {
            Ok(())
        } else {
            Err(())
        }
    }
    fn terms(&self) -> Vec<Term> {
        let b = self.dims[1];
        self.bits
            .iter()
            .enumerate()
            .filter(|(_, z)| **z != 0)
            .map(|(i, &z)| [1 << (i / b), 1 << (i % b), z])
            .collect()
    }
    fn build(d: [usize; 3], t: impl IntoIterator<Item = Term>) -> Self {
        let mut bits = vec![0; d[0] * d[1]];
        for [a, b, c] in t {
            for i in ones(a) {
                for j in ones(b) {
                    bits[i * d[1] + j] ^= c;
                }
            }
        }
        Self { dims: d, bits }
    }
    fn verified(&self, t: &[Term]) -> bool {
        t.iter()
            .all(|v| (0..3).all(|a| v[a] != 0 && v[a] < 1 << self.dims[a]))
            && Self::build(self.dims, t.iter().copied()).bits == self.bits
    }
    fn permute(&self, order: [usize; 3]) -> Self {
        Self::build(
            order.map(|i| self.dims[i]),
            self.terms().into_iter().map(|t| order.map(|i| t[i])),
        )
    }
    fn map(&self, a: usize, rows: &[u32]) -> Self {
        let mut d = self.dims;
        d[a] = rows.len();
        Self::build(
            d,
            self.terms().into_iter().map(|mut t| {
                t[a] = image(rows, t[a]);
                t
            }),
        )
    }
    fn contraction(&self, a: usize, l: u32) -> Vec<u32> {
        if a < 2 {
            return self.map(a, &[l]).bits;
        }
        self.bits
            .chunks_exact(self.dims[1])
            .map(|v| image(v, l))
            .collect()
    }
}

struct Start {
    axis: usize,
    x: u16,
    base: Vec<walk::Term>,
    target: ss::Table,
    minor: [u16; 4],
}
fn swap(v: ss::Term) -> ss::Term {
    [v[1], v[0], ss::tr(v[2])]
}
fn normalized(axis: usize, t: &[ss::Term]) -> ss::Model {
    t.iter()
        .map(|&v| if axis == 0 { v } else { swap(v) })
        .collect()
}
fn check(s: &Start, u: &[walk::Term], keys: &mut HashSet<(usize, u16, Vec<[u16; 10]>)>) -> bool {
    let q = u
        .iter()
        .map(|v| v.map(|x| u16::try_from(x).unwrap()))
        .collect::<ss::Model>();
    assert_eq!(q.len(), 30);
    assert_eq!(ss::evaluate(&q), s.target);
    let z = normalized(s.axis, &q);
    let [a, b, c, d] = s.minor;
    for &[_, y, w] in &z {
        assert!((!ss::dot(a, y) && !ss::dot(b, y)) || (!ss::dot(c, w) && !ss::dot(d, w)));
    }
    let basis = envelope::key_products(&z);
    assert_eq!(basis.len(), 30);
    keys.insert((s.axis, s.x, basis))
}
fn main() {
    let p = ss::primary();
    let t = TensorF2 {
        dims: ss::D,
        bits: p.into_iter().flatten().map(u32::from).collect(),
    };
    let mut starts = Vec::new();
    let mut directions = BTreeSet::new();
    let mut keys = HashSet::new();
    for m in ss::models() {
        let parent = m.iter().map(|u| u.map(u32::from)).collect::<Vec<_>>();
        orbit::feasible_orbit(&t, 31, &parent, &Budget, |a, x, w| {
            assert!(a < 2 && w.len() == 30);
            let x = x as u16;
            let h = x.trailing_zeros();
            let base = w
                .iter()
                .map(|u| {
                    let mut y = u.map(u128::from);
                    let low = (1 << h) - 1;
                    y[a] = (y[a] & low) | ((y[a] & !low) << 1);
                    y
                })
                .collect::<Vec<_>>();
            let standard = base
                .iter()
                .map(|u| u.map(|v| v as u16))
                .collect::<ss::Model>();
            let normalized = normalized(a, &standard);
            let gs = envelope::groups(&normalized);
            let minor = envelope::pair_minor(&gs, &p[h as usize]).unwrap();
            let s = Start {
                axis: a,
                x,
                base,
                minor,
                target: ss::qtable(p, a, x),
            };
            assert!(check(&s, &s.base, &mut keys));
            directions.insert((a, x));
            starts.push(s);
            true
        });
    }
    assert_eq!(starts.len(), 420);
    assert_eq!(directions.len(), 210);
    println!(
        "Axes 2 directions {} controls {} envelope minors {}",
        directions.len(),
        starts.len(),
        starts.len()
    );
    let params = walk::WalkParams {
        plateau: u64::MAX,
        slack: 0,
        ..Default::default()
    };
    let mut attempts = 0u64;
    let mut flips = 0;
    let mut repeated = 0;
    let mut skipped = 0;
    let mut local = 0;
    while local < 50000 && attempts < 120000 {
        let s = &starts[attempts as usize % starts.len()];
        let salt = 41u64.wrapping_add(attempts.wrapping_mul(0x9e3779b97f4a7c15));
        let mut walker = walk::Walker::from_terms(&s.base, salt);
        let mut best = s.base.clone();
        walker.run(1 + (salt >> 56) % 31, &params, &mut best, 29, |_| {});
        attempts += 1;
        flips += walker.stats.flips;
        assert_eq!(walker.stats.plus, 0);
        assert_eq!(walker.rank(), 30);
        if walker.stats.flips == 0 {
            skipped += 1;
            continue;
        }
        if check(s, &walker.terms, &mut keys) {
            local += 1;
        } else {
            repeated += 1;
        }
    }
    println!(
        "Seed 41 attempts {} flips {} zero flip {} repeated {} additional {} distinct rejected {} incomplete 0",
        attempts,
        flips,
        skipped,
        repeated,
        local,
        keys.len()
    );
    assert_eq!(keys.len(), 50420);
}
