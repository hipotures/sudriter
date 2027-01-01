use super::*;
use rayon::prelude::*;
use std::collections::BTreeSet;
use sudriter_cert::{TightCover as Proof, classes::Basis, image, insert};

pub struct TightCover;

// Pairwise disjoint supports force one of the three projections to
// use at most half of each input dimension simultaneously.
fn room(a: usize, b: usize, r: usize) -> bool {
    (r / 2 + 1).max(r.saturating_mul(2).saturating_add(1) / 3) <= (a / 2) * (b / 2)
}

// Solve P S <= S for the matrix entries of P. Keep only the invertible
// solutions. No preferred coordinates or supplied symmetry group are needed.
fn transports(t: &TensorF2) -> Vec<Vec<u32>> {
    let [a, b, _] = t.dims;
    let slices = t.slices();
    let mut space = Basis::default();
    for &m in &slices {
        space.add(m as u64);
    }
    let mut eq = Basis::default();
    let mask = (1u64 << b) - 1;
    for m in slices {
        let mut rows = [0u64; 64];
        for i in 0..a {
            for j in 0..a {
                let mut v = (((m as u64) >> (j * b)) & mask) << (i * b);
                while v != 0 {
                    let bit = v.trailing_zeros() as usize;
                    if space.rows[bit] != 0 {
                        v ^= space.rows[bit];
                    } else {
                        rows[bit] |= 1 << (i * a + j);
                        v &= v - 1;
                    }
                }
            }
        }
        eq.extend(&rows);
    }
    let mut null = vec![];
    if a * a - eq.len > 12 {
        return vec![];
    }
    for i in 0..a * a {
        if eq.rows[i] != 0 {
            continue;
        }
        let mut v = 1u64 << i;
        for k in (0..a * a).rev() {
            if (eq.rows[k] & v).count_ones() & 1 != 0 {
                v |= 1 << k;
            }
        }
        null.push(v);
    }
    let mut maps = vec![];
    let mut v = 0;
    for i in 1usize..1 << null.len() {
        v ^= null[i.trailing_zeros() as usize];
        let map = (0..a)
            .map(|k| (v >> (k * a)) as u32 & ((1 << a) - 1))
            .collect::<Vec<_>>();
        if rank(map.iter().copied()) == a {
            maps.push(map)
        }
    }
    maps
}
fn indices(mut x: u64) -> impl Iterator<Item = u32> {
    std::iter::from_fn(move || {
        if x == 0 {
            return None;
        }
        let k = x.trailing_zeros();
        x &= x - 1;
        Some(k)
    })
}
struct Kernel {
    space: u64,
    rows: Vec<u32>,
    support: Vec<u32>,
    k: usize,
}
impl Kernel {
    fn disjoint(&self, y: &Self) -> bool {
        self.k == y.k
            && rank(self.support.iter().chain(&y.support).copied())
                == self.support.len() + y.support.len()
    }
}
fn cover(t: &TensorF2, r: usize, live: u64, b: &Budget) -> Option<[Vec<u32>; 3]> {
    let mut options = Vec::new();
    let mut spaces = BTreeSet::from([1u64]);
    while let Some(h) = spaces.pop_first() {
        if b.expired() {
            return None;
        }
        for x in indices(live & !h) {
            let extended = h | indices(h).fold(0u64, |z, y| z | (1 << (x ^ y)));
            if extended & !(live | 1) == 0 {
                spaces.insert(extended);
            }
        }
        if h == 1 || 3 * (h.count_ones() - 1) < live.count_ones() {
            continue;
        }
        let mut p = [0u32; 32];
        let rows = (1..1 << t.dims[0])
            .filter(|&y| indices(h).all(|x| parity(x, y) == 0) && insert(&mut p, y))
            .collect::<Vec<_>>();
        if rows.is_empty() {
            continue;
        }
        let q = t.map(0, &rows);
        let k = q.support(2).len();
        if 2 * k > r && 3 * k + 2 > 2 * r {
            options.push(Kernel {
                space: h,
                rows,
                support: q.support(1),
                k,
            });
        }
    }
    for (i, x) in options.iter().enumerate() {
        if b.expired() {
            return None;
        }
        for (j, y) in options[..i].iter().enumerate() {
            if !x.disjoint(y) {
                continue;
            }
            for z in &options[..j] {
                if live & !(x.space | y.space | z.space) == 0 && x.disjoint(z) && y.disjoint(z) {
                    return Some([x.rows.clone(), y.rows.clone(), z.rows.clone()]);
                }
            }
        }
    }
    None
}
impl Rule for TightCover {
    fn id(&self) -> RuleId {
        RuleId::TightCover
    }
    fn probe(&self, s: &NodeState, e: EventMask) -> Applicability {
        let [a, b, c] = s.tensor.dims;
        app(e.has(EventMask::ROOT)
            && (3..=6).contains(&a)
            && (2..=8).contains(&b)
            && s.cap >= 2
            && room(a, b, s.cap)
            && 2 * c > s.cap
            && 3 * c + 2 > 2 * s.cap
            && fits(s))
    }
    fn apply(&self, s: &mut NodeState, b: Budget) -> RuleOutcome {
        let t = &s.tensor;
        let [a, n, _] = t.dims;
        if !room(a, n, s.cap) {
            return Open;
        }
        let group = transports(t);
        if group.len() < 2 {
            return Open;
        }
        let mut visited = 0u64;
        let mut live = u64::MAX >> (64 - (1 << a)) & !1;
        let mut banned = vec![];
        let mut images = vec![];
        let small = b.limited(500_000);
        let r = s.cap;
        for x in 1..1u32 << a {
            if b.expired() {
                return Open;
            }
            if visited >> x & 1 == 1 {
                continue;
            }
            let orbit = group.iter().fold(0u64, |z, m| z | (1 << image(m, x)));
            visited |= orbit;
            let q = t.quotient(0, x);
            let Some(h) = (0..n)
                .map(|j| 1 << j)
                .find(|&h| rank(q.contraction(1, h)) != 0)
            else {
                continue;
            };
            let total = 1u64 << (n - 1);
            b.stats.planned.fetch_add(total, Relaxed);
            let children: Option<Vec<_>> = directions(n, h)
                .into_par_iter()
                .with_min_len(if b.branch_stop.is_some() {
                    total as usize
                } else {
                    1
                })
                .map(|y| {
                    let mut cell = NodeState::new(q.quotient(1, y), r - 2);
                    let result = leaf(&mut cell, &small);
                    b.stats.cells.fetch_add(1, Relaxed);
                    match result {
                        Excluded(p) => {
                            let id = NAMES
                                .iter()
                                .position(|&s| s == p.name())
                                .unwrap_or(RuleId::Concision as usize);
                            b.stats.cell_rules[id].fetch_add(1, Relaxed);
                            b.stats.excluded.fetch_add(1, Relaxed);
                            Some(p)
                        }
                        _ => None,
                    }
                })
                .collect();
            if let Some(proofs) = children {
                banned.push((x, Step::Cover(1, h, proofs)));
                live &= !(1 << x);
                for m in &group {
                    let bit = 1 << image(m, x);
                    if live & bit != 0 {
                        images.push((x, m.clone()));
                        live &= !bit;
                    }
                }
            }
        }
        if banned.is_empty() {
            return Open;
        }
        if let Some(maps) = cover(t, r, live, &b) {
            return Excluded(Step::TightCover(Box::new(Proof {
                banned,
                images,
                maps,
            })));
        }
        Open
    }
}

#[test]
fn half_support_filter_runs_before_transport_search() {
    assert!(!room(3, 5, 4));
    assert!(!room(4, 5, 7));
    assert!(room(4, 5, 6));
    let mut s = NodeState::new(TensorF2::zero([4, 5, 6]), 7);
    assert_eq!(TightCover.probe(&s, EventMask::ROOT), Applicability::Skip);
    assert!(matches!(
        TightCover.apply(&mut s, Budget::new(1, Duration::from_secs(1))),
        Open
    ));
}
