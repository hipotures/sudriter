//! Bound tight words using actual paired bases of the contraction.
//! A product that drops rank has coordinates (a,b) with b^t a = 1.
//! For any shortest decomposition AB^t = I, so B^t A = I too. Thus
//! a shortest basis is a clique for mutual cross orthogonality.
use super::actions::{Action, orbit};
use crate::{TensorF2, image, insert, parity};
use std::collections::BTreeMap;

const SCALE: u64 = 1 << 24;
const MAX_INCIDENCES: usize = 10_000_000;
const MAX_VISITS: usize = 8_000_000;
pub(crate) struct Slice {
    pub left: Vec<usize>,
    pub right: Vec<usize>,
}

impl Slice {
    pub fn new(rows: &[u32], k: usize) -> Option<Self> {
        if !(1..=6).contains(&k) {
            return None;
        }
        let mut b = [0; 32];
        if rows.iter().filter(|&&x| insert(&mut b, x)).count() != k {
            return None;
        }
        let mut right = vec![0usize];
        for x in b.into_iter().filter(|&x| x != 0) {
            for j in 0..right.len() {
                right.push(right[j] ^ x as usize)
            }
        }
        let mut left = vec![0; 1 << k];
        for (i, &x) in rows.iter().enumerate() {
            let v = right.iter().position(|&y| y == x as usize)?;
            for (j, a) in left.iter_mut().enumerate() {
                *a |= ((v & j).count_ones() as usize & 1) << i
            }
        }
        Some(Self { left, right })
    }

    pub fn pairs(&self, b: usize, mut visit: impl FnMut(u8, u8, usize)) {
        for (i, &x) in self.left.iter().enumerate().skip(1) {
            for (j, &y) in self.right.iter().enumerate().skip(1) {
                if (i & j).count_ones() & 1 == 1 {
                    visit(i as u8, j as u8, (x << b) | y)
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Offer {
    cost: u64,
    a: u8,
    b: u8,
}

fn compatible(a: u8, b: u8, c: u8, d: u8) -> bool {
    parity(a as u32, d as u32) == 0 && parity(b as u32, c as u32) == 0
}

struct Work<'a> {
    visits: usize,
    stop: &'a dyn Fn() -> bool,
}

impl Work<'_> {
    // At depth k every completion needs k more distinct offers. The
    // sorted suffix gives a lower bound before compatibility filtering.
    fn dfs(&mut self, v: &[Offer], k: usize, used: u64, best: &mut u64) -> Option<()> {
        self.visits += 1;
        if self.visits > MAX_VISITS || (self.visits.is_multiple_of(2048) && (self.stop)()) {
            return None;
        }
        if k == 0 {
            *best = (*best).min(used);
            return Some(());
        }
        if v.len() < k || used + v[..k].iter().map(|z| z.cost).sum::<u64>() >= *best {
            return Some(());
        }
        let mut next = Vec::new();
        for i in 0..=v.len() - k {
            let x = v[i];
            if used + x.cost * k as u64 >= *best {
                break;
            }
            next.clear();
            if k > 1 {
                for z in &v[i + 1..] {
                    if used + x.cost * (k - 1) as u64 + z.cost >= *best {
                        break;
                    }
                    if compatible(x.a, x.b, z.a, z.b) {
                        next.push(*z)
                    }
                }
            }
            self.dfs(&next, k - 1, used + x.cost, best)?;
        }
        Some(())
    }
    fn minimum(&mut self, mut v: Vec<Offer>, k: usize) -> Option<u64> {
        v.sort_unstable();
        let mut best = u64::MAX;
        self.dfs(&v, k, 0, &mut best)?;
        (best != u64::MAX).then_some(best)
    }
}

// This is the strict cutoff test in TwoPass.countBound. The affordable
// prefix only proposes a cutoff. The final inequality checks the full list.
fn limit(mut costs: Vec<u64>, r: usize) -> Option<usize> {
    costs.sort_unstable();
    let budget = r as u64 * SCALE;
    let mut total = 0;
    for (i, &c) in costs.iter().enumerate() {
        total += c;
        if total > budget {
            let loss = costs.iter().map(|&x| c.saturating_sub(x)).sum::<u64>();
            return (budget + loss < (i as u64 + 1) * c).then_some(i);
        }
    }
    Some(costs.len())
}

fn conditional(
    p: usize,
    hs: &[u16],
    slices: &BTreeMap<usize, Slice>,
    b: usize,
    k: usize,
    r: usize,
    freq: &mut [u16],
    work: &mut Work<'_>,
) -> Option<usize> {
    if hs.len() > 512 {
        return None;
    }
    let mut rows = Vec::new();
    for &h in hs {
        let s = slices.get(&(h as usize))?;
        let i = s.left.iter().position(|&x| x == p >> b)? as u8;
        let j = s.right.iter().position(|&x| x == p & ((1 << b) - 1))? as u8;
        let mut partners = vec![];
        s.pairs(b, |a, z, q| {
            if compatible(a, z, i, j) {
                freq[q] += 1;
                partners.push((a, z, q))
            }
        });
        rows.push(partners);
    }
    let costs = rows
        .iter()
        .map(|row| {
            let v = row
                .iter()
                .map(|&(a, b, q)| Offer {
                    a,
                    b,
                    cost: SCALE / u64::from(freq[q]),
                })
                .collect();
            work.minimum(v, k - 1)
        })
        .collect::<Option<Vec<_>>>()?;
    for row in rows {
        for (_, _, q) in row {
            freq[q] = 0
        }
    }
    limit(costs, r - 1)
}

pub(crate) fn tight(
    t: &TensorF2,
    hs: &[u32],
    k: usize,
    r: usize,
    g: &[Action],
    stop: &dyn Fn() -> bool,
) -> Option<usize> {
    priced_limit(t, hs, k, r, g, k.saturating_sub(2).pow(2), stop)
}

// The threshold only selects which raw incidences to refine. Higher
// thresholds reduce work and may give a weaker, still valid bound.
pub(crate) fn priced_limit(
    t: &TensorF2,
    hs: &[u32],
    k: usize,
    r: usize,
    g: &[Action],
    threshold: usize,
    stop: &dyn Fn() -> bool,
) -> Option<usize> {
    if hs.is_empty() || r < k {
        return Some(0);
    }
    let [a, b, n] = t.dims;
    if !(2..=6).contains(&k)
        || a + b > 21
        || n > 16
        || r > 31
        || hs.len() * ((1 << k) - 1) * (1 << (k - 1)) > MAX_INCIDENCES
    {
        return None;
    }
    let mut work = Work { visits: 0, stop };
    let mut through = vec![0u16; 1 << (a + b)];
    let mut slices = BTreeMap::new();
    for &h in hs {
        if stop() {
            return None;
        }
        let s = Slice::new(&t.contraction(2, h), k)?;
        s.pairs(b, |_, _, p| through[p] += 1);
        slices.insert(h as usize, s);
    }
    let mut seen = vec![false; through.len()];
    let mut high = BTreeMap::<usize, Vec<u16>>::new();
    for p in 0..through.len() {
        if through[p] as usize > threshold && !seen[p] {
            let orb = orbit(p, &mut seen, g, |a, p| {
                a.left[p >> b] << b | a.right[p & ((1 << b) - 1)]
            });
            if high.len() >= 8192 {
                return None;
            }
            high.insert(p, vec![]);
            for y in orb {
                if through[y] != through[p] {
                    return None;
                }
            }
        }
    }
    let mut selected = vec![false; through.len()];
    for &p in high.keys() {
        selected[p] = true
    }
    for (&h, s) in &slices {
        s.pairs(b, |_, _, p| {
            if selected[p] {
                high.get_mut(&p).unwrap().push(h as u16)
            }
        })
    }
    seen.fill(false);
    let mut freq = vec![0u16; through.len()];
    for (p, labels) in high {
        if stop() {
            return None;
        }
        let bound = conditional(p, &labels, &slices, b, k, r, &mut freq, &mut work)?;
        if bound == 0 {
            return None;
        }
        for y in orbit(p, &mut seen, g, |a, p| {
            a.left[p >> b] << b | a.right[p & ((1 << b) - 1)]
        }) {
            through[y] = bound as u16;
        }
    }
    let mut used = vec![false; 1 << n];
    let mut bills = Vec::new();
    for (&h, s) in &slices {
        if used[h] {
            continue;
        }
        if stop() {
            return None;
        }
        let mut offers = vec![];
        s.pairs(b, |a, b, p| {
            offers.push(Offer {
                a,
                b,
                cost: SCALE / u64::from(through[p]),
            })
        });
        let cost = work.minimum(offers, k)?;
        for label in orbit(h, &mut used, g, |a, h| image(&a.mask, h as u32) as usize) {
            if !slices.contains_key(&label) {
                return None;
            }
            bills.push(cost)
        }
    }
    if bills.len() != hs.len() {
        return None;
    }
    limit(bills, r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equality_is_affordable_and_impossible_bases_fail_closed() {
        assert_eq!(limit(vec![0, SCALE, 2 * SCALE, SCALE], 2), Some(3));
        assert_eq!(limit(vec![SCALE, 0, SCALE], 2), Some(3));
        let mut work = Work {
            visits: 0,
            stop: &|| false,
        };
        let a = Offer {
            a: 1,
            b: 1,
            cost: 1,
        };
        let b = Offer {
            a: 1,
            b: 3,
            cost: 1,
        };
        let c = Offer {
            a: 2,
            b: 2,
            cost: 4,
        };
        assert_eq!(work.minimum(vec![a, b], 2), None);
        assert_eq!(work.minimum(vec![a, b, c], 2), Some(5));
        assert!(Slice::new(&[1, 2, 3], 3).is_none());
        work.visits = MAX_VISITS;
        assert!(work.minimum(vec![a, c], 2).is_none());
    }

    #[test]
    fn offered_pairs_match_rank_drops_on_every_three_by_three_matrix() {
        for n in 1..512u32 {
            let m = [n & 7, n >> 3 & 7, n >> 6];
            let k = crate::rank(m);
            let mut offered = [false; 64];
            Slice::new(&m, k)
                .unwrap()
                .pairs(3, |_, _, p| offered[p] = true);
            for p in 1..64 {
                let mut z = m;
                for i in crate::ones((p >> 3) as u32) {
                    z[i] ^= (p & 7) as u32
                }
                assert_eq!(offered[p], crate::rank(z) + 1 == k)
            }
        }
    }
}
