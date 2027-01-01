//! SDT 21. The round number names a deterministic integer price table.
//! Replay builds it from scratch. Only the final dual inequalities matter.
use super::{Census, LowSpace, loss, low_spaces, possible, weight_two};
use crate::{TensorF2, insert, ones, parity, rank};
use anyhow::{Result, ensure};
use std::collections::HashMap;
use std::sync::LazyLock;

pub(crate) mod spectrum;

const SCALE: u64 = 1 << 20;
const LIMIT: usize = 512;
const ROUNDS: u8 = 160;
const ARCS: usize = 15 * 8;

pub fn eligible(t: &TensorF2, axis: usize, r: usize) -> bool {
    axis < 3
        && r >= 3
        && r < t.bits.len()
        && possible(t.dims[axis], r, false)
        && t.dims[(axis + 1) % 3].min(t.dims[(axis + 2) % 3]) >= 4
        && floor(t.dims[axis], r) > 3 * (r / 4)
}

fn floor(n: usize, r: usize) -> usize {
    let count = 1 + r + r * (r - 1) / 2;
    let bins = 1usize << (r - n);
    let q = count / bins;
    bins * (q * q.saturating_sub(1) / 2) + q * (count % bins)
}

/// One column basis and its dual in four-bit coordinates. Choose columns
/// strictly increasingly, so every unordered basis occurs exactly once.
struct Template {
    pairs: Vec<(u32, u32)>,
    bases: Vec<[u8; 4]>,
}

static TEMPLATE: LazyLock<Template> = LazyLock::new(|| {
    let mut pairs = Vec::new();
    let mut bases = Vec::new();
    for x in 1u32..1 << 16 {
        if x & 1 != 0 || x.count_ones() != 4 {
            continue;
        }
        let cols: Vec<_> = ones(x).map(|i| i as u32).collect();
        if rank(cols.iter().copied()) != 4 {
            continue;
        }
        bases.push(std::array::from_fn(|i| {
            let b = (1..16)
                .find(|&v| {
                    cols.iter()
                        .enumerate()
                        .all(|(j, &a)| parity(a, v) == u32::from(i == j))
                })
                .expect("independent basis");
            let pair = (cols[i], b);
            pairs.iter().position(|&p| p == pair).unwrap_or_else(|| {
                pairs.push(pair);
                pairs.len() - 1
            }) as u8
        }));
    }
    assert_eq!((pairs.len(), bases.len()), (ARCS, 840));
    Template { pairs, bases }
});

// Write the matrix as Y Z in pivot order. A basis change X gives
// (Y X)(X^-1 Z). This also covers rectangular matrices with zero columns.
fn factors(rows: &[u32]) -> Option<([u32; 16], [u32; 16])> {
    let mut cols = [0; 32];
    for (i, &row) in rows.iter().enumerate() {
        for j in ones(row) {
            cols[j] |= 1u32 << i;
        }
    }
    let mut pivots = [0; 32];
    if cols.iter().filter(|&&c| insert(&mut pivots, c)).count() != 4 {
        return None;
    }
    let mut left = [0; 16];
    for (i, c) in pivots.into_iter().filter(|&v| v != 0).enumerate() {
        for j in 0..1 << i {
            left[j + (1 << i)] = left[j] ^ c;
        }
    }
    let mut right = [0; 16];
    for (i, c) in cols.into_iter().enumerate() {
        let coords = left.iter().position(|&v| v == c)? as u32;
        for (k, y) in right.iter_mut().enumerate() {
            *y |= parity(coords, k as u32) << i;
        }
    }
    Some((left, right))
}

struct Market {
    // One contiguous block of 120 prices per rank-four label. Pair IDs
    // are sparse and shared even across unrelated support spaces.
    ids: Vec<usize>,
    count: usize,
}

impl Market {
    fn new(t: &TensorF2, masks: &[u32]) -> Option<Self> {
        let mut ids = Vec::with_capacity(masks.len() * ARCS);
        let mut pairs = HashMap::new();
        for &h in masks {
            let (left, right) = factors(&t.contraction(2, h))?;
            for &(a, b) in &TEMPLATE.pairs {
                let key = (left[a as usize], right[b as usize]);
                let next = pairs.len();
                ids.push(*pairs.entry(key).or_insert(next));
            }
        }
        Some(Self {
            ids,
            count: pairs.len(),
        })
    }

    fn charges(&self, price: &[u64]) -> Vec<(u64, usize, [u8; 4])> {
        let mut costs = Vec::with_capacity(self.ids.len() / ARCS);
        for (label, block) in price.chunks_exact(ARCS).enumerate() {
            let (cost, basis) = TEMPLATE
                .bases
                .iter()
                .map(|&basis| (basis.map(|i| block[i as usize]).iter().sum::<u64>(), basis))
                .min()
                .expect("nonempty basis family");
            costs.push((cost, label, basis));
        }
        costs.sort_unstable();
        costs
    }

    // PriceTable.shared, PriceTable.bases and PriceTable.strict. The
    // saturated deficit is over *all* rank-four labels, including ties.
    fn certified(&self, price: &[u64], r: usize, goal: usize) -> bool {
        if price.len() != self.ids.len() || !(1..=price.len() / ARCS).contains(&goal) {
            return false;
        }
        let mut left = vec![SCALE; self.count];
        for (&id, &p) in self.ids.iter().zip(price) {
            let Some(rest) = left[id].checked_sub(p) else {
                return false;
            };
            left[id] = rest;
        }
        let costs = self.charges(price);
        let cutoff = costs[goal - 1].0;
        let deficit = costs
            .iter()
            .map(|&(x, _, _)| cutoff.saturating_sub(x))
            .sum::<u64>();
        SCALE * r as u64 + deficit < cutoff * goal as u64
    }

    // Untrusted search. Prices before normalization are at most
    // 3*SCALE/2+1. There are at most LIMIT contributions to each pair.
    fn run(
        &self,
        r: usize,
        goal: usize,
        replay: Option<u8>,
        stop: &dyn Fn() -> bool,
    ) -> Option<u8> {
        let mut price = vec![SCALE; self.ids.len()];
        let mut sum = vec![0u64; self.count];
        let mut acc = vec![0u64; price.len()];
        let last = replay.unwrap_or(ROUNDS);
        for step in 1..=last {
            if stop() {
                return None;
            }
            sum.fill(0);
            for (&id, &v) in self.ids.iter().zip(&price) {
                sum[id] += v;
            }
            for (i, x) in price.iter_mut().enumerate() {
                *x = (*x * SCALE).checked_div(sum[self.ids[i]])?;
                acc[i] += *x;
            }
            if replay.map_or(step == 1 || step % 10 == 0, |n| n == step) {
                let avg: Vec<_> = acc.iter().map(|v| v / u64::from(step)).collect();
                if self.certified(&avg, r, goal) {
                    return Some(step);
                }
            }
            if step == last {
                break;
            }
            let costs = self.charges(&price);
            // Skip expensive refinement far below the required price.
            // This is a solver heuristic only, never a proof condition.
            if step == 1
                && replay.is_none()
                && costs[..goal].iter().map(|t| t.0).sum::<u64>() * 2 < r as u64 * SCALE
            {
                return None;
            }
            for &(_, label, basis) in &costs[..goal] {
                for arc in basis {
                    let v = &mut price[label * ARCS + arc as usize];
                    *v += *v / 2 + 1;
                }
            }
        }
        None
    }
}

pub struct Profile {
    t: TensorF2,
    census: Census,
    groups: Vec<LowSpace>,
    r: usize,
    two: usize,
}

impl Profile {
    /// Solver input only. Verification does not use a supplied census.
    pub fn from_census(t: &TensorF2, axis: usize, r: usize, mut c: Census) -> Option<Self> {
        if !eligible(t, axis, r)
            || c.four.len() > LIMIT
            || c.four.is_empty()
            || c.two.len() + c.three.len() > 127
        {
            return None;
        }
        let t = match axis {
            0 => t.permute([1, 2, 0]),
            1 => t.permute([0, 2, 1]),
            _ => t.clone(),
        };
        c.four.sort_unstable();
        c.two.sort_unstable();
        let low = [c.two.as_slice(), &c.three].concat();
        let groups = low_spaces(&t, &low)?;
        let two = weight_two(&t, &c.two);

        Some(Self {
            t,
            census: c,
            groups,
            r,
            two,
        })
    }

    fn replay(t: &TensorF2, axis: usize, r: usize) -> Option<Self> {
        if !eligible(t, axis, r) {
            return None;
        }
        let mut c = Census::default();
        for h in 1..1u32 << t.dims[axis] {
            match rank(t.contraction(axis, h)) {
                0 | 1 => return None,
                2 => c.two.push(h),
                3 => c.three.push(h),
                4 => c.four.push(h),
                _ => {}
            }
            if c.four.len() > LIMIT || c.two.len() + c.three.len() > 127 {
                return None;
            }
        }
        Self::from_census(t, axis, r, c)
    }

    fn short(&self) -> usize {
        self.census.two.len() + self.census.three.len() - loss(&self.groups, 4)
    }

    fn goal(&self, cap: impl Fn(usize) -> usize) -> Option<usize> {
        let need = floor(self.t.dims[2], self.r);
        let base = (0..=self.two)
            .map(|w| 3 * cap(w) + (self.r - 3) * w)
            .max()?;
        let goal = need.checked_sub(base)?.div_ceil(3);
        // Each of the four factors costs at most one unit.
        (goal > self.r / 4 && goal <= self.census.four.len()).then_some(goal)
    }

    fn price(&self, goal: usize, replay: Option<u8>, stop: &dyn Fn() -> bool) -> Option<u8> {
        if stop() {
            return None;
        }
        Market::new(&self.t, &self.census.four)?.run(self.r, goal, replay, stop)
    }

    pub fn search(&self, stop: &dyn Fn() -> bool) -> Option<u8> {
        let cap = self.short();
        self.price(self.goal(|_| cap)?, None, stop)
    }
}

pub(crate) fn verify(t: &TensorF2, axis: usize, r: usize, round: u8) -> Result<()> {
    ensure!((1..=ROUNDS).contains(&round), "pricing round");
    let p = Profile::replay(t, axis, r).ok_or_else(|| anyhow::anyhow!("pricing census"))?;
    let cap = p.short();
    let goal = p
        .goal(|_| cap)
        .ok_or_else(|| anyhow::anyhow!("pricing margin"))?;
    ensure!(
        p.price(goal, Some(round), &|| false) == Some(round),
        "insufficient basis prices"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn all_unordered_bases_reconstruct_including_high_bits() {
        let mut rows = [0; 32];
        rows[0] = 0x80000004;
        rows[3] = 0x20000001;
        rows[9] = 0x80000006;
        rows[31] = 0x20000005;
        rows[17] = rows[3] ^ rows[9];
        let (left, right) = factors(&rows).unwrap();
        let mut distinct = BTreeSet::new();
        for choice in &TEMPLATE.bases {
            let mut y = [0; 4];
            let mut check = [0; 32];
            for (pos, &arc) in choice.iter().enumerate() {
                let (a, b) = TEMPLATE.pairs[arc as usize];
                y[pos] = left[a as usize];
                for i in ones(y[pos]) {
                    check[i] ^= right[b as usize];
                }
            }
            y.sort_unstable();
            assert!(distinct.insert(y));
            assert_eq!(rank(y), 4);
            assert_eq!(check, rows);
        }
        assert_eq!(distinct.len(), 840);
        rows[31] = 0;
        assert!(factors(&rows).is_none());
        rows[31] = 1 << 19;
        rows[24] = 1 << 20;
        assert!(factors(&rows).is_none());
    }

    #[test]
    fn every_pair_is_billed_once_and_equality_is_not_strict() {
        let market = Market {
            ids: (0..ARCS).chain(0..ARCS).collect(),
            count: ARCS,
        };
        let mut price = vec![SCALE / 2; 2 * ARCS];
        assert!(market.certified(&price, 3, 2));
        assert!(!market.certified(&price, 4, 2));
        assert!(!market.certified(&price, 3, 3));
        assert!(!market.certified(&price[1..], 3, 2));
        price[ARCS] += 1;
        assert!(!market.certified(&price, 3, 2));
        price.fill(SCALE / 2);
        // Making even one entire basis free defeats the putative lower price.
        for &i in &TEMPLATE.bases[839] {
            price[i as usize] = 0;
        }
        assert!(!market.certified(&price, 3, 2));
    }

    #[test]
    fn charge_includes_weight_two_and_all_admissible_counts() {
        assert_eq!(floor(16, 22), 378);
        let p = Profile {
            t: TensorF2::zero([4, 4, 16]),
            r: 22,
            census: Census {
                four: (1..=200).collect(),
                ..Default::default()
            },
            groups: vec![],
            two: 3,
        };
        assert_eq!(p.goal(|_| 0), Some(107));
        assert_eq!(p.goal(|w| if w == 1 { 120 } else { 0 }), None);
        assert!(p.price(1, None, &|| true).is_none());
    }
}
