//! Conservative basis-price lower bounds for large orbits without symmetry reduction.
use crate::{TensorF2, higher::prices::Slice};

const SCALE: u64 = 1 << 24;

// Bound the price of an orthogonal basis by retaining discounts for
// only its cheapest offers. All other atoms are priced at or below
// the next cheapest price. No claim is made that a clique extends.
fn saving(cost: &[u64], links: &[u32], mut set: u32, k: usize) -> u64 {
    let mut best = 0;
    while set != 0 && k > 0 {
        let i = set.trailing_zeros() as usize;
        if cost[i] * k as u64 <= best {
            break;
        }
        set &= set - 1;
        best = best.max(cost[i] + saving(cost, links, set & links[i], k - 1));
    }
    best
}

fn price(v: &[(u8, u8, usize)], through: &[u16], k: usize) -> u64 {
    const KEEP: usize = 16;
    let mut top = [(1u16, 0u8, 0u8); KEEP + 1];
    for &(x, y, p) in v {
        let c = through[p];
        if c <= top[KEEP].0 {
            continue;
        }
        let mut j = KEEP;
        while j > 0 && c > top[j - 1].0 {
            top[j] = top[j - 1];
            j -= 1;
        }
        top[j] = (c, x, y);
    }
    let base = SCALE / u64::from(top[KEEP].0);
    let mut links = [0u32; KEEP];
    let mut cost = [0u64; KEEP];
    let mut set = 0;
    for (i, &(freq, x, y)) in top[..KEEP].iter().enumerate() {
        if freq == top[KEEP].0 {
            break;
        }
        set |= 1 << i;
        cost[i] = base - SCALE / u64::from(freq);
        for (j, &(_, u, v)) in top[..i].iter().enumerate() {
            if (x & v).count_ones() % 2 == 0 && (y & u).count_ones() % 2 == 0 {
                links[j] |= 1 << i;
            }
        }
    }
    base * (k as u64) - saving(&cost, &links, set, k)
}

// Verify the cutoff inequality explicitly, including ties at the price
// of the first word exceeding the budget.
fn affordable(prices: &mut [u64], r: usize) -> Option<usize> {
    prices.sort_unstable();
    let money = SCALE * r as u64;
    let mut left = money;
    for (i, &c) in prices.iter().enumerate() {
        if c > left {
            let loss = prices.iter().map(|&x| c.saturating_sub(x)).sum::<u64>();
            return (money + loss < (i as u64 + 1) * c).then_some(i);
        }
        left -= c;
    }
    Some(prices.len())
}

pub(super) fn tight(
    t: &TensorF2,
    hs: &[u32],
    r: usize,
    threshold: usize,
    stop: &dyn Fn() -> bool,
) -> Option<usize> {
    let [a, b, _] = t.dims;
    let mut through = vec![0u16; 1 << (a + b)];
    let mut slices = vec![];
    for &h in hs {
        if stop() {
            return None;
        }
        let s = Slice::new(&t.contraction(2, h), 6)?;
        s.pairs(b, |_, _, p| through[p] += 1);
        slices.push(s);
    }
    let mut keys = vec![u16::MAX; through.len()];
    let mut costly = vec![];
    let mut work = 0;
    for (p, &x) in through.iter().enumerate() {
        if x as usize > threshold && x <= 512 {
            work += x as usize;
            if work > 500_000 || costly.len() >= 8192 {
                return None;
            }
            keys[p] = costly.len() as u16;
            costly.push((p, Vec::with_capacity(x as usize)));
        }
    }
    for (i, s) in slices.iter().enumerate() {
        s.pairs(b, |x, y, p| {
            if keys[p] != u16::MAX {
                costly[keys[p] as usize].1.push((i, x, y))
            }
        });
    }
    let mut counts = vec![0u16; through.len()];
    let mut row = vec![];
    let mut prices = vec![];
    for (p, labels) in costly {
        if stop() {
            return None;
        }
        row.clear();
        prices.clear();
        let mut ends = vec![0];
        for (i, x, y) in labels {
            slices[i].pairs(b, |u, v, q| {
                if (u & y).count_ones() % 2 == 0 && (v & x).count_ones() % 2 == 0 {
                    row.push((u, v, q));
                    counts[q] += 1;
                }
            });
            ends.push(row.len());
        }
        for pair in ends.windows(2) {
            prices.push(price(&row[pair[0]..pair[1]], &counts, 5))
        }
        let cap = affordable(&mut prices, r - 1)?;
        if cap == 0 {
            return None;
        }
        through[p] = cap as u16;
        for &(_, _, q) in &row {
            counts[q] = 0;
        }
    }
    let mut outer = Vec::with_capacity(hs.len());
    for s in slices {
        if stop() {
            return None;
        }
        row.clear();
        s.pairs(b, |x, y, p| row.push((x, y, p)));
        outer.push(price(&row, &through, 6));
    }
    affordable(&mut outer, r)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compatible_discounts_and_ties() {
        assert_eq!(affordable(&mut [SCALE, SCALE, SCALE], 2), Some(2));
        let costs = [8, 7, 6, 5];
        let links = [0b1100, 0b1100, 0b1000, 0];
        assert_eq!(saving(&costs, &links, 15, 2), 14);
        assert_eq!(saving(&costs, &links, 15, 3), 19);
        // Every coordinate basis is allowed. Charge can never exceed its
        // actual price, even when some of its offers missed the shortlist.
        for k in 2..=6 {
            let s = Slice::new(&(0..k).map(|i| 1 << i).collect::<Vec<_>>(), k).unwrap();
            let mut list = vec![];
            s.pairs(k, |x, y, p| list.push((x, y, p)));
            for salt in 1..=16 {
                let through: Vec<_> = (0..1 << (k + k))
                    .map(|p| 1 + ((p * salt) % 17) as u16)
                    .collect();
                let actual: u64 = (0..k)
                    .map(|i| SCALE / u64::from(through[(1 << i) + (1 << (i + k))]))
                    .sum();
                assert!(price(&list, &through, k) <= actual);
            }
        }
    }
}
