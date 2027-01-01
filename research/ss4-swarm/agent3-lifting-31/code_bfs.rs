// Exhaustive subspace BFS for tensors of format 4 by d by 2, d = 7 or 8,
// up to a change of basis on the middle factor, of middle flattening rank d.
// Each rank-one step adds one 4-by-2 matrix to the current span.
#[allow(dead_code)]
#[path = "core.rs"]
mod ss;
use ss::rank;
use std::collections::{HashSet, VecDeque};

fn add(mut basis: u64, mut x: u8) -> u64 {
    for i in 0..8 {
        if x >> i & 1 == 1 {
            x ^= (basis >> (8 * i)) as u8;
        }
    }
    if x == 0 {
        return basis;
    }
    let pivot = x.trailing_zeros();
    for i in 0..8 {
        if basis >> (8 * i + pivot) & 1 == 1 {
            basis ^= (x as u64) << (8 * i);
        }
    }
    basis | ((x as u64) << (8 * pivot))
}
fn dim(b: u64) -> usize {
    (0..8).filter(|i| (b >> (8 * i)) as u8 != 0).count()
}
fn allowed(n: usize) -> bool {
    if n < 4 {
        return false;
    }
    let p = n * (n - 1) / 2;
    let t = n * (n - 1) * (n - 2) / 6;
    let count = 1usize << (n - 2);
    if count < 1 + n {
        return false;
    }
    let bins = count - 1 - n;
    (0..=n).any(|w| {
        if 6 * w > p || p - 3 * w > bins {
            return false;
        }
        let empty = bins - (p - 3 * w);
        t <= 4 * w + 2 * (3 * w) + 7 * (p - 6 * w) + (2 * n / 3) * empty
    })
}
// Test all code inequalities on one shortest decomposition.
fn audit(history: u64, d: usize) -> bool {
    let mut support = Vec::new();
    let mut code = vec![0usize];
    for lambda in 1u8..4 {
        let mut rows = [0u16; 4];
        let mut w = 0;
        for i in 0..d {
            let z = (history >> (8 * i)) as u8;
            let col = match lambda {
                1 => z & 15,
                2 => z >> 4,
                _ => (z & 15) ^ (z >> 4),
            };
            if col != 0 {
                w |= 1 << i;
            }
            for k in 0..4 {
                rows[k] |= (((col >> k) & 1) as u16) << i;
            }
        }
        if rank(rows) != 4 {
            return false;
        }
        for r in &support {
            if rank(rows.into_iter().chain(*r)) < 7 {
                return false;
            }
        }
        support.push(rows);
        code.push(w);
    }
    let mut incidence = vec![0; 1 << d];
    for r in &support {
        for mask in 1..16 {
            let x = (0..4).fold(0, |x, i| if mask >> i & 1 == 0 { x } else { x ^ r[i] }) as usize;
            incidence[x] += 1;
        }
    }
    if incidence.into_iter().max().unwrap() > 2 {
        return false;
    }
    let syn = |x: usize| code.iter().map(|w| x ^ w).min().unwrap();
    let mut pairs = vec![0; 1 << d];
    let mut triples = vec![0; 1 << d];
    for i in 0..d {
        for j in i + 1..d {
            pairs[syn((1 << i) | (1 << j))] += 1;
            for k in j + 1..d {
                triples[syn((1 << i) | (1 << j) | (1 << k))] += 1;
            }
        }
    }
    let w = code.iter().filter(|x| x.count_ones() == 4).count();
    assert!(w <= d);
    assert_eq!(pairs.iter().filter(|&&m| m == 2).count(), 3 * w);
    assert_eq!((0..d).map(|i| triples[syn(1 << i)]).sum::<usize>(), 4 * w);
    for (m, t) in pairs.into_iter().zip(triples) {
        assert!(m <= 2 && t <= 2 * d / 3);
        if m == 1 {
            assert!(t <= 7);
        }
        if m == 2 {
            assert!(t <= 2);
        }
    }
    true
}
fn main() {
    let atoms = (1..16u8)
        .flat_map(|x| [x, x << 4, x | (x << 4)])
        .collect::<Vec<_>>();
    let mut seen = HashSet::from([0u64]);
    let mut q = VecDeque::from([(0u64, 0u64, 0usize)]);
    let mut counts = [0usize; 9];
    let mut good = [0usize; 9];
    let mut checks = 0;
    let mut cuts = 0;
    while let Some((b, h, d)) = q.pop_front() {
        assert_eq!(dim(b), d);
        counts[d] += 1;
        if d >= 7 && audit(h, d) {
            good[d] += 1;
            for n in 0..=9 {
                checks += 1;
                if !allowed(n) {
                    cuts += 1;
                    assert!(d > n);
                }
            }
        }
        if d == 8 {
            continue;
        }
        for &a in &atoms {
            let c = add(b, a);
            if c != b && seen.insert(c) {
                q.push_back((c, h | ((a as u64) << (8 * d)), d + 1));
            }
        }
    }
    assert_eq!((counts[7], counts[8]), (255, 1));
    assert_eq!((good[7], good[8]), (210, 1));
    println!("Rank-one BFS spaces {} hyperplanes {} full spaces {} eligible {} + {} caps {} cuts {} false cuts 0",seen.len(),counts[7],counts[8],good[7],good[8],checks,cuts);
}
