//! Check the finite hypotheses for the SS4 rank-26 proof and two length-32 models.
//! Compile with rustc --edition 2024 -O -C overflow-checks=yes ss4_26.rs -o check
//! See SS4-26-proof-v1.md for the implication from support data to word counts.
#![crate_name = "ss4_26"]
fn rank(m: &[u16]) -> usize {
    let mut t = [0u16; 16];
    let mut n = 0;
    for mut x in m.iter().copied() {
        while x != 0 {
            let j = x.trailing_zeros() as usize;
            if t[j] != 0 {
                x ^= t[j];
            } else {
                t[j] = x;
                n += 1;
                break;
            }
        }
    }
    n
}
fn outer(a: usize, b: usize) -> u16 {
    let mut x = 0;
    for i in 0..4 {
        for j in 0..4 {
            if ((a >> i) & (b >> j)) & 1 != 0 {
                x |= 1 << (4 * i + j)
            }
        }
    }
    x
}
fn products() -> Vec<u16> {
    let mut basis = vec![];
    for i in 0..4 {
        for j in i..4 {
            basis.push(outer(1 << i, 1 << j) | outer(1 << j, 1 << i));
        }
    }
    let mut output = vec![];
    for &a in &basis {
        for &b in &basis {
            let mut ab = 0;
            for i in 0..4 {
                for j in 0..4 {
                    for k in 0..4 {
                        ab ^= (((a >> (i * 4 + k)) & (b >> (k * 4 + j))) & 1) << (4 * i + j);
                    }
                }
            }
            output.push(ab);
        }
    }
    output
}
fn span(rows: &[u16]) -> Vec<u16> {
    let mut span = vec![0];
    for &row in rows {
        if !span.contains(&row) {
            for k in 0..span.len() {
                span.push(span[k] ^ row);
            }
        }
    }
    span.swap_remove(0);
    span
}

// Keep the redundant zero row so the quotient map needs no relabeling.
type Matrix = [u16; 10];
fn contractions(p: &[u16], a: usize, b: usize, n: usize) -> Vec<Matrix> {
    assert_eq!(p.len(), a * b);
    let mut cs = vec![[0u16; 10]; 1 << n];
    for h in 1usize..(1 << n) {
        if h.is_power_of_two() {
            for (i, row) in p.chunks_exact(b).enumerate() {
                for (j, &mask) in row.iter().enumerate() {
                    if mask & h as u16 != 0 {
                        cs[h][i] |= 1 << j;
                    }
                }
            }
        } else {
            let low = h & h.wrapping_neg();
            for i in 0..a {
                cs[h][i] = cs[low][i] ^ cs[h - low][i];
            }
        }
    }
    cs
}
fn insert(p: &mut Matrix, mut x: u16) {
    while x != 0 {
        let i = x.trailing_zeros() as usize;
        if p[i] == 0 {
            p[i] = x;
            break;
        }
        x ^= p[i];
    }
}
// E nonempty errors occupy K nonzero cosets. Moving one error from a load
// to one at least two smaller reduces the number of colliding pairs.
fn collision_floor(n: usize, r: usize) -> usize {
    assert!(r > n && r <= 31);
    let e = r * (r + 1) / 2;
    let k = (1usize << (r - n)) - 1;
    let q = e / k;
    k * q * q.saturating_sub(1) / 2 + q * (e % k)
}
fn packing(n: usize) -> usize {
    (n..).find(|&r| (1usize << (r - n)) > r).unwrap()
}
mod direct26 {
    //! Direct SS4 check. Include the diagonal among the 16 supports for weight four.
    use super::{Matrix, contractions, insert, outer, products, rank, span};
    use std::collections::BTreeSet;

    fn transpose(input: Matrix) -> Matrix {
        let mut out = [0; 10];
        for i in 0..10 {
            for j in 0..10 {
                out[i] |= ((input[j] >> i) & 1) << j;
            }
        }
        out
    }
    fn x(u: u16, v: u16) -> u16 {
        let mut bits = 0;
        for i in (0..4).rev() {
            for j in (i..4).rev() {
                let a = (u >> i) & (v >> j);
                let b = if i == j { 0 } else { (u >> j) & (v >> i) };
                bits = bits * 2 + ((a ^ b) & 1);
            }
        }
        bits
    }
    fn regular(u: u16) -> BTreeSet<u16> {
        (1..16).map(|v| x(u, v)).collect()
    }
    fn support(m: Matrix) -> BTreeSet<u16> {
        span(&m).into_iter().collect()
    }
    fn diagonal() -> BTreeSet<u16> {
        (1..16).map(|v| x(v, v)).collect()
    }

    fn axis(masks: &[Matrix], label: &str) {
        let mut membership = [0usize; 1024];
        let mut hyperplanes = 0;
        let mut distances = [0; 11];
        let mut opposite = [0; 11];
        let mut intersections = 0;
        for u in 1u16..16 {
            let space = regular(u);
            let mut kernel = BTreeSet::new();
            assert_eq!(space.len(), 15);
            for &a in &space {
                membership[a as usize] += 1;
            }
            for v in 1u16..16 {
                let h = outer(u as usize, v as usize);
                assert!(kernel.insert(h));
                let m = masks[h as usize];
                assert_eq!(support(transpose(m)), space);
                assert_eq!(support(m), regular(v));
                for w in 1..v {
                    assert_eq!(regular(v).intersection(&regular(w)).count(), 1);
                    intersections += 1;
                }
            }
            let mut pivots = [0; 10];
            for i in 0..4 {
                insert(&mut pivots, x(u, 1 << i));
            }
            assert_eq!(support(pivots), space);
            let mut projected = Vec::with_capacity(1024);
            for a in 0..1024 {
                let mut z = a;
                for &p in &pivots {
                    if p != 0 && (z >> p.trailing_zeros()) & 1 != 0 {
                        z ^= p;
                    }
                }
                projected.push(z);
            }
            let mut least = 10;
            let mut zeros = 0;
            for (h, m) in masks.iter().enumerate().skip(1) {
                let t = transpose(*m).map(|a| projected[a as usize]);
                let d = rank(&t);
                if d == 0 {
                    assert!(kernel.contains(&(h as u16)));
                    zeros += 1;
                } else {
                    least = least.min(d);
                }
            }
            assert_eq!(zeros, 15);
            assert!(least >= 3);
            distances[least] += 1;
            for b in 1u16..16 {
                let mut rows = Vec::new();
                for v in 1u16..16 {
                    if (b & v).count_ones() % 2 == 0 {
                        rows.extend(masks[outer(u as usize, v as usize) as usize]);
                    }
                }
                let d = rank(&rows);
                assert!(d >= 9);
                opposite[d] += 1;
                hyperplanes += 1;
            }
        }
        let identity = 0x8421;
        assert_eq!(support(transpose(masks[identity])), diagonal());
        for a in diagonal() {
            membership[a as usize] += 1;
        }
        let mut counts = [0usize; 3];
        for &m in &membership[1..] {
            counts[m] += 1;
        }
        assert_eq!(counts, [903, 0, 120]);
        println!(
            "Axis {label} projected minima {distances:?}, {intersections} intersections, {hyperplanes} hyperplane ranks {opposite:?}, support memberships 0/1/2 = {counts:?} including diagonal."
        );
    }

    pub(super) fn prove() {
        let masks = contractions(&products(), 10, 10, 16);
        let mut hist = [0; 11];
        for m in &masks[1..] {
            hist[rank(m)] += 1;
        }
        assert_eq!(hist, [0, 0, 0, 0, 226, 0, 4145, 6160, 24892, 20320, 9792]);
        println!("SS4 output spectrum {hist:?}");
        assert_eq!(rank(&masks[0x8421]), 4);
        axis(&masks, "A");
        // Swapping the inputs transposes both matrix coefficients and C masks.
        let mut other = masks.clone();
        for h in 0..65536 {
            let mut z = 0;
            for i in 0..4 {
                for j in 0..4 {
                    z |= ((h >> (i * 4 + j)) & 1) << (4 * j + i);
                }
            }
            other[h] = transpose(masks[z]);
        }
        assert_eq!(other, masks);
        axis(&other, "B");
        let r = 25;
        let outside = super::packing(12);
        assert_eq!(outside, 17);
        for k in 7..=r {
            let l = r - k;
            assert!(l < outside || (l - outside < 2 && k < 9));
        }
        for a in 4..=5 {
            for b in 4..=5 {
                let min_union = if (a, b) == (4, 4) {
                    7
                } else {
                    (a + b + 4 + 1) / 2
                };
                assert!(min_union > 6);
            }
        }
        let (bound, required) = collision_bounds(16, r, hist[4], hist[5], (2 * r) / 4, 32);
        assert_eq!((bound, required), (1020, 1125));
        assert!(bound < required);
        println!(
            "Puncturing all coordinates, collisions at most {bound}, at least {required}. SS4 rank >= 26."
        );
    }

    // Let f and g denote counts of words of weights four and five respectively.
    // d4 and d5 count masks of those contraction ranks. Certificates may replace
    // the plain limits on f and 2f+g by independently established smaller limits.
    fn collision_bounds(
        n: usize,
        r: usize,
        d4: usize,
        d5: usize,
        f_limit: usize,
        weighted_limit: usize,
    ) -> (usize, usize) {
        assert!(r >= 4 && r - 1 > n);
        let mut bound = 0;
        for f in 0..=d4.min(f_limit) {
            for g in 0..=(d4 + d5 - f) {
                if 2 * f + g <= weighted_limit && (r >= 5 || g == 0) {
                    bound = bound.max(3 * (r * f + 5 * g));
                }
            }
        }
        (bound, r * super::collision_floor(n, r - 1))
    }
}
const MODELS: [[[u16; 3]; 32]; 2] = [
    [
        [14, 15, 4369],
        [768, 584, 32904],
        [773, 8, 4104],
        [934, 256, 18432],
        [108, 36, 582],
        [485, 4, 260],
        [328, 840, 34952],
        [298, 288, 25152],
        [18, 112, 8736],
        [9, 7, 273],
        [586, 328, 2184],
        [576, 776, 34824],
        [292, 420, 17476],
        [132, 416, 17472],
        [444, 32, 576],
        [3, 13, 4353],
        [90, 98, 8706],
        [326, 12, 20740],
        [80, 50, 546],
        [202, 292, 16452],
        [160, 388, 17412],
        [816, 64, 8320],
        [326, 264, 18444],
        [5, 11, 4113],
        [298, 320, 10880],
        [384, 164, 1092],
        [75, 14, 4368],
        [520, 832, 34944],
        [48, 82, 8226],
        [53, 2, 18],
        [108, 6, 786],
        [98, 114, 8738],
    ],
    [
        [520, 832, 34944],
        [48, 82, 8226],
        [132, 416, 17472],
        [328, 840, 34952],
        [9, 7, 273],
        [768, 584, 32904],
        [630, 64, 8320],
        [250, 32, 576],
        [579, 8, 4104],
        [14, 15, 4369],
        [298, 6, 340],
        [18, 112, 8736],
        [98, 114, 8738],
        [292, 420, 17476],
        [163, 4, 260],
        [284, 98, 8706],
        [326, 72, 8330],
        [108, 96, 10880],
        [780, 328, 2184],
        [80, 50, 546],
        [108, 288, 18624],
        [736, 256, 18432],
        [371, 2, 18],
        [160, 388, 17412],
        [396, 292, 16452],
        [326, 10, 12306],
        [576, 776, 34824],
        [5, 11, 4113],
        [3, 13, 4353],
        [298, 34, 582],
        [384, 164, 1092],
        [269, 14, 4368],
    ],
];
fn main() {
    direct26::prove();
    let target = products();
    for model in MODELS {
        let mut table = [0u16; 100];
        for [a, b, c] in model {
            assert!((1..1024).contains(&a) && (1..1024).contains(&b) && c != 0);
            for i in 0..10 {
                for j in 0..10 {
                    if (a >> i) & (b >> j) & 1 != 0 {
                        table[10 * i + j] ^= c;
                    }
                }
            }
        }
        assert_eq!(table.as_slice(), target.as_slice());
    }
    println!("Both length-32 models agree on all 100 products. Certified interval [26,32].");
}
