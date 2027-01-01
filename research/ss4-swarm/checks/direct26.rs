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

pub(super) fn check_bfs(cs: &[Matrix], n: usize, d4: usize, exact: usize, max_r: usize) -> usize {
    let d5 = cs.iter().skip(1).filter(|m| rank(&m[..]) == 5).count();
    let mut cuts = 0;
    for r in 4.max(n + 2)..=max_r {
        let (upper, need) = collision_bounds(n, r, d4, d5, d4, 2 * d4 + d5);
        if upper < need {
            cuts += 1;
            assert!(r < exact);
        }
    }
    cuts
}

// A full breadth-first ball of radius two on both sides, plus one middle
// edge, suffices to decide rank <= 5 in this 32-bit test case.
pub(super) fn nontrivial_bfs() {
    use std::collections::HashSet;
    fn atom(a: u32, b: u32, c: u32) -> u32 {
        let mut t = 0;
        for i in 0..4 {
            for j in 0..4 {
                if (a >> i) & (b >> j) & 1 != 0 {
                    t |= c << (2 * (i * 4 + j));
                }
            }
        }
        t
    }
    let mut target = 0;
    for offset in [0, 2] {
        for (x, z) in [(1, 3), (2, 1), (3, 2)] {
            target ^= atom(x << offset, x << offset, z);
        }
    }
    let p: Vec<u16> = (0..16).map(|i| ((target >> (2 * i)) & 3) as u16).collect();
    let cs = contractions(&p, 4, 4, 2);
    let f = super::facts(&cs).unwrap();
    assert_eq!((f.threes, f.fours), (0, 3));
    let mut edges = vec![];
    for x in 1..16 {
        for y in 1..16 {
            for z in 1..4 {
                edges.push(atom(x, y, z));
            }
        }
    }
    let mut ball = HashSet::from([0]);
    ball.extend(edges.iter().copied());
    for (i, &e) in edges.iter().enumerate() {
        for &g in &edges[..i] {
            ball.insert(e ^ g);
        }
    }
    for &e in &edges {
        let other = target ^ e;
        assert!(!ball.iter().any(|&v| ball.contains(&(other ^ v))));
    }
    // Zero is also excluded by the rank-four slices. The six-term construction is exact.
    assert_eq!(collision_bounds(2, 5, 3, 0, 3, 6), (45, 60));
    assert_eq!(collision_bounds(2, 6, 3, 0, 3, 6), (54, 54));
    let cuts = check_bfs(&cs, 2, 3, 6, 17);
    assert_eq!(cuts, 2); // Both four and five are ruled out.
    println!(
        "4x4x2 test, {} atoms, {} states within radius two. Exact rank 6. Punctures reject caps 4 and 5 (45 < 60), allow cap 6 (54 = 54). Zero false cuts.",
        edges.len(),
        ball.len()
    );
}
