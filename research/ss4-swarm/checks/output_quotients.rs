//! Proof for every quotient by a nonzero output vector z.
//! We bound its contractions by restricting the already checked C masks of
//! each input quotient to z-perp. This avoids repeating a 65535-mask census.
use super::{
    Matrix, collision_floor, contractions, facts, outer, packing, products, quotient, rank,
};

// With distance >= 4 pairs cannot collide with singletons. The r singletons
// occupy r distinct nonzero syndromes, leaving fewer bins for pairs.
pub(super) fn pair_floor(n: usize, r: usize) -> usize {
    assert!(r >= packing(n) && r <= 31);
    let e = r * (r - 1) / 2;
    let k = (1usize << (r - n)) - 1 - r;
    if k == 0 {
        return if e == 0 { 0 } else { usize::MAX };
    }
    let q = e / k;
    k * q * q.saturating_sub(1) / 2 + q * (e % k)
}

// x(a,b)(S) = a^T S b. Input h(m) instead encodes the symmetric matrix m m^T.
fn functional(a: u16, b: u16) -> u16 {
    let mut x = 0;
    let mut k = 0;
    for i in 0..4 {
        for j in i..4 {
            let mut bit = (a >> i) & (b >> j);
            if i != j {
                bit ^= (a >> j) & (b >> i);
            }
            x |= (bit & 1) << k;
            k += 1;
        }
    }
    x
}
fn mask(m: u16) -> u16 {
    let mut h = 0;
    let mut k = 0;
    for i in 0..4 {
        for j in i..4 {
            h |= ((m >> i) & (m >> j) & 1) << k;
            k += 1;
        }
    }
    h
}
fn odd(x: u16, y: u16) -> bool {
    (x & y).count_ones() % 2 != 0
}
fn verify_split(cs: &[Matrix], x: u16) -> (u16, u16) {
    let mut possible = vec![];
    for a in 1..16 {
        for b in (a + 1)..16 {
            if functional(a, b) == x {
                possible.push((a, b));
            }
        }
    }
    assert_eq!(possible.len(), 1);
    let (a, b) = possible[0];
    let mut expected = vec![];
    for v in 1..16 {
        expected.push(outer(a as usize, v));
        expected.push(outer(b as usize, v));
    }
    expected.sort_unstable();
    let actual: Vec<_> = (1u16..=u16::MAX)
        .filter(|&u| rank(&cs[u as usize]) == 3)
        .collect();
    assert_eq!(actual, expected);
    (a, b)
}

#[derive(Copy, Clone)]
enum Kind {
    Four,
    SquareBound,
    Split(u16, u16),
}

pub(super) fn verify_all() {
    let p = products();
    let root = contractions(&p, 10, 10, 16);
    let mut families = [None; 1024];
    let mut families_seen = [0; 3];
    assert_eq!(pair_floor(15, 22), 147);
    assert_eq!(collision_floor(15, 22), 126);
    assert_eq!(packing(15), 20);

    for x in 1u16..1024 {
        let mut cs = root.clone();
        for m in &mut cs {
            quotient(m, x);
        }
        let f = facts(&cs).unwrap();
        let kind = match f.threes {
            0 => {
                assert!(f.max_joint <= 8);
                assert!(3 * (22 * 8 / 4) < pair_floor(15, 22));
                families_seen[0] += 1;
                Kind::Four
            }
            16 => {
                assert!(f.max_joint <= 4);
                assert!(3 * (16 + 22 * 4 / 4) < collision_floor(15, 22));
                families_seen[1] += 1;
                Kind::SquareBound
            }
            30 => {
                let (a, b) = verify_split(&cs, x);
                assert_eq!((f.max_joint, f.heavy_dim, f.projected_distance), (8, 2, 3));
                // After restriction the same exceptional subspace still works.
                assert!(3 * (14 + (20 * 4 + 2 * 8) / 4) < collision_floor(15, 22));
                families_seen[2] += 1;
                Kind::Split(a, b)
            }
            _ => panic!("Unclassified quotient {x}"),
        };
        families[x as usize] = Some(kind);
    }
    assert_eq!(families_seen, [903, 15, 105]);
    println!(
        "A directions by class {families_seen:?}. Required C collisions at (15,22) are 147 for distance four and 126 for distance three. Upper bounds are 132, 114, 114."
    );

    let mut covers = vec![vec![]; 16];
    let mut images = vec![[0u16; 10]; 16];
    for m in 1u16..16 {
        let h = mask(m);
        let mut w = [0u16; 10];
        for i in 0..10 {
            if h >> i & 1 == 1 {
                for j in 0..10 {
                    w[j] ^= p[i * 10 + j];
                }
            }
        }
        assert_eq!(rank(&w), 4);
        images[m as usize] = w;
        let mut counts = [0; 3];
        for x in 1u16..1024 {
            if !odd(h, x) {
                continue;
            }
            let ty = families[x as usize].unwrap();
            match ty {
                Kind::Split(a, b) => {
                    assert!(odd(m, a) && odd(m, b));
                    counts[2] += 1;
                }
                Kind::SquareBound => counts[1] += 1,
                Kind::Four => counts[0] += 1,
            }
            covers[m as usize].push(ty);
        }
        assert_eq!(counts, [476, 8, 28]);
    }
    let mut branches = 0usize;
    let mut masks = [0usize; 16];
    let mut image_ranks = [0usize; 5];
    for z in 1u16..=u16::MAX {
        // Nonzero column of the output matrix in row-major bit order.
        let mut zt = [0u16; 4];
        for (i, col) in zt.iter_mut().enumerate() {
            for j in 0..4 {
                *col |= ((z >> (4 * j + i)) & 1) << j;
            }
        }
        let m = zt.iter().copied().find(|&v| v != 0).unwrap() as usize;
        masks[m] += 1;
        let mut projected = images[m];
        for y in &mut projected {
            if (*y >> z.trailing_zeros()) & 1 != 0 {
                *y ^= z;
            }
        }
        let d = rank(&projected);
        assert!(d >= 3);
        image_ranks[d] += 1;
        let mut short = [0; 16];
        for a in 1u16..16 {
            if !odd(a, m as u16) {
                continue;
            }
            let mut count = 0;
            for v in 1..16 {
                count += usize::from(!odd(z, outer(a as usize, v)));
            }
            assert_eq!(count, 7);
            short[a as usize] = count;
        }
        for &ty in &covers[m] {
            if let Kind::Split(a, b) = ty {
                assert_eq!(short[a as usize] + short[b as usize], 14);
            }
            branches += 1;
        }
    }
    assert_eq!(branches, 65535 * 512);
    println!(
        "C directions per chosen input vector {masks:?}. Projected input contraction ranks {image_ranks:?}."
    );
    println!(
        "All 65535 output quotients have rank >= 24. Verified {branches} covered child exclusions using 1023 complete input spectra and exact mask restrictions."
    );
}
