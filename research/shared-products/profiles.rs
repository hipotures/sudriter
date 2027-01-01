//! Stress test on one known model. None of the rejected count profiles
//! constitutes a refutation of an unconstrained parent at the same cap.
use std::collections::BTreeMap;

const MODEL: [[usize; 3]; 23] = [
    [415, 16, 2],
    [9, 18, 24],
    [16, 379, 8],
    [25, 19, 26],
    [24, 3, 18],
    [1, 1, 351],
    [193, 37, 324],
    [65, 36, 320],
    [192, 5, 260],
    [247, 32, 4],
    [128, 253, 64],
    [388, 208, 194],
    [260, 144, 192],
    [4, 64, 239],
    [384, 192, 130],
    [52, 352, 44],
    [36, 288, 40],
    [48, 320, 36],
    [2, 8, 1],
    [32, 128, 16],
    [8, 4, 32],
    [64, 2, 128],
    [256, 256, 256],
];
fn rank(x: usize) -> usize {
    let a = x & 7;
    let b = (x >> 3) & 7;
    let c = (x >> 6) & 7;
    if x == 0 {
        0
    } else if ![a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c].contains(&0) {
        3
    } else if [a, b, c]
        .into_iter()
        .all(|v| v == 0 || v == a.max(b).max(c))
    {
        1
    } else {
        2
    }
}

fn mul(x: usize, y: usize) -> usize {
    let mut z = 0;
    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                z ^= ((x >> (3 * i + k)) & (y >> (3 * k + j)) & 1) << (3 * i + j);
            }
        }
    }
    z
}

fn weights(terms: &[usize]) -> Vec<usize> {
    (0usize..512)
        .map(|h| {
            terms
                .iter()
                .filter(|&&a| (h & a).count_ones() % 2 != 0)
                .count()
        })
        .collect()
}
fn charge(w: &[usize], x: usize, y: usize, z: usize) -> usize {
    let v = 3 * (w[x] + w[y] + w[z]) + w[x ^ y] + w[x ^ z] + w[y ^ z] - w[x ^ y ^ z];
    assert_eq!(v % 4, 0);
    v / 4
}
fn main() {
    for i in 0..9 {
        for j in 0..9 {
            for k in 0..9 {
                let bit = MODEL.iter().fold(0usize, |x, &[a, b, c]| {
                    x ^ ((a >> i) & (b >> j) & (c >> k) & 1)
                });
                assert_eq!(
                    bit,
                    usize::from(i / 3 == k / 3 && i % 3 == j / 3 && j % 3 == k % 3)
                );
            }
        }
    }
    let d: Vec<_> = (0..512).map(rank).collect();
    let mut inv = vec![vec![]; 512];
    let mut ok = vec![[false; 512]; 512];
    for x in 1..512 {
        for g in 0..512 {
            if mul(mul(x, g), x) == x {
                inv[x].push(g);
                ok[x][g] = true;
            }
        }
    }
    let full: Vec<_> = (0..512).filter(|&x| d[x] == 3).collect();
    let mut base = vec![];
    for (i, &x) in full.iter().enumerate() {
        for &y in &full[..i] {
            let g = inv[x][0] ^ inv[y][0];
            for z in 1..512 {
                if ((d[z] == 3 && z < y) || d[z] == 2) && ok[z][g] {
                    base.push((x, y, z));
                }
            }
        }
    }
    let mut total = [0; 3];
    for omit in 0..=MODEL.len() {
        let a: Vec<_> = MODEL
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != omit)
            .map(|(_, t)| t[0])
            .collect();
        let control = omit == MODEL.len();
        let w = weights(&a);
        let passes = a.iter().map(|&x| d[x]).sum::<usize>() >= 27
            && (1..512).all(|x| w[x] >= 3 * d[x])
            && base
                .iter()
                .all(|&(x, y, z)| charge(&w, x, y, z) >= 3 * (d[x] + d[y] + d[z]));
        if !passes {
            assert!(!control);
            total[0] += 1;
            continue;
        }
        // The large slice is the transposed mask tensored with identity.
        // Tensoring transposed inner inverses with identity preserves
        // both the inverse equations and the zero-sum relation.
        let mut bad = BTreeMap::new();
        for x in 1..512 {
            for y in 1..x {
                for z in 1..y {
                    let need = 3 * (d[x] + d[y] + d[z]);
                    let paid = charge(&w, x, y, z);
                    if paid >= need {
                        continue;
                    }
                    let mut ids = [x, y, z];
                    ids.sort_by_key(|&h| inv[h].len());
                    let [i, j, k] = ids;
                    if let Some((g, h)) = inv[i]
                        .iter()
                        .find_map(|&g| inv[j].iter().find(|&&h| ok[k][g ^ h]).map(|&h| (g, h)))
                    {
                        if bad.is_empty() {
                            println!("Delete term {omit} (zero based), masks {ids:?}, inner inverses {g}, {h}, {}, charge {paid} < {need}",g^h);
                        }
                        *bad.entry((d[i], d[j], d[k])).or_insert(0usize) += 1;
                    }
                }
            }
        }
        if control {
            assert!(bad.is_empty());
            println!("Full 23-term control passed on all mask triples.");
        } else {
            total[if bad.is_empty() { 2 } else { 1 }] += 1;
            println!(" Violations by mask ranks {bad:?}");
        }
    }
    println!("{} base triples. Of 23 one-term deletions, {} rejected by the base, {} more by all triples, {} survive.",base.len(),total[0],total[1],total[2]);
}
