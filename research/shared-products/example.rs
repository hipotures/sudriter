//! Benchmark input and candidate rows for binary matrix multiplication.
//! All dimensions and layout assumptions in this file belong to the fixture.
//! The checker obtains every contraction, inverse equation and rank anew.
mod search;
use search::Problem;
use std::fmt::Write;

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
fn tensor() -> String {
    let mut out = String::from("9 9 9\n");
    for i in 0..9 {
        for j in 0..9 {
            let v = if i % 3 == j / 3 {
                1 << (3 * (i / 3) + j % 3)
            } else {
                0
            };
            if j > 0 {
                out.push(' ');
            }
            write!(out, "{v}").unwrap();
        }
        out.push('\n');
    }
    out
}
fn main() {
    let d: Vec<_> = (0..512).filter(|&x| rank(x) == 3).collect();
    let unit = (1 << 0) | (1 << 4) | (1 << 8);
    let inv: Vec<_> = (0..512)
        .map(|h| d.iter().copied().find(|&q| mul(h, q) == unit).unwrap_or(0))
        .collect();
    let mut base: Vec<_> = (1..512).map(|x| ([x, 0, 0], 3 * rank(x))).collect();
    let mut groups = std::collections::BTreeMap::new();
    for &i in &d {
        for &j in &d {
            if j >= i {
                break;
            }
            let k = inv[inv[i] ^ inv[j]];
            if k != 0 && k < j {
                let mut key = [i, j, k, i ^ j, i ^ k, j ^ k, i ^ j ^ k];
                key.sort_unstable();
                groups
                    .entry(key)
                    .or_insert_with(Vec::new)
                    .push(([i, j, k], 27));
                base.push(([i, j, k], 27));
            }
        }
    }
    let groups: Vec<_> = groups.into_values().collect();
    println!("{} joint projection groups", groups.len());
    let mut dual = vec![vec![]; 512];
    for (g, list) in dual.iter_mut().enumerate() {
        for h in 1..512 {
            if rank(h) == 2 && mul(mul(h, g), h) == h {
                list.push(h);
            }
        }
    }
    let mut extra = vec![];
    for &x in &d {
        for &y in &d {
            if x >= y {
                continue;
            }
            for &z in &dual[inv[x] ^ inv[y]] {
                extra.push(([x, y, z], 24));
            }
        }
    }
    let costs = (0..512).map(rank).collect();
    let phi = (0..3)
        .map(|i| (0..3).map(|j| 1 << (3 * i + j)).collect())
        .collect();
    let units: Vec<_> = (0..9).map(|i| 1 << i).collect();
    let mut actions = vec![];
    for c in 0..2 {
        for shear in [false, true] {
            let mut m = [units.clone(), units.clone(), units.clone()];
            let dest = 2 - c;
            for i in 0..3 {
                for j in 0..3 {
                    let a = |k: usize| if c == 0 { 3 * k + j } else { 3 * j + k };
                    if shear {
                        if i == 0 {
                            m[0][a(i)] ^= 1usize << a(1);
                        }
                        if i == 1 {
                            m[dest][3 * i + j] ^= 1 << j;
                        }
                    } else {
                        m[0][a(i)] = 1 << a((i + 2) % 3);
                        m[dest][3 * i + j] = 1 << (3 * ((i + 2) % 3) + j);
                    }
                }
            }
            actions.push((false, m));
        }
    }
    actions.push((
        true,
        [
            (0..9).map(|j| 1 << (3 * (j % 3) + j / 3)).collect(),
            units.clone(),
            units,
        ],
    ));
    let mut p = Problem {
        cap: 19,
        phi,
        flat: 27,
        costs,
        actions,
        groups,
        base,
        extra,
    };
    for cap in (19..=22).rev() {
        p.cap = cap;
        println!(
            "cap {cap}, groups excluding a pair {}",
            search::pair_groups(&p)
        );
    }
    let proof = search::propose(&p).expect("inconclusive search");
    std::fs::write("mm3.tensor", tensor()).unwrap();
    std::fs::write("mm3.sp", proof).unwrap();
}
