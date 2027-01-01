// Independent finite certificate for the lower bound. No model input is used.
#[allow(dead_code)]
#[path = "core.rs"]
mod ss;
use ss::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

// Return masks containing each nonzero vector, keyed by distinct support spaces.
fn classes(rows: &[[u16; 10]]) -> (Vec<u16>, Vec<u16>) {
    let mut ids = BTreeMap::new();
    let mut labels = Vec::new();
    for b in rows {
        let mut words = BTreeSet::from([0]);
        for w in b {
            let d = words.iter().map(|&x| x ^ w).collect::<Vec<_>>();
            words.extend(d);
        }
        assert_eq!(words.len(), 16);
        let id = 1u16.checked_shl(ids.len() as u32);
        labels.push(*ids.entry(words).or_insert_with(|| id.unwrap()));
    }
    assert_eq!(ids.len(), 16);
    let mut masks = vec![0u16; 1024];
    for (w, id) in ids {
        for y in w {
            if y != 0 {
                masks[y as usize] |= id;
            }
        }
    }
    assert!(masks.iter().all(|m| m.count_ones() <= 2));
    (masks, labels)
}

fn signatures(masks: &[u16]) -> BTreeSet<(u16, u16)> {
    let mut out = BTreeSet::new();
    let mut planes = 0;
    for x in 1..1024 {
        for y in x + 1..1024 {
            if x ^ y <= y {
                continue;
            }
            planes += 1;
            let contained = masks[x] & masks[y];
            let meets = masks[x] | masks[y] | masks[x ^ y];
            assert_eq!(contained, contained & masks[x ^ y]);
            assert!(contained.count_ones() <= 1);
            assert!(meets.count_ones() <= if contained != 0 { 4 } else { 6 });
            out.insert((contained, meets));
        }
    }
    assert_eq!(planes, 174251);
    out
}
fn choose2(n: usize) -> usize {
    n * (n - 1) / 2
}
fn choose3(n: usize) -> usize {
    n * (n - 1) * (n - 2) / 6
}

fn main() {
    let p = primary();
    let mut rows = Vec::new();
    let mut cols = Vec::new();
    let mut masks = Vec::new();
    let mut histogram = [0; 11];
    for m in 1..=65535u16 {
        let r = contraction(&p, m);
        let d = rank(r);
        histogram[d] += 1;
        assert!(d == 4 || d >= 6);
        if d == 4 {
            let c = std::array::from_fn(|j| (0..10).fold(0, |x, i| x | (((r[i] >> j) & 1) << i)));
            assert_eq!(rank(c), 4);
            cols.push(c);
            rows.push(r);
            masks.push(m);
        }
    }
    println!(
        "Nonzero output masks {} low masks {} ranks {:?}",
        65535,
        masks.len(),
        histogram
    );
    assert_eq!(masks.len(), 226);
    let (a, ls) = classes(&cols);
    let (b, rs) = classes(&rows);
    let pairs = ls
        .iter()
        .copied()
        .zip(rs.iter().copied())
        .collect::<BTreeSet<_>>();
    assert_eq!(pairs.len(), masks.len());
    let mut low = "lambda,left_label,right_label\n".to_string();
    for (i, &m) in masks.iter().enumerate() {
        writeln!(
            low,
            "{m},{},{}",
            ls[i].trailing_zeros(),
            rs[i].trailing_zeros()
        )
        .unwrap();
    }
    std::fs::write("low.csv", low).unwrap();
    // P has rank 1 or 2. Bound the number of low masks with rank(M + P) <= 3
    // using rank(M + P) >= rank M + rank P - d_left - d_right.
    let mut one = 0;
    let mut two = 0;
    let u = signatures(&a);
    let v = signatures(&b);
    let xs = a.iter().copied().collect::<BTreeSet<_>>();
    let ys = b.iter().copied().collect::<BTreeSet<_>>();
    for &x in &xs {
        for &y in &ys {
            one = one.max(
                pairs
                    .iter()
                    .filter(|&&(i, j)| x & i != 0 && y & j != 0)
                    .count(),
            );
        }
    }
    for &(x, f) in &u {
        for &(y, g) in &v {
            two = two.max(
                pairs
                    .iter()
                    .filter(|&&(i, j)| (x & i != 0 && g & j != 0) || (f & i != 0 && y & j != 0))
                    .count(),
            );
        }
    }
    println!("Support families {} planes per side {} signatures {} x {} max masks rank-one {} rank-two {}",16,174251,u.len(),v.len(),one,two);
    assert!(one <= 4 && two <= 7);
    let doubles = double_cap(&p, &masks);
    assert_eq!(doubles, 2);
    let mut out =
        "n,k,weight4,double_pair_bins,single_pair_bins,empty_pair_bins,triple_upper,triples\n"
            .to_string();
    for (n, k) in [(24, 16), (23, 15)] {
        let bins = (1usize << (n - k)) - 1 - n;
        let mut best = 0;
        let mut count = 0;
        for w in 0..=one * n / 4 {
            let double = 3 * w;
            if choose2(n) < 2 * double {
                continue;
            }
            let single = choose2(n) - 2 * double;
            if single + double > bins {
                continue;
            }
            let empty = bins - single - double;
            let possible = 4 * w + double * doubles + single * two.max(one) + empty * (2 * n / 3);
            writeln!(
                out,
                "{n},{k},{w},{double},{single},{empty},{possible},{}",
                choose3(n)
            )
            .unwrap();
            assert!(possible < choose3(n));
            count += 1;
            best = best.max(possible);
        }
        println!("Output dimension {} cap {} admissible pair histograms {} max triple bound {} required {} contradiction margin {} lower {}",k,n,count,best,choose3(n),choose3(n)-best,n+1);
    }
    std::fs::write("bound.csv", out).unwrap();
}

// Given rank-four M=UV with U having 4 columns and V having 4 rows,
// every P with rank(P)=rank(M+P)=2 has P=UXV, rank X = rank(I+X)=2.
fn double_cap(p: &Table, low: &[u16]) -> usize {
    let rk = |x: u16| rank((0..4).map(|i| (x >> (4 * i)) & 15));
    let xs = (0..=u16::MAX)
        .filter(|&x| rk(x) == 2 && rk(x ^ ID) == 2)
        .collect::<Vec<_>>();
    assert_eq!(xs.len(), 560);
    let mut top = 0;
    let mut checks = 0;
    for &m in low {
        let matrix = contraction(p, m);
        let mut v = vec![];
        for &row in &matrix {
            if rank(v.iter().copied().chain([row])) > v.len() {
                v.push(row);
            }
        }
        assert_eq!(v.len(), 4);
        let table: [u16; 16] = std::array::from_fn(|z| {
            (0..4).fold(0, |t, i| if z >> i & 1 == 0 { t } else { t ^ v[i] })
        });
        let u = matrix.map(|r| table.iter().position(|&b| b == r).unwrap() as u16);
        let other = low
            .iter()
            .filter(|&&w| low.binary_search(&(w ^ m)).is_ok())
            .map(|&w| contraction(p, w))
            .collect::<Vec<_>>();
        for &x in &xs {
            let q = u.map(|r| table[mm(r, x) as usize]);
            assert_eq!(rank(q), 2);
            assert_eq!(rank((0..10).map(|i| q[i] ^ matrix[i])), 2);
            let n = other
                .iter()
                .filter(|w| rank((0..10).map(|i| q[i] ^ w[i])) <= 3)
                .count();
            top = top.max(n);
            checks += other.len();
        }
    }
    println!(
        "Rank 2 complementary splits {} low pair candidates {} maximum triples per double bin {}",
        low.len() * xs.len(),
        checks,
        top
    );
    top
}
