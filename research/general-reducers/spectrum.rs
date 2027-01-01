//! Full histogram dual search. A floating-point proposal has no authority.
use std::time::Duration;
use sudriter_core::*;
fn choose(n: usize, k: usize) -> i128 {
    if k > n {
        return 0;
    }
    (1..=k.min(n - k)).fold(1, |v, i| v * (n + 1 - i) as i128 / i as i128)
}
pub fn poly(r: usize, w: usize, i: usize) -> i128 {
    (0..=i.min(w))
        .map(|k| (-1i128).pow(k as u32) * choose(w, k) * choose(r - w, i - k))
        .sum()
}
fn proves(r: usize, hist: &[usize], b: &[i64]) -> bool {
    if b.len() != r + 1 || b.iter().any(|v| v.unsigned_abs() > (1u64 << 56)) {
        return false;
    }
    let mut bound = i128::from(b[0]);
    let mut high = i64::MIN;
    for j in (1..=r).rev() {
        high = high.max(b[j]);
        bound += hist[j] as i128 * i128::from(high);
    }
    bound < 0
        && (0..=r).all(|j| {
            (0..=r)
                .map(|i| poly(r, j, i) * i128::from(b[i]))
                .sum::<i128>()
                >= 0
        })
}
// The nonnegative variables are coefficients of normalized Krawtchouk
// polynomials and the guaranteed deficits on each occupied rank layer.
// The zero point is feasible, so simplex needs no artificial variables.
fn separate(r: usize, hist: &[usize], stop: &dyn Fn() -> bool) -> Option<Vec<i64>> {
    let ranks: Vec<_> = (1..=r).filter(|&j| hist[j] != 0).collect();
    let n = r + ranks.len();
    let mut tab = vec![vec![0.0; n + 1]];
    let mut id: Vec<_> = (0..n).collect();
    let mut basic = vec![n];
    let mut obj = vec![0.0; n + 1];
    let table: Vec<Vec<_>> = (0..=r)
        .map(|w| (1..=r).map(|i| poly(r, w, i)).collect())
        .collect();
    tab[0][..r].fill(1.0);
    tab[0][n] = 1.0;
    for (l, &d) in ranks.iter().enumerate() {
        obj[r + l] = -(hist[d] as f64);
        for values in &table[d..] {
            let mut row = vec![0.0; n + 1];
            for i in 0..r {
                row[i] = values[i] as f64 / table[0][i] as f64 - 1.0;
            }
            row[r + l] = 1.0;
            basic.push(n + tab.len());
            tab.push(row);
        }
    }
    let goal = 1.0 + hist.iter().sum::<usize>() as f64;
    let m = tab.len();
    tab.push(obj);
    for _ in 0..512 {
        if stop() {
            return None;
        }
        if tab[m][n] > goal + 1e-7 {
            let mut b = vec![0i128; r + 1];
            for (i, &j) in basic.iter().enumerate() {
                if j >= r {
                    continue;
                }
                let scale = (tab[i][n].clamp(0.0, 1.0) * (1u64 << 52) as f64 / table[0][j] as f64)
                    .round() as i128;
                for w in 0..=r {
                    b[w] += scale * table[w][j];
                }
            }
            return b.into_iter().map(|x| i64::try_from(x).ok()).collect();
        }
        let j = (0..n)
            .filter(|&j| tab[m][j] < -1e-9)
            .min_by(|&j, &k| tab[m][j].total_cmp(&tab[m][k]).then(id[j].cmp(&id[k])))?;
        let ratio = |i: usize| tab[i][n] / tab[i][j];
        let h = (0..m)
            .filter(|&i| tab[i][j] > 1e-9)
            .min_by(|&i, &k| ratio(i).total_cmp(&ratio(k)).then(basic[i].cmp(&basic[k])))?;
        std::mem::swap(&mut basic[h], &mut id[j]);
        let pivot = tab[h][j];
        tab[h][j] = 1.0;
        for v in &mut tab[h] {
            *v /= pivot;
        }
        let row = tab[h].clone();
        for (i, other) in tab.iter_mut().enumerate() {
            if i == h {
                continue;
            }
            let mul = other[j];
            if mul.abs() < 1e-14 {
                continue;
            }
            other[j] = 0.0;
            for (v, &x) in other.iter_mut().zip(&row) {
                *v -= mul * x;
            }
        }
    }
    None
}

fn probe(t: TensorF2, kind: &str, i: usize) {
    let n = t.dims[0];
    let mut all = vec![0usize; 41];
    for h in 1..1 << n {
        all[rank(t.contraction(0, h))] += 1;
    }
    if all[0] > 0 {
        return;
    }
    let start = all
        .iter()
        .enumerate()
        .map(|(i, &n)| i * n)
        .sum::<usize>()
        .div_ceil(1 << (n - 1))
        .max(*t.dims.iter().max().unwrap());
    let mut best = None;
    for r in start..=(start + 9).min(40) {
        let Some(b) = separate(r, &all, &|| false) else {
            break;
        };
        if !proves(r, &all, &b) {
            break;
        }
        best = Some(r);
    }
    let Some(r) = best else {
        return;
    };
    #[cfg(replay)]
    {
        let b = Budget::new(500_000, Duration::from_secs(2));
        let p = dispatch(
            &rules::weight_distribution::WeightDistribution,
            &mut NodeState::new(t.clone(), r),
            EventMask::ROOT,
            &b,
        );
        let RuleOutcome::Excluded(p) = p else {
            panic!("missing WeightDistribution proof for {:?} {r}", t.dims)
        };
        let frame = sudriter_cert::encode(&t, r, &p).unwrap().0;
        assert_eq!(sudriter_cert::verify_bytes(&t, r, &frame).unwrap().0, p);
    }
    let b = Budget::new(500_000, Duration::from_millis(100));
    let outcome = rules::solve(&mut NodeState::new(t.clone(), r), &b);
    let result = match outcome {
        RuleOutcome::Excluded(p) => {
            sudriter_cert::verify(&t, r, &p).unwrap();
            p.name()
        }
        RuleOutcome::Open => {
            if b.expired() {
                "timeout"
            } else {
                "open"
            }
        }
        RuleOutcome::Model(_) => panic!("conflict"),
    };
    println!("{kind} {i} {:?} {r} {result}", t.dims);
}

fn main() {
    let mut seed = 123u32;
    let mut random = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    };
    for n in 7..=13 {
        for m in 5..=11 {
            for i in 0..4 {
                let mut t = TensorF2::zero([n, m, m + i / 2]);
                let c = t.dims[2];
                for v in &mut t.bits {
                    *v = random() & ((1 << c) - 1);
                    if i % 2 == 1 {
                        *v &= random();
                    }
                }
                probe(t, if i % 2 == 0 { "dense" } else { "sparse" }, i);
            }
        }
    }
    for (m, k, n) in [
        (2, 2, 2),
        (2, 2, 3),
        (2, 3, 3),
        (3, 3, 3),
        (3, 3, 4),
        (3, 4, 4),
        (4, 4, 4),
    ] {
        let t = generate::mm(m, k, n).unwrap().permute([2, 0, 1]);
        probe(t.clone(), "mm", m * 100 + k * 10 + n);
        for a in 0..3 {
            probe(t.quotient(a, 1), "projected", m * 100 + k * 10 + n);
        }
    }
}
