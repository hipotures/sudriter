//! Bounding the weights of masks by disjoint restrictions on the other axes.
use std::time::Duration;
use sudriter_core::*;

fn outside(t: &TensorF2, h: u32, side: usize) -> usize {
    let n = t.dims[side];
    let row = t.contraction(0, h);
    let mut basis = [0; 32];
    if side == 1 {
        for j in 0..t.dims[2] {
            sudriter_cert::insert(
                &mut basis,
                row.iter()
                    .enumerate()
                    .fold(0, |v, (i, x)| v | (((x >> j) & 1) << i)),
            );
        }
    } else {
        for v in row {
            sudriter_cert::insert(&mut basis, v);
        }
    }
    let rows: Vec<_> = (0..n)
        .filter(|&i| basis[i] == 0)
        .map(|i| {
            let mut v = 1 << i;
            for j in (0..n).rev() {
                v |= parity(basis[j], v) << j;
            }
            v
        })
        .take(6)
        .collect();
    if rows.is_empty() {
        return 0;
    }
    let q = t.map(side, &rows);
    let mut lb = *q.ranks().iter().max().unwrap();
    let w = q.dims[side];
    let s: usize = (1..1 << w).map(|h| rank(q.contraction(side, h))).sum();
    lb = lb.max(s.div_ceil(1 << (w - 1)));
    lb
}

fn probe(t: TensorF2, kind: &str, i: usize) {
    let n = t.dims[0];
    let cap = 1usize << (n - 1);
    let d: Vec<_> = (1..1 << n).map(|h| rank(t.contraction(0, h))).collect();
    if d.contains(&0) {
        return;
    }
    let r = d
        .iter()
        .sum::<usize>()
        .div_ceil(cap)
        .max(*t.dims.iter().max().unwrap());
    let sides: Vec<_> = d
        .iter()
        .enumerate()
        .map(|(j, &d)| {
            let a = outside(&t, j as u32 + 1, 1);
            let b = outside(&t, j as u32 + 1, 2);
            (d, a.max(b), a.min(b))
        })
        .collect();
    let Some(r) = (r..=r + 3).rev().find(|&r| {
        sides
            .iter()
            .map(|&(d, a, b)| {
                if d + a <= r {
                    d
                } else if d + 1 + b <= r {
                    d + 1
                } else {
                    d + 2
                }
            })
            .sum::<usize>()
            > r * cap
    }) else {
        return;
    };
    #[cfg(replay)]
    {
        let b = Budget::new(500_000, Duration::from_secs(2));
        let p = dispatch(
            &rules::disjoint_support::DisjointSupport,
            &mut NodeState::new(t.clone(), r),
            EventMask::ROOT,
            &b,
        );
        let RuleOutcome::Excluded(p) = p else {
            panic!("missing DisjointSupport proof for {:?} {r}", t.dims)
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
    for n in 7..=10 {
        for (m, c) in [
            (n + 2, n),
            (n + 3, n),
            (n + 4, n),
            (n + 4, n + 1),
            (n + 5, n + 2),
            (n + 6, n + 3),
        ] {
            for i in 0..5 {
                let mut t = TensorF2::zero([n, m, c]);
                for v in &mut t.bits {
                    *v = random() & ((1 << c) - 1);
                    if i % 2 == 1 {
                        *v &= random();
                    }
                }
                if i >= 2 {
                    for a in 0..n {
                        for b in 0..m {
                            let x = &mut t.bits[a * m + b];
                            if a == 0 || b == 0 {
                                *x = if a == 0 && b == 0 { 1 } else { 0 };
                            }
                            if i == 4 && a * b > 0 {
                                *x &= !1;
                            }
                        }
                    }
                }
                probe(t, ["dense", "sparse", "slice", "low", "sum"][i], i);
            }
        }
    }
    for (m, k, n) in [(2, 2, 2), (2, 2, 3), (2, 3, 3), (3, 3, 3)] {
        let t = generate::mm(m, k, n).unwrap();
        probe(t.clone(), "mm", m * 100 + k * 10 + n);
        for a in 0..3 {
            probe(t.quotient(a, 1), "projected", m * 100 + k * 10 + n);
        }
    }
}
