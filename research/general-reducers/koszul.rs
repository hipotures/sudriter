//! Independent, small block probes against the production root pass.
use std::time::Duration;
use sudriter_cert::factor_rank_coverage::flat;
use sudriter_core::*;

fn bound(t: &TensorF2) -> usize {
    let n = t.dims[0];
    let layer = |w| (0..1u32 << n).filter(move |x| x.count_ones() == w);
    let p = n as u32 / 2;
    let phi: Vec<Vec<_>> = layer(p)
        .map(|a| {
            layer(p + 1)
                .map(|b| if a & b == a { b ^ a } else { 0 })
                .collect()
        })
        .collect();
    let denom = layer(p).filter(|x| x & 1 == 0).count();
    flat(t, &phi).unwrap().div_ceil(denom)
}

fn probe(t: TensorF2, kind: &str, i: usize) {
    let lb = bound(&t);
    if lb <= *t.dims.iter().max().unwrap() {
        return;
    }
    let r = lb - 1;
    #[cfg(replay)]
    {
        let b = Budget::new(500_000, Duration::from_secs(2));
        let p = dispatch(
            &rules::koszul_packing::KoszulPacking,
            &mut NodeState::new(t.clone(), r),
            EventMask::ROOT,
            &b,
        );
        let RuleOutcome::Excluded(p) = p else {
            panic!("missing exterior proof")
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
    for k in 1..=10 {
        let n = 3 * k;
        let mut t = TensorF2::zero([3, n, n]);
        for l in 0..k {
            for a in 0..3 {
                for b in 0..3 {
                    if a != b {
                        t.add([1 << a, 1 << (3 * l + b), 1 << (3 * l + 3 - a - b)]);
                    }
                }
            }
        }
        probe(t.clone(), "alternating", k);
        t.add([1, 1, 1 << (n - 1)]);
        probe(t, "twisted", k);
    }
    for w in 4..=9 {
        let k = 32 / w;
        let mut wins = 0;
        for i in 0..5000 {
            let mut u = TensorF2::zero([3, w, w]);
            for v in &mut u.bits {
                *v = random() & random() & ((1 << w) - 1);
            }
            let d: usize = (1..8).map(|h| rank(u.contraction(0, h))).sum();
            let f = flat(&u, &[vec![0, 4, 2], vec![4, 0, 1], vec![2, 1, 0]]).unwrap();
            if 2 * f <= d || f <= 2 * w || u.ranks() != u.dims {
                continue;
            }
            let mut t = TensorF2::zero([3, k * w, k * w]);
            for j in 0..k {
                for [a, b, c] in u.terms() {
                    t.add([a, b << (j * w), c << (j * w)]);
                }
            }
            probe(t, "lift", i);
            wins += 1;
            if wins >= 10 {
                break;
            }
        }
    }
    for n in [3, 5] {
        for m in [5, 6, 7, 8, 9, 10, 11, 12] {
            for i in 0..20 {
                let mut t = TensorF2::zero([n, m, m]);
                for v in &mut t.bits {
                    *v = random() & random() & ((1 << m) - 1);
                    if i % 2 == 1 {
                        *v &= random();
                    }
                }
                probe(t, "sparse", i);
            }
        }
    }
}
