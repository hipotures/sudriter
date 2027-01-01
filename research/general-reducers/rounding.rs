//! Two Chvatal-Gomory rounds on binary activation costs.
use std::time::Duration;
use sudriter_core::*;

fn bound(d: &[usize]) -> (usize, usize) {
    let u = d.len();
    let mut total = 0;
    for x in 1..u {
        for y in 1..x {
            if x ^ y < y {
                total += (d[x] + d[y] + d[x ^ y]).div_ceil(2);
            }
        }
    }
    let peak = (u / 2) * (u / 2 - 1) / 2;
    let mut planes = 0;
    let mut count = 0;
    if u <= 128 {
        for x in 1..u {
            for y in x + 1..u {
                if y ^ x < y {
                    continue;
                }
                for z in y + 1..u {
                    if z ^ x < z || z ^ y < z || z ^ x ^ y < z {
                        continue;
                    }
                    // Use canonical representatives for the three leading bits.
                    if x >= y.min(y ^ x) || y >= z.min(z ^ x).min(z ^ y).min(z ^ x ^ y) {
                        continue;
                    }
                    let h = [x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z];
                    let mut lines = 0;
                    for &a in &h {
                        for &b in &h {
                            if b < a && a ^ b < b {
                                lines += (d[a] + d[b] + d[a ^ b]).div_ceil(2);
                            }
                        }
                    }
                    planes += lines.div_ceil(6);
                    count += usize::from(h.iter().any(|a| a & 1 != 0));
                }
            }
        }
    }
    (total.div_ceil(peak), planes.div_ceil(count.max(1)))
}

fn probe(t: TensorF2, kind: &str, i: usize) {
    let n = t.dims[0];
    let d: Vec<_> = (0..1 << n).map(|h| rank(t.contraction(0, h))).collect();
    let start = d
        .iter()
        .sum::<usize>()
        .div_ceil(1 << (n - 1))
        .max(*t.dims.iter().max().unwrap());
    let (a, c) = bound(&d);
    if a.max(c) <= start {
        return;
    }
    let r = a.max(c) - 1;
    #[cfg(replay)]
    {
        let b = Budget::new(500_000, Duration::from_secs(2));
        let p = dispatch(
            &rules::integer_cuts::IntegerCuts,
            &mut NodeState::new(t.clone(), r),
            EventMask::ROOT,
            &b,
        );
        let RuleOutcome::Excluded(p) = p else {
            panic!("missing IntegerCuts proof for {:?} {r}", t.dims)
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
    println!("{kind} {i} {:?} {r} {result} {a} {c}", t.dims);
}

fn main() {
    let mut seed = 123u32;
    let mut random = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    };
    for n in 3..=7 {
        for m in [6, 8, 9, 10, 11, 12, 14, 16, 19, 21, 23, 24, 27, 30] {
            for i in 0..6 {
                let mut t = TensorF2::zero([n, m, m + i / 2]);
                let c = t.dims[2];
                for v in &mut t.bits {
                    *v = random() & (u32::MAX >> (32 - c));
                    if i % 2 == 1 {
                        *v &= random() & random();
                    }
                }
                probe(t, if i % 2 == 0 { "dense" } else { "sparse" }, i);
            }
        }
    }
}
