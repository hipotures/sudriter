//! Breadth-first distances in the Cayley graph, independent of all reductions.
use std::collections::VecDeque;
use std::time::Duration;
use sudriter_cert::{encode, verify, verify_bytes};
use sudriter_core::*;
fn brute([a, b, c]: [usize; 3]) -> Vec<usize> {
    let mut moves = vec![];
    for x in 1..1 << a {
        for y in 1..1 << b {
            for z in 1..1 << c {
                let mut m = 0;
                for i in 0..a {
                    for j in 0..b {
                        if (x >> i) & (y >> j) & 1 != 0 {
                            m |= z << ((i * b + j) * c)
                        }
                    }
                }
                moves.push(m);
            }
        }
    }
    let mut d = vec![usize::MAX; 1 << (a * b * c)];
    d[0] = 0;
    let mut q = VecDeque::from([0]);
    while let Some(k) = q.pop_front() {
        for &s in &moves {
            if d[k ^ s] == usize::MAX {
                d[k ^ s] = d[k] + 1;
                q.push_back(k ^ s)
            }
        }
    }
    d
}
#[test]
fn every_small_rank() {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .unwrap();
    pool.install(|| {
        for dims in [[2, 2, 2], [2, 2, 3], [2, 3, 2]] {
            let [a, b, c] = dims;
            for (mask, r) in brute(dims).into_iter().enumerate() {
                let t = TensorF2 {
                    dims,
                    bits: (0..a * b)
                        .map(|p| ((mask >> (p * c)) & ((1 << c) - 1)) as u32)
                        .collect(),
                };
                let budget = Budget::new(500000, Duration::from_secs(2));
                let mut node = NodeState::new(t.clone(), r);
                let result = rules::solve(&mut node, &budget);
                let RuleOutcome::Model(w) = result else {
                    panic!("missing model {dims:?} {mask} at {r}")
                };
                assert!(t.verified(&w));
                assert_eq!(r, w.len());
                if r == 0 {
                    continue;
                }
                node.reset(t.clone(), r - 1);
                let RuleOutcome::Excluded(p) = rules::solve(&mut node, &budget) else {
                    panic!("missing cut {dims:?} {mask} at {}", r - 1)
                };
                verify(&t, r - 1, &p).unwrap();
                if mask % 251 == 0 {
                    let (z, _) = encode(&t, r - 1, &p).unwrap();
                    verify_bytes(&t, r - 1, &z).unwrap();
                }
            }
        }
    });
}
