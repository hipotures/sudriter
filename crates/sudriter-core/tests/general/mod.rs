//! Shared exact binary tensor oracle. No calls to solver bounds in the BFS.
use std::time::Duration;
use sudriter_cert::{checkpoint_steps, encode, read_checkpoint_steps, verify_bytes};
use sudriter_core::*;

pub fn cut(rule: &dyn Rule, t: &TensorF2, r: usize) -> Option<Step> {
    let b = Budget::new(500_000, Duration::from_secs(30));
    let state = &mut NodeState::new(t.clone(), r);
    let result = dispatch(rule, state, EventMask::ROOT, &b);
    assert!(!b.expired());
    match result {
        RuleOutcome::Open => None,
        RuleOutcome::Model(_) => panic!("unexpected positive result"),
        RuleOutcome::Excluded(p) => {
            let (bytes, _) = encode(t, r, &p).unwrap();
            assert_eq!(verify_bytes(t, r, &bytes).unwrap().0, p);
            Some(p)
        }
    }
}

pub fn check_frame(t: &TensorF2, r: usize, p: &Step, tag: u8) {
    let raw = checkpoint_steps(p).unwrap();
    assert_eq!(raw[0], tag);
    assert_eq!(read_checkpoint_steps(&raw).unwrap(), *p);
    for n in 0..raw.len() {
        assert!(read_checkpoint_steps(&raw[..n]).is_err());
    }
    let mut bad = raw.clone();
    bad[1] = 3;
    assert!(read_checkpoint_steps(&bad).is_err());
    bad = raw.clone();
    bad[2..].fill(255);
    assert!(read_checkpoint_steps(&bad).is_err());
    let mut bytes = encode(t, r, p).unwrap().0;
    bytes[8] ^= 1;
    assert!(verify_bytes(t, r, &bytes).is_err());
}

fn exact([a, b, c]: [usize; 3]) -> Vec<usize> {
    let mut generators = vec![];
    for x in 1..1 << a {
        for y in 1..1 << b {
            for z in 1..1 << c {
                let mut v = 0;
                for i in ones(x) {
                    for j in ones(y) {
                        v |= z << ((i * b + j) * c);
                    }
                }
                generators.push(v);
            }
        }
    }
    let mut dist = vec![usize::MAX; 1 << (a * b * c)];
    dist[0] = 0;
    let mut q = std::collections::VecDeque::from([0usize]);
    while let Some(x) = q.pop_front() {
        for g in &generators {
            let u = x ^ g;
            if dist[u] == usize::MAX {
                dist[u] = dist[x] + 1;
                q.push_back(u);
            }
        }
    }
    assert!(dist.iter().all(|&r| r <= a * b));
    dist
}
pub fn oracle(rule: &dyn Rule) -> usize {
    let mut cuts = 0;
    for dims in [[2, 2, 2], [2, 2, 3], [3, 3, 2]] {
        let [a, b, c] = dims;
        let dist = exact(dims);
        let mut checks = 0;
        let mut wins = 0;
        for i in 0..4096.min(dist.len()) {
            let x = (i * 65537 + i * 22) & (dist.len() - 1);
            let t = TensorF2 {
                dims,
                bits: (0..a * b)
                    .map(|j| ((x >> (j * c)) & ((1 << c) - 1)) as u32)
                    .collect(),
            };
            for order in [[0, 1, 2], [2, 0, 1], [1, 2, 0]] {
                let t = t.permute(order);
                let top = (a * b).min(a * c).min(b * c);
                for r in 0..=top {
                    checks += 1;
                    if cut(rule, &t, r).is_some() {
                        assert!(r < dist[x], "{t:?} at {r}");
                        wins += 1;
                    }
                }
                if a == c {
                    break;
                }
            }
        }
        println!("{dims:?} {checks} checks {wins} verified cuts");
        cuts += wins;
    }
    cuts
}
