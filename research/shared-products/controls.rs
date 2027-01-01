use super::*;
use std::collections::VecDeque;
use std::fmt::Write;

fn bfs(a: usize, b: usize, c: usize) -> Vec<u8> {
    let mut simple = vec![];
    for x in 1..1 << a {
        for y in 1..1 << b {
            for z in 1..1 << c {
                let mut v = 0usize;
                for i in 0..a {
                    for j in 0..b {
                        if (x >> i) & (y >> j) & 1 != 0 {
                            v |= z << ((b * i + j) * c);
                        }
                    }
                }
                simple.push(v);
            }
        }
    }
    let mut dist = vec![u8::MAX; 1 << (a * b * c)];
    dist[0] = 0;
    let mut q = VecDeque::from([0usize]);
    while let Some(v) = q.pop_front() {
        for &u in &simple {
            let next = u ^ v;
            if dist[next] == u8::MAX {
                dist[next] = dist[v] + 1;
                q.push_back(next);
            }
        }
    }
    assert!(dist.iter().all(|&x| x != u8::MAX));
    dist
}

// Generate both valid and invalid leaf claims. The oracle is consulted
// only after replay. A single high label exercises all multiplicity cases.
fn attempt(t: &Tensor, r: usize) -> String {
    let mut proof = format!("SP1 {r} ");
    let special = t.a == 2 && dimension(&t.slice(3)) > r - 2;
    let rank = if special {
        proof.push_str("2 2 1 0 0 2 0 1 1 3 0 0 1 ");
        dimension(&t.slice(1)) + dimension(&t.slice(2))
    } else {
        proof.push_str("1 1 1 0 0 ");
        dimension(&t.slice(1))
    };
    let empty = rank <= r;
    let high = special && rank <= r + 1;
    write!(proof, "{} ", usize::from(empty) + usize::from(high)).unwrap();
    let mut leaf = format!("L {} ", (1 << t.a) - 1);
    for h in 1..1 << t.a {
        write!(leaf, "{h} 0 0 1 ").unwrap();
    }
    if empty {
        write!(proof, "H 0 {leaf}").unwrap();
    }
    if high {
        write!(proof, "H 1 3 {leaf}").unwrap();
    }
    proof
}

#[test]
fn exact_small_tensors() {
    let (mut inputs, mut probes, mut cuts, mut graphs) = (0, 0, 0, 0);
    for (a, b, c) in [
        (2, 2, 2),
        (2, 2, 3),
        (2, 3, 2),
        (3, 2, 2),
        (2, 3, 3),
        (3, 2, 3),
        (3, 3, 2),
    ] {
        let dist = bfs(a, b, c);
        let mut hit = 0;
        for j in 0..dist.len().min(4096) {
            let v = if dist.len() <= 4096 {
                j
            } else {
                (j * 65559) & (dist.len() - 1)
            };
            let t = Tensor {
                a,
                b,
                c,
                bits: (0..a * b)
                    .map(|k| (v >> (k * c)) & ((1 << c) - 1))
                    .collect(),
            };
            inputs += 1;
            for r in 2..=(a * b).min(a * c).min(b * c) {
                probes += 1;
                if let Ok(stats) = check(&t, r, &attempt(&t, r)) {
                    assert!(
                        usize::from(dist[v]) > r,
                        "bad cut on {a} {b} {c}, tensor {v}, cap {r}"
                    );
                    cuts += 1;
                    hit += 1;
                    graphs += usize::from(stats.groups > 0);
                }
            }
        }
        println!("{a}x{b}x{c} accepted {hit}");
    }
    assert!(cuts > 0 && graphs > 0);
    println!("BFS {inputs} inputs, {probes} probes, {cuts} accepted including {graphs} graph proofs, zero false cuts.");
}
fn sample() -> Tensor {
    Tensor::parse("2 2 2 1 2 2 3").unwrap()
}
const HEAD: &str = "SP1 2 2 2 1 0 0 2 ";
const GOOD: &str = "SP1 2 2 2 1 0 0 2 0 1 1 3 0 0 1 0";
const CUT: &str = "SP1 2 1 1 1 0 0 1 H 0 L 3 1 0 0 1 2 0 0 1 3 0 0 1";
fn rejects(s: &str, why: &str) {
    let msg = check(&sample(), 2, s).unwrap_err();
    assert!(msg.contains(why), "{msg} instead of {why}");
}
#[test]
fn small_positive() {
    check(&sample(), 2, GOOD).unwrap();
    check(&sample(), 2, CUT).unwrap();
    let leaf = "L 3 1 0 0 1 2 0 0 1 3 0 0 1";
    check(
        &sample(),
        2,
        &format!("SP1 2 1 1 1 0 0 1 H 0 B 1 0 {leaf} {leaf}"),
    )
    .unwrap();
}
#[test]
fn bad_cap() {
    rejects(&GOOD.replacen("SP1 2", "SP1 3", 1), "header or cap");
}
#[test]
fn bad_frame() {
    rejects("SP0", "header");
}
#[test]
fn bad_shape() {
    rejects("SP1 2 0 1", "block shape");
}
#[test]
fn bad_mask() {
    rejects("SP1 2 1 1 4", "out of bounds");
}
#[test]
fn incomplete() {
    rejects(&GOOD[..GOOD.len() - 1], "truncated");
}
#[test]
fn trailing() {
    rejects(&format!("{GOOD} 1"), "trailing");
}
#[test]
fn invalid_vector() {
    assert!(Tensor::parse("2 2 2 1 2 2 4").is_err());
}
#[test]
fn singular_action() {
    rejects(&format!("{HEAD}1 0 1 1"), "singular");
}
#[test]
fn wrong_action() {
    rejects(&format!("{HEAD}1 0 2 1 1 2 1 2"), "changes the tensor");
}
#[test]
fn changes_cost() {
    let t = Tensor::parse("2 2 2 0 0 0 0").unwrap();
    let s = format!("{HEAD}1 0 1 3 1 2 1 2");
    assert_eq!(check(&t, 2, &s).unwrap_err(), "action changes charges");
}
#[test]
fn invalid_swap() {
    let t = Tensor::parse("2 2 3 0 0 0 0").unwrap();
    assert_eq!(
        check(&t, 2, &format!("{HEAD}1 1")).unwrap_err(),
        "invalid interchange"
    );
}
#[test]
fn invalid_inverse() {
    rejects(&format!("{HEAD}0 1 1 1 1 1 1"), "third inverse");
}
#[test]
fn zero_weight() {
    rejects(&format!("{HEAD}0 1 1 1 0 0 0"), "zero mask or price");
}
#[test]
fn jointly_too_weak() {
    let s = "SP1 4 2 2 1 0 0 2 0 1 1 3 0 0 1 0";
    assert!(check(&sample(), 4, s).unwrap_err().contains("two lost"));
}
#[test]
fn missing_singleton() {
    rejects(&format!("{HEAD}0 0 0"), "unbounded");
}
#[test]
fn missing_orbit() {
    rejects("SP1 2 1 1 1 0 0 0", "uncovered");
}
#[test]
fn wrong_high_label() {
    rejects("SP1 2 1 1 1 0 0 1 H 1 1", "invalid high");
}
#[test]
fn wrong_split() {
    rejects("SP1 2 1 1 1 0 0 1 H 0 B 1 2", "improper");
}
#[test]
fn missing_sibling() {
    rejects(&CUT.replace("H 0", "H 0 B 1 1"), "truncated");
}
#[test]
fn weak_price() {
    rejects("SP1 2 1 1 1 0 0 1 H 0 L 1 1 0 0 1", "no strict gap");
}
#[test]
fn duplicate_representative() {
    rejects(
        &format!("{} H 0", CUT.replace("0 0 1 H", "0 0 2 H")),
        "repeated",
    );
}
#[test]
fn overflow_price() {
    rejects(
        "SP1 2 1 1 1 0 0 1 H 0 L 1 1 0 0 18446744073709551616",
        "bad price",
    );
}
#[test]
fn branch_tag() {
    rejects("SP1 2 1 1 1 0 0 1 H 0 X", "unknown");
}
#[test]
fn real_proof() {
    let t = Tensor::parse(&std::fs::read_to_string("mm3.tensor").unwrap()).unwrap();
    let proof = std::fs::read_to_string("mm3.sp").unwrap();
    let stats = check(&t, 19, &proof).unwrap();
    assert_eq!((stats.reps, stats.sets), (78, 510384));
    let branch = proof.lines().find(|line| line.starts_with("B ")).unwrap();
    let corrupt = proof.replacen(branch, "B 1 19", 1);
    assert_ne!(corrupt, proof);
    assert_eq!(check(&t, 19, &corrupt).unwrap_err(), "improper split");
    assert!(check(&t, 20, &proof.replacen("SP1 19", "SP1 20", 1)).is_err());
}
