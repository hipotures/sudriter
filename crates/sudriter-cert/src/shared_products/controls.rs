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
                let claim = attempt(&t, r);
                if let Ok(stats) = check(&t, r, &claim) {
                    let tensor = external(&t);
                    let step = crate::Step::SharedProducts(0, Witness::new(claim).unwrap());
                    let (wire, size) = crate::encode(&tensor, r, &step).unwrap();
                    assert_eq!(
                        crate::verify_bytes(&tensor, r, &wire).unwrap(),
                        (step, size)
                    );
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
    println!(
        "BFS {inputs} inputs, {probes} probes, {cuts} accepted including {graphs} graph proofs, zero false cuts."
    );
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
    let t = Tensor::parse(include_str!(
        "../../../../research/shared-products/mm3.tensor"
    ))
    .unwrap();
    let proof = include_str!("../../../../research/shared-products/mm3.sp");
    let stats = check(&t, 19, proof).unwrap();
    assert_eq!((stats.reps, stats.sets), (78, 510384));
    let branch = proof.lines().find(|line| line.starts_with("B ")).unwrap();
    let corrupt = proof.replacen(branch, "B 1 19", 1);
    assert_ne!(corrupt, proof);
    assert_eq!(check(&t, 19, &corrupt).unwrap_err(), "improper split");
    assert!(check(&t, 20, &proof.replacen("SP1 19", "SP1 20", 1)).is_err());
}

fn external(t: &Tensor) -> TensorF2 {
    TensorF2 {
        dims: [t.a, t.b, t.c],
        bits: t.bits.iter().map(|&x| x as u32).collect(),
    }
}

#[test]
fn transport_binding_and_opcode() {
    let t = external(&sample());
    for (a, order) in [[0, 1, 2], [1, 0, 2], [1, 2, 0]].into_iter().enumerate() {
        let oriented = t.permute(order);
        let step = crate::Step::SharedProducts(a as u8, Witness::new(CUT.into()).unwrap());
        let (mut bytes, size) = crate::encode(&oriented, 2, &step).unwrap();
        assert_eq!(
            crate::verify_bytes(&oriented, 2, &bytes).unwrap(),
            (step, size)
        );
        let raw = zstd::stream::decode_all(&bytes[..bytes.len() - 40]).unwrap();
        assert_eq!(&raw[37..39], &[33, a as u8]);
        assert!(crate::verify_bytes(&oriented, 3, &bytes).is_err());
        assert!(crate::verify_bytes(&TensorF2::zero(oriented.dims), 2, &bytes).is_err());
        bytes[4] ^= 1;
        assert!(crate::verify_bytes(&oriented, 2, &bytes).is_err());
    }
    let bad = crate::Step::SharedProducts(3, Witness::new(CUT.into()).unwrap());
    assert!(crate::encode(&t, 2, &bad).is_err());
    assert!(crate::verify(&t, 2, &bad).is_err());
    assert!(Witness::new("SP1 ".repeat(MAX_BYTES / 4 + 1)).is_err());
    assert!(Witness::new("SP1 \u{ffff}".into()).is_err());
}

#[test]
fn well_framed_invalid_proof_is_rejected() {
    let t = external(&sample());
    for bad in [
        CUT.replace("1 2 0 0", "1 0 0 0"),
        CUT.replace("SP1 2", "SP1 3"),
        CUT[..CUT.len() - 1].to_owned(),
    ] {
        let step = crate::Step::SharedProducts(0, Witness::new(bad).unwrap());
        let (bytes, _) = crate::encode(&t, 2, &step).unwrap();
        assert!(crate::verify_bytes(&t, 2, &bytes).is_err());
    }
}

#[test]
fn a_missing_nonmaximal_case_is_fatal() {
    // The block rank is two. Labels 3 and 7 are high and conflict via
    // mask 3. Both maximal sets are closed by the rank-three slice 4.
    let t = Tensor::parse("3 3 3 1 0 0 0 2 0 1 2 4").unwrap();
    let header = "SP1 2 2 2 1 0 0 2 0 1 1 3 0 0 1";
    let maximal = "H 1 3 L 1 4 0 0 1 H 1 7 L 1 4 0 0 1";
    let complete = format!("{header} 3 {maximal} H 0 L 1 4 0 0 1");
    assert_eq!(check(&t, 2, &complete).unwrap().sets, 3);
    let incomplete = format!("{header} 2 {maximal}");
    assert_eq!(check(&t, 2, &incomplete).unwrap_err(), "uncovered high set");
}

#[test]
fn split_and_price_boundaries() {
    rejects("SP1 2 1 1 1 0 0 1 H 0 L 0", "empty price list");
    rejects("SP1 2 1 1 1 0 0 1 H 0 B 0 1", "improper");
    rejects("SP1 2 1 1 1 0 0 1 H 0 B 1 1 B 1 1", "improper");
    rejects("SP1 2 1 1 1 0 0 1 H 0 L 1 0 1 2 1", "zero mask");
    let wrong = CUT.replace("1 0 0 1 2 0 0 1 3 0 0 1", "1 0 0 1 2 0 0 1 2 0 0 1");
    rejects(&wrong, "no strict gap");
}

#[test]
fn checkpoint_opcode_and_lengths() {
    let step = crate::Step::SharedProducts(0, Witness::new(GOOD.into()).unwrap());
    let bytes = crate::checkpoint_steps(&step).unwrap();
    assert_eq!(&bytes[..2], &[33, 0]);
    assert_eq!(crate::read_checkpoint_steps(&bytes).unwrap(), step);
    for n in 0..bytes.len() {
        assert!(crate::read_checkpoint_steps(&bytes[..n]).is_err());
    }
    for bad in [
        &[33, 3, 0][..],
        &[33, 0, 1, 255],
        &[33, 0, 0x80, 0],
        &[33, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 1],
        &[33, 0, 0x81, 0x80, 0x80, 2],
    ] {
        assert!(crate::read_checkpoint_steps(bad).is_err());
    }
}
