//! Write small reproducible SDT examples to a new directory in target.
use std::{fs, path::Path, time::Duration};
use sudriter_core::{
    rules::{
        disjoint_support::DisjointSupport, factor_rank_coverage::FactorRankCoverage,
        integer_cuts::IntegerCuts, inverse_triple::InverseTriple, koszul_packing::KoszulPacking,
        weight_distribution::WeightDistribution,
    },
    *,
};

fn write(dir: &Path, t: &TensorF2, r: usize, rule: &dyn Rule) {
    let b = Budget::new(500_000, Duration::from_secs(8));
    let answer = dispatch(rule, &mut NodeState::new(t.clone(), r), EventMask::ROOT, &b);
    let RuleOutcome::Excluded(p) = answer else {
        panic!("missing example")
    };
    let frame = sudriter_cert::encode(t, r, &p).unwrap().0;
    assert_eq!(sudriter_cert::verify_bytes(t, r, &frame).unwrap().0, p);
    let name = p.name();
    fs::write(
        dir.join(format!("{name}.json")),
        serde_json::to_vec(t).unwrap(),
    )
    .unwrap();
    fs::write(dir.join(format!("{name}.sdt.zst")), frame).unwrap();
    println!("{name} {r}");
}

fn fill(t: &mut TensorF2, x: &mut u32) {
    for v in &mut t.bits {
        *x ^= *x << 13;
        *x ^= *x >> 17;
        *x ^= *x << 5;
        *v = *x & ((1 << t.dims[2]) - 1);
    }
}
fn main() {
    let dir = Path::new("target").join(format!("sdt-examples-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    println!("{}", dir.display());
    let t = generate::mm(4, 4, 4).unwrap();
    write(&dir, &t, 32, &InverseTriple);
    write(&dir, &t, 33, &FactorRankCoverage);
    let mut u = TensorF2::zero([3, 27, 27]);
    for j in 0..9 {
        for i in 0..3 {
            for l in 0..3 {
                if i != l {
                    u.add([1 << i, 1 << (3 * j + l), 1 << (3 * j + 3 - i - l)]);
                }
            }
        }
    }
    write(&dir, &u, 35, &KoszulPacking);
    let mut d = TensorF2::zero([9, 13, 10]);
    fill(&mut d, &mut 7);
    write(&dir, &d, 21, &DisjointSupport);
    write(&dir, &t.quotient(0, 1), 26, &WeightDistribution);
    let mut u = TensorF2::zero([4, 10, 10]);
    let mut x = 7;
    let mut w = sudriter_cert::integer_cuts::Witness {
        rounds: 1,
        basis: vec![1, 2, 4, 8],
    };
    for _ in 0..64 {
        fill(&mut u, &mut x);
        w.rounds = 1;
        let first = w.lower(&u).unwrap();
        w.rounds = 2;
        let second = w.lower(&u).unwrap();
        if second > first {
            write(&dir, &u, second - 1, &IntegerCuts);
            return;
        }
    }
    panic!("no strict rounding gain")
}
