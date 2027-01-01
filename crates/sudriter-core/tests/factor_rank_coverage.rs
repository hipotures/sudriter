mod general;
use general::{check_frame, cut, oracle};
use sudriter_cert::{
    factor_rank_coverage::{Witness, check},
    verify,
};
use sudriter_core::{rules::factor_rank_coverage::FactorRankCoverage, *};

#[test]
fn binary_oracle_and_small_replay() {
    // The automatic layout search only starts at six input coordinates.
    assert_eq!(oracle(&FactorRankCoverage), 0);
    let mut t = TensorF2::zero([2, 2, 2]);
    t.add([1; 3]);
    t.add([2; 3]);
    let w = Witness {
        phi: vec![vec![3]],
        basis: vec![3],
        actions: vec![std::array::from_fn(|_| vec![1, 2])],
        count: 1,
        lower: 1,
        child: Step::Flat(0),
    };
    let p = Step::FactorRankCoverage(0, Box::new(w));
    check_frame(&t, 1, &p, 28);
    let b = sudriter_cert::encode(&t, 1, &p).unwrap().0;
    assert_eq!(sudriter_cert::verify_bytes(&t, 1, &b).unwrap().0, p);
    assert!(verify(&t, 2, &p).is_err());
}

#[test]
fn rectangular_and_square_restrictions() {
    for (m, k, n, r) in [
        (3, 3, 3, 18),
        (3, 3, 4, 23),
        (3, 3, 5, 29),
        (3, 4, 4, 25),
        (4, 4, 4, 33),
        (4, 5, 4, 34),
        (5, 5, 5, 53),
    ] {
        let t = generate::mm(m, k, n).unwrap();
        let p = cut(&FactorRankCoverage, &t, r).expect("missing coverage");
        println!(
            "{m} x {k} x {n}, cap {r}, {} bytes",
            sudriter_cert::encode(&t, r, &p).unwrap().0.len()
        );
        if m == 3 {
            for order in [[1, 0, 2], [2, 0, 1], [1, 2, 0], [0, 2, 1], [2, 1, 0]] {
                assert!(cut(&FactorRankCoverage, &t.permute(order), r).is_some());
            }
        }
    }
}

#[test]
fn untrusted_transport_and_boundaries() {
    let t = generate::mm(3, 3, 3).unwrap();
    let p = cut(&FactorRankCoverage, &t, 18).unwrap();
    check_frame(&t, 18, &p, 28);
    let Step::FactorRankCoverage(a, w) = p else {
        panic!()
    };
    assert_eq!(a, 0);
    assert!(check(&t, 18, &w, &|| true).is_err());
    let bad = |f: fn(&mut Witness)| {
        let mut v = w.clone();
        f(&mut v);
        assert!(verify(&t, 18, &Step::FactorRankCoverage(a, v)).is_err());
    };
    bad(|w| w.actions.clear());
    bad(|w| w.actions[0][0][0] = 0);
    bad(|w| w.actions[0][2][0] = 1 << 10);
    bad(|w| w.actions[0][1].swap(0, 1));
    bad(|w| {
        w.actions[0][1].pop();
    });
    bad(|w| w.basis[1] = w.basis[0]);
    bad(|w| w.basis[1] = 1 << 9);
    bad(|w| w.phi[0][0] = 1 << 9);
    bad(|w| w.phi.clear());
    bad(|w| w.phi[1].clear());
    bad(|w| w.phi = vec![vec![1]]);
    bad(|w| w.count = 0);
    bad(|w| w.count = 1);
    bad(|w| w.count = 1025);
    bad(|w| w.lower = 0);
    bad(|w| w.lower += 1);
    bad(|w| w.lower -= 1);
    bad(|w| w.child = Step::Flat(0));
    bad(|w| w.child = Step::PairPacking(1));
    bad(|w| {
        if let Step::InverseTriple(_, x) = &mut w.child {
            x.rows[0].g[0] ^= 1
        }
    });
    assert!(verify(&t, 18, &Step::FactorRankCoverage(3, w)).is_err());
}
