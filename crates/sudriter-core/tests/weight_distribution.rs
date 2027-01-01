mod general;
use general::{check_frame, cut, oracle};
use sudriter_cert::{verify, weight_distribution::Witness};
use sudriter_core::{rules::weight_distribution::WeightDistribution, *};
#[test]
fn binary_oracle() {
    assert!(oracle(&WeightDistribution) > 0);
}

#[test]
fn projected_rectangular_and_square() {
    for (m, r) in [(3, 21), (4, 26)] {
        let t = generate::mm(m, 4, 4).unwrap().permute([2, 0, 1]);
        for a in 0..3 {
            let u = t.quotient(a, 1);
            let p = cut(&WeightDistribution, &u, r).expect("missing radial certificate");
            assert!(verify(&u, r + 1, &p).is_err());
        }
    }
}

#[test]
fn invalid_histograms_and_scores() {
    let t = generate::mm(3, 4, 4)
        .unwrap()
        .permute([2, 0, 1])
        .quotient(0, 1);
    let p = cut(&WeightDistribution, &t, 21).unwrap();
    check_frame(&t, 21, &p, 31);
    let Step::WeightDistribution(a, w) = p else {
        panic!()
    };
    let bad = |v: Vec<i64>| {
        assert!(
            verify(
                &t,
                21,
                &Step::WeightDistribution(a, Box::new(Witness { score: v }))
            )
            .is_err()
        )
    };
    bad(vec![-1; 22]);
    bad(vec![0; 22]);
    bad(vec![i64::MIN; 22]);
    bad(vec![i64::MAX; 22]);
    bad(vec![]);
    let mut s = w.score.clone();
    s.pop();
    bad(s);
    assert!(
        verify(
            &TensorF2::zero(t.dims),
            21,
            &Step::WeightDistribution(a, w.clone())
        )
        .is_err()
    );
    assert!(verify(&t, 21, &Step::WeightDistribution(3, w)).is_err());
    // Score at the minimum rank alone would be negative. Its envelope
    // includes weight two and invalidates the apparent gap.
    let x = Witness {
        score: vec![1, -1, 1],
    };
    assert!(x.check(&[0, 3, 0]).is_err());
    let x = Witness {
        score: vec![2, 0, -2],
    };
    assert!(x.check(&[0, 0, 1]).is_err());
    assert!(x.check(&[0, 0, 3]).is_ok());
    assert!(x.check(&[1, 0, 3]).is_err());
    assert!(x.check(&[0, 0, 65536]).is_err());
    assert!(x.check(&[]).is_err());
    assert!(
        Witness {
            score: vec![1, -1, -1]
        }
        .check(&[0, 0, 3])
        .is_err()
    );
}
