mod general;
use general::{check_frame, cut, oracle};
use sudriter_cert::verify;
use sudriter_core::{rules::disjoint_support::DisjointSupport, *};

#[test]
fn binary_oracle() {
    assert!(oracle(&DisjointSupport) > 0);
}

fn sample() -> TensorF2 {
    let mut t = TensorF2::zero([9, 13, 10]);
    let mut x = 7u32;
    for v in &mut t.bits {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        *v = x & 1023;
    }
    t
}

#[test]
fn independent_sides_and_census() {
    let t = sample();
    let r = 21;
    let p = cut(&DisjointSupport, &t, r).unwrap();
    check_frame(&t, r, &p, 30);
    let Step::DisjointSupport(a, w) = p else {
        panic!()
    };
    assert_eq!(a, 0);
    for side in 0..2 {
        let mut q = w.clone();
        q.outside[0][side] = 255;
        assert!(verify(&t, r, &Step::DisjointSupport(a, q)).is_err());
    }
    let mut q = w.clone();
    q.outside.pop();
    assert!(verify(&t, r, &Step::DisjointSupport(a, q)).is_err());
    let mut q = w.clone();
    q.outside.fill([0, 0]);
    assert!(verify(&t, r, &Step::DisjointSupport(a, q)).is_err());
    assert!(verify(&t, r + 1, &Step::DisjointSupport(a, w.clone())).is_err());
    assert!(verify(&t, r, &Step::DisjointSupport(3, w)).is_err());
    for order in [[1, 0, 2], [1, 2, 0], [0, 2, 1]] {
        assert!(cut(&DisjointSupport, &t.permute(order), r).is_some());
    }
}

#[test]
fn one_and_two_disjoint_obstructions() {
    use sudriter_cert::disjoint_support::Witness;
    let mut t = TensorF2::zero([3, 3, 3]);
    for i in 0..3 {
        t.add([1 << i; 3]);
    }
    let mut w = Witness {
        outside: vec![[0, 0]; 7],
    };
    for (claim, need) in [
        ([0, 0], 1),
        ([2, 0], 2),
        ([0, 2], 2),
        ([2, 1], 3),
        ([2, 2], 3),
    ] {
        w.outside[0] = claim;
        assert_eq!(w.weights(&t, 2).unwrap()[0], need);
        assert_eq!(w.weights(&t, 3).unwrap()[0], 1);
    }
    w.outside[0] = [2, 3];
    assert!(w.weights(&t, 2).is_err());
    w.outside[0] = [0, 0];
    w.outside[6] = [1, 0];
    assert!(w.weights(&t, 2).is_err());
}
