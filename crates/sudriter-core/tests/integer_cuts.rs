mod general;
use general::{check_frame, cut, oracle};
use sudriter_cert::{integer_cuts::Witness, verify};
use sudriter_core::{rules::integer_cuts::IntegerCuts, *};
#[test]
fn binary_oracle() {
    assert!(oracle(&IntegerCuts) > 0);
}

#[test]
fn second_round_really_changes_the_bound() {
    let mut x = 7u32;
    let mut w = Witness {
        rounds: 2,
        basis: vec![1, 2, 4, 8],
    };
    let mut t = TensorF2::zero([4, 10, 10]);
    for _ in 0..64 {
        for y in &mut t.bits {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            *y = x & 1023;
        }
        let second = w.lower(&t).unwrap();
        w.rounds = 1;
        let first = w.lower(&t).unwrap();
        w.rounds = 2;
        if first >= second {
            continue;
        }
        let r = second - 1;
        let p = cut(&IntegerCuts, &t, r).unwrap();
        assert_eq!(p, Step::IntegerCuts(0, Box::new(w.clone())));
        check_frame(&t, r, &p, 32);
        assert!(verify(&t, second, &p).is_err());
        assert!(verify(&t, r, &Step::IntegerCuts(3, Box::new(w.clone()))).is_err());
        for rounds in [0, 1, 3, 255] {
            let mut u = w.clone();
            u.rounds = rounds;
            assert!(verify(&t, r, &Step::IntegerCuts(0, Box::new(u))).is_err());
        }
        for basis in [
            vec![],
            vec![1, 2],
            vec![1, 2, 3],
            vec![1, 2, 16],
            vec![1; 8],
        ] {
            let mut u = w.clone();
            u.basis = basis;
            assert!(verify(&t, r, &Step::IntegerCuts(0, Box::new(u))).is_err());
        }
        for order in [[1, 0, 2], [1, 2, 0]] {
            assert!(cut(&IntegerCuts, &t.permute(order), r).is_some());
        }
        return;
    }
    panic!("expected a strict gain from the second rounding");
}

#[test]
fn integer_boundary_for_a_single_line() {
    let mut t = TensorF2::zero([2, 2, 2]);
    t.bits = vec![1, 2, 2, 3];
    let p = cut(&IntegerCuts, &t, 2).unwrap();
    check_frame(&t, 2, &p, 32);
    assert!(verify(&t, 3, &p).is_err());
}
