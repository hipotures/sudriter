mod general;
use general::{check_frame, cut, oracle};
use sudriter_cert::{koszul_packing::Witness, verify};
use sudriter_core::{rules::koszul_packing::KoszulPacking, *};

fn alternating(k: usize) -> TensorF2 {
    let mut t = TensorF2::zero([3, k * 3, k * 3]);
    for j in 0..k {
        for i in 0..3 {
            for l in 0..3 {
                if i != l {
                    t.add([1 << i, 1 << (3 * j + l), 1 << (3 * j + 3 - i - l)]);
                }
            }
        }
    }
    t
}

#[test]
fn binary_oracle() {
    assert!(oracle(&KoszulPacking) > 0);
}

#[test]
fn two_exterior_degrees_and_all_axes() {
    let t = alternating(9);
    for order in [[0, 1, 2], [1, 0, 2], [1, 2, 0]] {
        let q = t.permute(order);
        let p = cut(&KoszulPacking, &q, 35).unwrap();
        assert!(verify(&q, 36, &p).is_err());
    }
    let mut u = TensorF2::zero([5, 6, 6]);
    for i in 0..5 {
        u.add([1 << i, 1 << i, 1 << i]);
    }
    let p = Step::KoszulPacking(
        0,
        Box::new(Witness {
            masks: vec![1, 2, 4, 8, 16],
        }),
    );
    let bytes = sudriter_cert::encode(&u, 4, &p).unwrap().0;
    assert_eq!(sudriter_cert::verify_bytes(&u, 4, &bytes).unwrap().0, p);
    assert!(verify(&u, 5, &p).is_err());
}

#[test]
fn malformed_exterior_witnesses() {
    let t = alternating(3);
    let p = cut(&KoszulPacking, &t, 11).unwrap();
    check_frame(&t, 11, &p, 29);
    for masks in [
        vec![],
        vec![1, 2],
        vec![1, 2, 4, 8],
        vec![1, 2, 3],
        vec![1, 2, 8],
        vec![1, 2, 0],
    ] {
        let p = Step::KoszulPacking(0, Box::new(Witness { masks }));
        assert!(verify(&t, 11, &p).is_err());
    }
    let v = Box::new(Witness {
        masks: vec![1, 2, 4],
    });
    assert!(verify(&t, 11, &Step::KoszulPacking(3, v)).is_err());
    let u = TensorF2::zero([5, 13, 13]);
    assert!(
        Witness {
            masks: vec![1, 2, 4, 8, 16]
        }
        .lower(&u)
        .is_err()
    );
}
