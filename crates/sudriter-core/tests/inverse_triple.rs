mod general;
use general::{check_frame, cut, oracle};
use sudriter_cert::{inverse_triple::Witness, verify};
use sudriter_core::{rules::inverse_triple::InverseTriple, *};

#[test]
fn binary_oracle() {
    assert!(oracle(&InverseTriple) > 0);
}

#[test]
fn both_factor_orders_and_dense_restrictions() {
    for (m, k, n, r) in [
        (3, 3, 2, 11),
        (3, 3, 3, 17),
        (3, 3, 4, 22),
        (3, 4, 4, 24),
        (4, 4, 4, 32),
        (4, 5, 4, 33),
        (5, 5, 5, 52),
    ] {
        let t = generate::mm(m, k, n).unwrap();
        for order in [
            [0, 1, 2],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [0, 2, 1],
            [2, 1, 0],
        ] {
            let u = t.permute(order);
            let p = cut(&InverseTriple, &u, r).expect("missing orientation");
            assert!(verify(&u, r + 1, &p).is_err());
        }
    }
    let t = generate::mm(3, 3, 2).unwrap();
    let Step::InverseTriple(0, w) = cut(&InverseTriple, &t, 11).unwrap() else {
        panic!()
    };
    let q = t.map(0, &w.basis);
    let u = generate::dense(q, 23).unwrap().0;
    assert_eq!(u.dims, [3, 6, 6]);
    assert!(cut(&InverseTriple, &u, 11).is_some());
}

#[test]
fn malformed_prices_shapes_and_inverses() {
    let t = generate::mm(3, 3, 4).unwrap();
    let p = cut(&InverseTriple, &t, 22).unwrap();
    check_frame(&t, 22, &p, 27);
    let Step::InverseTriple(a, w) = p else {
        panic!()
    };
    assert_eq!(a, 0);
    let bad = |f: fn(&mut Witness)| {
        let mut v = w.clone();
        f(&mut v);
        assert!(verify(&t, 22, &Step::InverseTriple(a, v)).is_err());
    };
    bad(|w| w.basis[1] = w.basis[0]);
    bad(|w| w.basis[1] = 1 << 10);
    bad(|w| w.rows.clear());
    bad(|w| w.rows[0].masks[1] = 0);
    bad(|w| w.rows[0].masks[1] = 8);
    bad(|w| w.rows[0].masks[1] = w.rows[0].masks[0]);
    bad(|w| w.rows[0].price = 0);
    bad(|w| w.rows[0].price = u16::MAX);
    bad(|w| w.rows[0].g[0] ^= 1);
    bad(|w| w.rows[0].h[0] ^= 1);
    bad(|w| w.rows[0].h[0] |= 1 << 12);
    bad(|w| {
        w.rows[0].g.pop();
    });
    bad(|w| {
        w.rows[0].g.pop();
        w.rows[0].h.pop();
    });
    assert!(verify(&t, 22, &Step::InverseTriple(3, w)).is_err());
}
