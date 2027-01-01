use std::{collections::HashSet, time::Duration};
use sudriter_core::{
    rules::{basis_pricing::BasisPricing, subcode_spectrum::SubcodeSpectrum},
    *,
};

/// Exercise both rules on either side of the true rank. Eight displayed
/// terms give the upper bound and the B flattening gives the lower bound.
/// The first seven A factors lie in a three-space. The eighth is killed
/// by a four-space of output masks, giving a low-rank subcode.
#[test]
fn pricing_and_spectrum_on_exact_rank_eight_tensors() {
    let mut seed = 0x5ca7_8b90_7d2a_11a3u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as u32
    };
    let mut cuts = [0usize; 2];
    let mut cases = [0usize; 2];
    let mut seen = HashSet::new();
    for _ in 0..40_000 {
        let mut t = TensorF2::zero([4, 8, 5]);
        for i in 0..8 {
            let a = if i == 7 { 8 } else { 1 + next() % 7 };
            let c = if i < 4 {
                (1 << i) | (next() & 16)
            } else if i == 7 {
                16
            } else {
                (1 + next() % 15) | (next() & 16)
            };
            t.add([a, 1 << i, c]);
        }
        if t.support(1).len() != 8 {
            continue;
        }
        let d: Vec<_> = (1..32).map(|h| rank(t.contraction(2, h))).collect();
        if d.iter().any(|&v| v < 2) || !d.contains(&4) || !seen.insert(t.bits.clone()) {
            continue;
        }
        assert!(d[..15].iter().all(|&v| v <= 3));
        for order in [[0, 1, 2], [0, 2, 1], [2, 0, 1]] {
            let u = t.permute(order);
            for r in 6..=9 {
                let b = Budget::new(500_000, Duration::from_secs(5));
                let mut state = NodeState::new(u.clone(), r);
                for (i, rule) in [&BasisPricing as &dyn Rule, &SubcodeSpectrum]
                    .into_iter()
                    .enumerate()
                {
                    assert!(rule.probe(&state, EventMask::ROOT) == Applicability::Run);
                    cases[i] += 1;
                    if let RuleOutcome::Excluded(p) =
                        dispatch(rule, &mut state, EventMask::ROOT, &b)
                    {
                        assert!(r < 8);
                        let (bytes, _) = sudriter_cert::encode(&u, r, &p).unwrap();
                        assert_eq!(sudriter_cert::verify_bytes(&u, r, &bytes).unwrap().0, p);
                        cuts[i] += 1;
                    }
                }
                assert!(!b.expired());
            }
        }
        if seen.len() == 128 {
            break;
        }
    }
    println!("tested={cases:?}, verified_cuts={cuts:?}");
    assert_eq!(seen.len(), 128);
    assert_eq!(cases, [128 * 3 * 4; 2]);
    assert!(cuts[0] >= 264 && cuts[1] >= 426);
}
