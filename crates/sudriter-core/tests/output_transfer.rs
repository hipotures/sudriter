//! End-to-end tests for universal `OutputTransfer` (SDT v2 opcode 39, Astra Rule B + C).
use std::time::{Duration, Instant};
use sudriter_cert::{
    Step, TensorF2, encode,
    output_transfer::{FastField, Mode, Witness, perm_from_index},
    verify, verify_bytes,
};
use sudriter_core::{
    Budget, EventMask, NodeState, RuleOutcome, dispatch, generate,
    rules::output_transfer::OutputTransfer,
};

fn run_rule(t: &TensorF2, cap: usize, secs: u64) -> (RuleOutcome, Duration) {
    let mut node = NodeState::new(t.clone(), cap);
    let b = Budget::new(500_000, Duration::from_secs(secs));
    let start = Instant::now();
    let outcome = dispatch(&OutputTransfer, &mut node, EventMask::ROOT, &b);
    (outcome, start.elapsed())
}

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, hi: usize) -> usize {
        (self.next_u64() as usize) % hi
    }

    fn shuffle(&mut self, xs: &mut [usize]) {
        for i in (1..xs.len()).rev() {
            let j = self.range(i + 1);
            xs.swap(i, j);
        }
    }
}

fn permute_coords(t: &TensorF2, rng: &mut Rng) -> TensorF2 {
    let mut maps: [Vec<u32>; 3] = Default::default();
    for (axis, &dim) in t.dims.iter().enumerate() {
        let mut perm: Vec<usize> = (0..dim).collect();
        rng.shuffle(&mut perm);
        maps[axis] = perm.into_iter().map(|i| 1u32 << i).collect();
    }
    t.map(0, &maps[0]).map(1, &maps[1]).map(2, &maps[2])
}

#[test]
fn fast_field_matches_gf2ext_across_degrees() {
    for deg in 1..=10u8 {
        let poly = sudriter_cert::simultaneous_lifts::first_irreducible_poly(deg).unwrap();
        let ff = FastField::new(deg, poly).unwrap();
        let gf = ff.gf();
        let limit = ff.limit();
        for a in [1u32, 2, 3, limit - 1] {
            if a >= limit {
                continue;
            }
            let inv = ff.inv(a).unwrap();
            assert_eq!(ff.mul(a, inv), 1);
            assert_eq!(Some(inv), gf.inv(a));
            for b in [0u32, 1, 2, 3, limit / 2, limit - 1] {
                if b >= limit {
                    continue;
                }
                assert_eq!(ff.mul(a, b), gf.mul(a, b));
            }
        }
    }
    let p16 = sudriter_cert::simultaneous_lifts::first_irreducible_poly(16).unwrap();
    let ff16 = FastField::new(16, p16).unwrap();
    assert_eq!(ff16.mul(0x1234, ff16.inv(0x1234).unwrap()), 1);
}

#[test]
fn mm234_rule_b_standalone_and_open() {
    let t = generate::mm(2, 3, 4).unwrap();
    let (out, elapsed) = run_rule(&t, 19, 10);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x4 cap=19 must close via OutputTransfer (Rule B)");
    };
    assert_eq!(step.name(), "OutputTransfer");
    let (bytes, raw_len) = encode(&t, 19, &step).unwrap();
    let vstart = Instant::now();
    let (decoded, decoded_len) = verify_bytes(&t, 19, &bytes).unwrap();
    let velapsed = vstart.elapsed();
    assert_eq!(decoded, step);
    assert_eq!(decoded_len, raw_len);
    let Step::OutputTransfer(w) = &decoded else {
        panic!("expected Step::OutputTransfer");
    };
    assert!(matches!(w.mode, Mode::RuleB { coupled: None }));
    assert!(w.children.is_empty());
    eprintln!(
        "MM 2x3x4 cap=19: UNSAT via OutputTransfer RuleB ({raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
        bytes.len()
    );

    let (open, _) = run_rule(&t, 20, 5);
    assert!(matches!(open, RuleOutcome::Open));
}

#[test]
fn mm235_rule_b_coupled_substitution_and_open() {
    let t = generate::mm(2, 3, 5).unwrap();
    let (out, elapsed) = run_rule(&t, 24, 15);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 2x3x5 cap=24 must close via OutputTransfer (Rule B coupled)");
    };
    assert_eq!(step.name(), "OutputTransfer");
    let (bytes, raw_len) = encode(&t, 24, &step).unwrap();
    let vstart = Instant::now();
    let (decoded, decoded_len) = verify_bytes(&t, 24, &bytes).unwrap();
    let velapsed = vstart.elapsed();
    assert_eq!(decoded, step);
    assert_eq!(decoded_len, raw_len);
    let Step::OutputTransfer(w) = &decoded else {
        panic!("expected Step::OutputTransfer");
    };
    assert!(matches!(w.mode, Mode::RuleB { coupled: Some(_) }));
    assert!(!w.children.is_empty());
    eprintln!(
        "MM 2x3x5 cap=24: UNSAT via OutputTransfer RuleB+coupled (children={}, {raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
        w.children.len(),
        bytes.len()
    );

    let (open, _) = run_rule(&t, 25, 5);
    assert!(matches!(open, RuleOutcome::Open));
}

#[test]
fn mm333_rule_bc_and_open() {
    let t = generate::mm(3, 3, 3).unwrap();
    let (out, elapsed) = run_rule(&t, 20, 15);
    let RuleOutcome::Excluded(step) = out else {
        panic!("MM 3x3x3 cap=20 must close via OutputTransfer (Rule B+C)");
    };
    assert_eq!(step.name(), "OutputTransfer");
    let (bytes, raw_len) = encode(&t, 20, &step).unwrap();
    let vstart = Instant::now();
    let (decoded, decoded_len) = verify_bytes(&t, 20, &bytes).unwrap();
    let velapsed = vstart.elapsed();
    assert_eq!(decoded, step);
    assert_eq!(decoded_len, raw_len);
    let Step::OutputTransfer(w) = &decoded else {
        panic!("expected Step::OutputTransfer");
    };
    let Mode::RuleBC {
        pts,
        planes_left,
        planes_right,
    } = &w.mode
    else {
        panic!("expected Mode::RuleBC for MM 3x3x3 cap=20");
    };
    assert_eq!(pts.len(), 14);
    assert_eq!(planes_left.len(), 7);
    assert_eq!(planes_right.len(), 7);
    eprintln!(
        "MM 3x3x3 cap=20: UNSAT via OutputTransfer RuleBC (children={}, {raw_len} B raw, {} B zstd, search={elapsed:?}, verify={velapsed:?})",
        w.children.len(),
        bytes.len()
    );

    for open_cap in [21usize, 22, 23] {
        let (open, _) = run_rule(&t, open_cap, 5);
        assert!(
            matches!(open, RuleOutcome::Open),
            "MM 3x3x3 cap={open_cap} must stay Open"
        );
    }
}

#[test]
fn mm333_basis_permuted_variants_all_close_at_20_and_open_at_23() {
    let base = generate::mm(3, 3, 3).unwrap();
    let mut rng = Rng(0xC0DEC0DE_1234_5678);
    let axis_perms = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [1, 0, 2]];
    for (idx, ap) in axis_perms.into_iter().enumerate() {
        let t = permute_coords(&base.permute(ap), &mut rng);
        let (out, elapsed) = run_rule(&t, 20, 15);
        let RuleOutcome::Excluded(step) = out else {
            panic!("permuted MM 3x3x3 #{idx} (axis_perm={ap:?}) cap=20 must close");
        };
        let (bytes, raw_len) = encode(&t, 20, &step).unwrap();
        verify_bytes(&t, 20, &bytes).unwrap();
        eprintln!(
            "MM 3x3x3 perm#{idx} {ap:?}: UNSAT ({raw_len} B raw, {} B zstd) in {elapsed:?}",
            bytes.len()
        );
        let (open, _) = run_rule(&t, 23, 5);
        assert!(matches!(open, RuleOutcome::Open));
    }
}

#[test]
fn random_planted_rank_tensors_have_zero_false_unsat() {
    let mut rng = Rng(0xA57A_0101_5EED);
    let mut checked = 0usize;

    // 64 tensors with dims in 2..=6 and 1..=11 planted terms (including repeats/zero/restricted).
    for i in 0..64usize {
        let dims = [
            2 + rng.range(5),
            2 + rng.range(5),
            2 + rng.range(5),
        ];
        let cap = 1 + rng.range(11);
        let mut t = TensorF2::zero(dims);
        let mut terms: Vec<[u32; 3]> = (0..cap)
            .map(|_| {
                [
                    1 + (rng.range((1 << dims[0]) - 1) as u32),
                    1 + (rng.range((1 << dims[1]) - 1) as u32),
                    1 + (rng.range((1 << dims[2]) - 1) as u32),
                ]
            })
            .collect();
        if i % 7 == 0 && cap >= 2 {
            terms[cap - 1] = terms[0];
        }
        if i % 11 == 0 {
            terms[cap - 1][0] = 0;
        }
        if i % 5 == 1 {
            let mask = (1u32 << (dims[0] - 1)) - 1;
            for term in &mut terms {
                term[0] &= mask;
            }
        }
        for term in terms {
            if term.iter().all(|&x| x != 0) {
                t.add(term);
            }
        }
        let (out, _) = run_rule(&t, cap, 2);
        assert!(
            !matches!(out, RuleOutcome::Excluded(_)),
            "false UNSAT on planted tensor #{i} dims={dims:?} cap={cap}"
        );
        checked += 1;
    }

    // 32 tensors of shape 4x7x2 with 8..=15 planted terms.
    for i in 0..32usize {
        let dims = [4, 7, 2];
        let cap = 8 + rng.range(8);
        let mut t = TensorF2::zero(dims);
        for _ in 0..cap {
            let term = [
                1 + (rng.range((1 << dims[0]) - 1) as u32),
                1 + (rng.range((1 << dims[1]) - 1) as u32),
                1 + (rng.range((1 << dims[2]) - 1) as u32),
            ];
            t.add(term);
        }
        let (out, _) = run_rule(&t, cap, 2);
        assert!(
            !matches!(out, RuleOutcome::Excluded(_)),
            "false UNSAT on 4x7x2 planted tensor #{i} cap={cap}"
        );
        checked += 1;
    }
    assert_eq!(checked, 96);
}

#[test]
fn adversarial_tampering_rejected_across_all_modes() {
    // 1. MM 2x3x4 (RuleB standalone).
    let m234 = generate::mm(2, 3, 4).unwrap();
    let RuleOutcome::Excluded(s234) = run_rule(&m234, 19, 10).0 else {
        panic!("expected MM 2x3x4 proof");
    };
    let (b234, _) = encode(&m234, 19, &s234).unwrap();
    verify_bytes(&m234, 19, &b234).unwrap();
    assert!(verify_bytes(&m234, 20, &b234).is_err());
    let (rebound_20, _) = encode(&m234, 20, &s234).unwrap();
    assert!(verify_bytes(&m234, 20, &rebound_20).is_err());
    // Truncated, trailing, bit-flipped zstd.
    assert!(verify_bytes(&m234, 19, &b234[..b234.len() - 1]).is_err());
    let mut trail = b234.clone();
    trail.push(0x42);
    assert!(verify_bytes(&m234, 19, &trail).is_err());
    let mut flip = b234.clone();
    let mid = flip.len() / 2;
    flip[mid] ^= 1;
    assert!(verify_bytes(&m234, 19, &flip).is_err());

    let Step::OutputTransfer(w234) = s234 else {
        panic!("expected OutputTransfer");
    };
    // Invalid / reducible poly.
    let mut bad_poly = w234.clone();
    bad_poly.poly = (1 << bad_poly.degree) | 1;
    if bad_poly.degree == 6 {
        bad_poly.poly = (1 << 6) | (1 << 2) | 1; // (t^3+t+1)^2
    } else {
        bad_poly.poly = (1 << bad_poly.degree) | 2; // even, divisible by t
    }
    assert!(bad_poly.pack_meta().is_err());
    assert!(verify(&m234, 19, &Step::OutputTransfer(bad_poly)).is_err());

    // Invalid perm.
    assert!(perm_from_index(6).is_err());
    let mut bad_perm = w234.clone();
    bad_perm.perm = [0, 0, 1];
    assert!(bad_perm.pack_meta().is_err());
    assert!(verify(&m234, 19, &Step::OutputTransfer(bad_perm)).is_err());

    // Dependent L.
    let mut dep_l = w234.clone();
    dep_l.masks[0][0] = 0;
    let (z, _) = encode(&m234, 19, &Step::OutputTransfer(dep_l)).unwrap();
    assert!(verify_bytes(&m234, 19, &z).is_err());

    // Forged transfer.
    let mut bad_tr = w234.clone();
    assert!(!bad_tr.transfers.is_empty());
    bad_tr.transfers[0][0][0] ^= 1;
    let (z, _) = encode(&m234, 19, &Step::OutputTransfer(bad_tr)).unwrap();
    assert!(verify_bytes(&m234, 19, &z).is_err());

    // Broken binary injectivity (corrupt second mask so a binary x lands in ker).
    if w234.masks.len() == 3 && w234.free {
        let mut bad_free = w234.clone();
        bad_free.masks[1].fill(0);
        let (z, _) = encode(&m234, 19, &Step::OutputTransfer(bad_free)).unwrap();
        assert!(verify_bytes(&m234, 19, &z).is_err());
    }

    // Trailing byte and out-of-field element in meta_bytes.
    let mut meta_trail = w234.pack_meta().unwrap();
    meta_trail.push(0);
    assert!(Witness::unpack_meta(w234.perm, &meta_trail).is_err());
    let mut meta_oof = w234.pack_meta().unwrap();
    if w234.degree <= 8 {
        meta_oof[8] = 0xFF;
    } else {
        meta_oof[9] = 0xFF;
    }
    assert!(Witness::unpack_meta(w234.perm, &meta_oof).is_err());

    // 2. MM 2x3x5 (RuleB coupled substitution).
    let m235 = generate::mm(2, 3, 5).unwrap();
    let RuleOutcome::Excluded(s235) = run_rule(&m235, 24, 15).0 else {
        panic!("expected MM 2x3x5 proof");
    };
    let (rebound_25, _) = encode(&m235, 25, &s235).unwrap();
    assert!(verify_bytes(&m235, 25, &rebound_25).is_err());
    let Step::OutputTransfer(w235) = s235 else {
        panic!("expected OutputTransfer");
    };
    // Dropped coupled data at cap=24.
    let mut no_coupled = w235.clone();
    no_coupled.mode = Mode::RuleB { coupled: None };
    no_coupled.children.clear();
    let (z, _) = encode(&m235, 24, &Step::OutputTransfer(no_coupled)).unwrap();
    assert!(verify_bytes(&m235, 24, &z).is_err());
    // Weakened child proof (replaced by Flat(0)).
    let mut weak_child = w235.clone();
    weak_child.children[0] = Step::Flat(0);
    let (z, _) = encode(&m235, 24, &Step::OutputTransfer(weak_child)).unwrap();
    assert!(verify_bytes(&m235, 24, &z).is_err());
    // Extra unreferenced child proof.
    let mut extra_child = w235.clone();
    extra_child.children.push(Step::Flat(0));
    let (z, _) = encode(&m235, 24, &Step::OutputTransfer(extra_child)).unwrap();
    assert!(verify_bytes(&m235, 24, &z).is_err());
    // Missing child proof.
    let mut missing_child = w235.clone();
    missing_child.children.pop();
    assert!(missing_child.pack_meta().is_err());
    assert!(verify(&m235, 24, &Step::OutputTransfer(missing_child)).is_err());
    // Dropped fibre ref.
    let mut drop_fibre = w235.clone();
    if let Mode::RuleB {
        coupled: Some(refs),
    } = &mut drop_fibre.mode
    {
        refs.pop();
    }
    let (z, _) = encode(&m235, 24, &Step::OutputTransfer(drop_fibre)).unwrap();
    assert!(verify_bytes(&m235, 24, &z).is_err());

    // 3. MM 3x3x3 (RuleBC).
    let m333 = generate::mm(3, 3, 3).unwrap();
    let RuleOutcome::Excluded(s333) = run_rule(&m333, 20, 15).0 else {
        panic!("expected MM 3x3x3 proof");
    };
    let (rebound_21, _) = encode(&m333, 21, &s333).unwrap();
    assert!(verify_bytes(&m333, 21, &rebound_21).is_err());
    let Step::OutputTransfer(w333) = s333 else {
        panic!("expected OutputTransfer");
    };
    // Dropped point ref.
    let mut drop_pt = w333.clone();
    if let Mode::RuleBC { pts, .. } = &mut drop_pt.mode {
        pts.pop();
    }
    let (z, _) = encode(&m333, 20, &Step::OutputTransfer(drop_pt)).unwrap();
    assert!(verify_bytes(&m333, 20, &z).is_err());
    // Dropped left plane ref.
    let mut drop_pl = w333.clone();
    if let Mode::RuleBC { planes_left, .. } = &mut drop_pl.mode {
        planes_left.pop();
    }
    let (z, _) = encode(&m333, 20, &Step::OutputTransfer(drop_pl)).unwrap();
    assert!(verify_bytes(&m333, 20, &z).is_err());
    // Dropped right plane ref.
    let mut drop_pr = w333.clone();
    if let Mode::RuleBC { planes_right, .. } = &mut drop_pr.mode {
        planes_right.pop();
    }
    let (z, _) = encode(&m333, 20, &Step::OutputTransfer(drop_pr)).unwrap();
    assert!(verify_bytes(&m333, 20, &z).is_err());
    // Weakened point child proof.
    let mut weak_pt = w333.clone();
    weak_pt.children[0] = Step::Flat(0);
    let (z, _) = encode(&m333, 20, &Step::OutputTransfer(weak_pt)).unwrap();
    assert!(verify_bytes(&m333, 20, &z).is_err());
    // Invalid order length on point child ref.
    let mut bad_ord = w333.clone();
    if let Mode::RuleBC { pts, .. } = &mut bad_ord.mode
        && let Some(cr) = pts.iter_mut().flatten().next()
    {
        cr.order = Some(vec![0, 0, 1]);
    }
    let (z, _) = encode(&m333, 20, &Step::OutputTransfer(bad_ord)).unwrap();
    assert!(verify_bytes(&m333, 20, &z).is_err());
    // Weakened l_g on point child ref.
    let mut weak_lg = w333.clone();
    if let Mode::RuleBC { pts, .. } = &mut weak_lg.mode
        && let Some(cr) = pts.iter_mut().flatten().next()
    {
        cr.l_g = cr.l_g.saturating_sub(1).max(1);
    }
    let (z, _) = encode(&m333, 20, &Step::OutputTransfer(weak_lg)).unwrap();
    assert!(verify_bytes(&m333, 20, &z).is_err());
}
