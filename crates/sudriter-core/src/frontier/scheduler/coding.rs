use super::*;

#[cfg(test)]
#[path = "pricing_tests.rs"]
mod pricing_tests;

/// Used after Packing leaves a fresh child or a restored root open.
pub(super) fn scan(state: &mut NodeState, b: &Budget) -> RuleOutcome {
    for rule in [
        &rules::punctured_code::PuncturedCode as &dyn Rule,
        &rules::mixed_distance_packing::MixedDistancePacking,
        &rules::basis_pricing::BasisPricing,
        &rules::subcode_spectrum::SubcodeSpectrum,
        &rules::higher_rank_pricing::HigherRankPricing,
        &rules::triple_packing::TriplePacking,
        &rules::multi_puncture::MultiPuncture,
        &rules::split_compatibility::SplitCompatibility,
        &rules::inverse_triple::InverseTriple,
        &rules::factor_rank_coverage::FactorRankCoverage,
        &rules::koszul_packing::KoszulPacking,
        &rules::disjoint_support::DisjointSupport,
        &rules::weight_distribution::WeightDistribution,
        &rules::integer_cuts::IntegerCuts,
        &rules::shared_products::SharedProducts,
    ] {
        let result = dispatch(rule, state, EventMask::ROOT, b);
        if !matches!(result, RuleOutcome::Open) {
            return result;
        }
    }
    RuleOutcome::Open
}

pub(super) fn refresh(root: &Node, b: &Budget) -> Option<(Step, Recipe)> {
    let mut state = NodeState::new(root.tensor.clone(), root.cap);
    let RuleOutcome::Excluded(p) = scan(&mut state, b) else {
        return None;
    };
    sudriter_cert::verify(&root.tensor, root.cap, &p).ok()?;
    let recipe = Recipe::local(&root.tensor, root.cap, &p)?;
    Some((p, recipe))
}

#[test]
fn scan_stops_at_the_first_verified_coding_leaf() {
    let t = generate::ss(4).unwrap();
    for (tensor, r, expected, mixed) in [
        (t.clone(), 24, Step::PuncturedCode(2), 0),
        (t.quotient(0, 2), 23, Step::MixedDistancePacking(2), 1),
    ] {
        let b = Budget::new(500_000, Duration::from_secs(8));
        let mut state = NodeState::new(tensor.clone(), r);
        let RuleOutcome::Excluded(p) = scan(&mut state, &b) else {
            panic!("missing coding leaf");
        };
        assert_eq!(p, expected);
        assert_eq!(
            b.stats.calls[RuleId::PuncturedCode as usize].load(Relaxed),
            1
        );
        assert_eq!(
            b.stats.calls[RuleId::MixedDistancePacking as usize].load(Relaxed),
            mixed
        );
        let (bytes, _) = sudriter_cert::encode(&tensor, r, &p).unwrap();
        assert_eq!(
            sudriter_cert::verify_bytes(&tensor, r, &bytes).unwrap().0,
            p
        );
    }
}
