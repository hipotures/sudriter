//! Rule counters are scoped to a proof budget. Accumulate each completed
//! budget once, and only read the active budget when publishing a snapshot.
use super::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub fn root_pass(c: &Counters) -> Vec<Value> {
    use rules::RootAction::*;
    let Some(pass) = c.root_pass.get() else {
        return vec![];
    };
    let [a, b, c] = pass.dims;
    let shape = format!("{a}×{b}×{c}");
    let mut rows: Vec<_> = pass.observations().collect();
    rows.sort_by_key(|(_, action)| match action {
        Some(Entered) => 0,
        Some(_) => 1,
        None => 2,
    });
    rows.into_iter()
        .map(|(rule, action)| {
            let (status, reason) = match action {
                Some(Entered) => ("Called", String::new()),
                None => ("Not reached", String::new()),
                Some(WideUnsupported) => (
                    "Skipped",
                    format!("Wide root dispatch · largest axis {}", a.max(b).max(c)),
                ),
                Some(CoveredByQ4) => ("Skipped", "Partition handled by Q4".into()),
                Some(Filtered) => ("Skipped", filter_reason(rule, pass.dims, pass.cap)),
            };
            json!({"rule":NAMES[rule as usize],"action":status,"shape":shape,"target":pass.cap,"reason":reason})
        })
        .collect()
}

// The recorded action belongs to the direct root dispatch. Rule counters
// also include nested work, so they cannot determine this action. Saved
// observations contain dimensions and cap but no node budget or ranks.
fn filter_reason(rule: RuleId, dims: [usize; 3], cap: usize) -> String {
    use rules::{
        mixed_grid::MixedGrid, quotient::Quotient, restricted_rq::RestrictedRQ, span_cut::SpanCut,
    };
    let [a, b, c] = dims;
    let delta = cap as i128 - c as i128;
    let shape_reason = match rule {
        RuleId::TightCover => rules::tight_cover_filter::shape_filter(dims, cap),
        RuleId::SpanCut => SpanCut::shape_filter(dims, cap),
        RuleId::MixedGrid => MixedGrid::shape_filter(dims, cap),
        RuleId::Quotient => Quotient::shape_filter(dims, cap),
        RuleId::RestrictedRQ => RestrictedRQ::shape_filter(dims, cap),
        _ => None,
    };
    if let Some(reason) = shape_reason {
        return format!("{reason} · a+b={}, ab={}, target−c={delta}", a + b, a * b);
    }
    match rule {
        RuleId::Contraction => {
            let mut sorted = dims;
            sorted.sort_unstable();
            format!("Contraction rank ≤ {} · target {cap}", sorted[1])
        }
        RuleId::Capacity => format!(
            "Axis enumeration filter · smallest axis {}",
            a.min(b).min(c)
        ),
        RuleId::Multiplicity => format!("Needs a in 3…4 and target ≥ 2 · a={a}, target={cap}"),
        RuleId::Packing => format!("No eligible packing axis among {a}, {b}, {c}"),
        RuleId::SharedProducts => format!(
            "Direct probe skipped for {a}×{b}×{c} at target {cap}. Rank may check a lower cap separately."
        ),
        RuleId::OrbitTransport => format!(
            "No eligible symmetry-cover axis among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::PencilDual => format!(
            "No eligible pencil-dual axis (dim 2…6) among {a}, {b}, {c}"
        ),
        RuleId::SubspaceConflict => format!(
            "No eligible subspace-conflict axis among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::SimultaneousLifts => format!(
            "No eligible simultaneous-lifts axis (dim 3…10) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::HyperedgeConflict => format!(
            "No eligible hyperedge-conflict axis among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::OutputTransfer => format!(
            "No eligible output-transfer axis (dim 2…10) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::SkewAugmentation => format!(
            "No eligible skew-augmentation orientation (a in 3…10, b in 2…14, c in 3…32) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::MovingSkew => format!(
            "No eligible moving-skew orientation (a in 2…16, b in 2…16, c in 2…32) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::MovingProducts => format!(
            "No eligible moving-products orientation (a, b, c in 2…32) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::AnisotropicKrawtchouk => format!(
            "No eligible anisotropic-krawtchouk axis (dim 2…12, target 1…128) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::CoupledConductors => format!(
            "No eligible coupled-conductors orientation (P in 2…7, n in 3…6, t in 2…10) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::ProjectionMoments => format!(
            "No eligible projection-moments orientation (x, y, z in 2…7, dims 4…32) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::OrbitResidual => format!(
            "No eligible orbit-residual orientation (concise dims 1…9, cap ≤ 40) among {a}, {b}, {c} at target {cap}"
        ),
        RuleId::TightCover | RuleId::Weights1C | RuleId::Q4 | RuleId::Labels2A
            if !sudriter_cert::valid_class_shape(dims) =>
        {
            format!(
                "Needs a+b ≤ 16 and ab ≤ 64 · a+b={}, ab={}, target−c={delta}",
                a + b,
                a * b
            )
        }
        RuleId::TightCover | RuleId::Weights1C | RuleId::Q4 | RuleId::Labels2A if cap >= a * b => {
            format!("Target {cap} reaches the coordinate bound ab={}", a * b)
        }
        RuleId::TightCover => format!(
            "Cover filter · a={a}, b={b}, 2c={}, 3c+2={}, 2×target={}",
            2 * c,
            3 * c + 2,
            2 * cap
        ),
        RuleId::Weights1C | RuleId::Q4 | RuleId::Labels2A => {
            format!("Partition filter · target−c={delta}")
        }
        // A shape can pass the current geometric predicate despite a
        // recorded skip, e.g. after a budget filter or a version change.
        RuleId::SpanCut | RuleId::MixedGrid | RuleId::Quotient | RuleId::RestrictedRQ => {
            format!("Current shape test passes · recorded skip, target−c={delta}")
        }
        _ => format!("Recorded root skip · target−c={delta}"),
    }
}

#[derive(Clone, Copy, Default, Serialize, Deserialize)]
pub struct Metric {
    pub calls: u64,
    pub hits: u64,
    pub ns: u64,
    #[serde(default)]
    pub untimed_hits: u64,
}

impl Metric {
    fn add(&mut self, other: Self) {
        self.calls = self.calls.saturating_add(other.calls);
        self.hits = self.hits.saturating_add(other.hits);
        self.ns = self.ns.saturating_add(other.ns);
        self.untimed_hits = self.untimed_hits.saturating_add(other.untimed_hits);
    }
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub struct RuleTotals {
    // Persist by name so a change in dispatch order cannot reassign work.
    pub by_rule: BTreeMap<String, Metric>,
    pub partial: bool,
    pub partial_time: bool,
}

impl RuleTotals {
    // Older Visualis data contains counts and percentages but no durations.
    // A read-only count supplement is keyed by the exact checkpoint bytes.
    // It has no authority over proof inputs, bounds or the selected device.
    pub fn from_counts(data: &[u8]) -> Option<Self> {
        #[derive(Deserialize)]
        struct Counts {
            calls: u64,
            hits: u64,
        }
        let rows: BTreeMap<String, Counts> = serde_json::from_slice(data).ok()?;
        // Runs predating the packing rule have all the original counters.
        if rows.keys().any(|name| !NAMES.contains(&name.as_str()))
            || NAMES
                .iter()
                .take(RuleId::Packing as usize)
                .any(|name| *name != "Packing" && !rows.contains_key(*name))
        {
            return None;
        }
        let mut totals = Self {
            partial_time: true,
            ..Self::default()
        };
        for (name, Counts { calls, hits }) in rows {
            if hits > calls || calls > (1 << 53) - 1 {
                return None;
            }
            totals.by_rule.insert(
                name,
                Metric {
                    calls,
                    hits,
                    ns: 0,
                    untimed_hits: hits,
                },
            );
        }
        Some(totals)
    }

    pub fn include(&mut self, counters: &Counters) {
        for (i, name) in NAMES.iter().enumerate() {
            self.by_rule
                .entry(name.to_string())
                .or_default()
                .add(Metric {
                    calls: counters.calls[i].load(Relaxed),
                    hits: counters.wins[i].load(Relaxed),
                    ns: counters.ns[i].load(Relaxed),
                    untimed_hits: 0,
                });
        }
    }

    pub fn combined(mut self, previous: &Self) -> Self {
        self.partial |= previous.partial;
        self.partial_time |= previous.partial_time;
        for (name, value) in &previous.by_rule {
            self.by_rule.entry(name.clone()).or_default().add(*value);
        }
        self
    }

    fn metric(&self, name: &str) -> Metric {
        self.by_rule.get(name).copied().unwrap_or_default()
    }

    pub fn report(&self) -> Vec<Value> {
        NAMES.iter().map(|name| {
            let m = self.metric(name);
            json!({"rule": name, "calls": m.calls, "hits": m.hits, "us": m.ns / 1000, "ns": m.ns})
        }).collect()
    }

    pub fn dashboard(&self) -> Vec<Value> {
        let total: u128 = self.by_rule.values().map(|m| u128::from(m.ns)).sum();
        let mut rules = NAMES;
        rules.sort_by_key(|name| std::cmp::Reverse(self.metric(name).calls));
        rules
            .iter()
            .map(|name| {
                let m = self.metric(name);
                json!({"rule": name, "calls": m.calls, "hits": m.hits,
                "time_ms": m.ns as f64 / 1e6,
                "share": (total > 0).then(|| m.ns as f64 * 100. / total as f64),
                "yield_sec": (m.ns > 0).then(|| m.hits.saturating_sub(m.untimed_hits) as f64 * 1e9 / m.ns as f64)})
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_checkpoint_metrics_allow_missing_node_breakdown() {
        let mut old = serde_json::to_value(frontier::Metrics::default()).unwrap();
        for field in ["witnesses", "refuted", "memory_pending"] {
            old.as_object_mut().unwrap().remove(field).unwrap();
        }
        let decoded: frontier::Metrics = serde_json::from_value(old).unwrap();
        assert_eq!(
            (decoded.witnesses, decoded.refuted, decoded.memory_pending),
            (0, 0, 0)
        );
    }

    #[test]
    fn root_diagnostics_use_the_probe_and_the_observed_shape() {
        let dims = [10, 10, 16];
        let target = 31;
        let span = filter_reason(RuleId::SpanCut, dims, target);
        assert!(span.starts_with(rules::span_cut::SpanCut::shape_filter(dims, target).unwrap()));
        assert!(span.contains("target−c=15"));
        let classes = filter_reason(RuleId::Labels2A, dims, target);
        assert!(classes.contains("a+b=20, ab=100"));
        let contraction = filter_reason(RuleId::Contraction, [5, 7, 3], 8);
        assert!(contraction.contains("rank ≤ 5"));
        let below = filter_reason(RuleId::SpanCut, [3, 3, 5], 4);
        assert!(below.contains("target−c=-1"));
    }

    #[test]
    fn a_recorded_skip_does_not_invent_a_failed_geometry_test() {
        let dims = [9, 10, 15];
        let target = 19;
        assert!(rules::span_cut::SpanCut::shape_filter(dims, target).is_none());
        let recorded = filter_reason(RuleId::SpanCut, dims, target);
        assert!(recorded.contains("shape test passes"));
    }

    #[test]
    fn archived_calls_do_not_inflate_measured_yield() {
        let mut counts = json!({});
        for name in NAMES {
            counts[name] = json!({"calls": 0, "hits": 0});
        }
        counts[NAMES[0]] = json!({"calls": 4, "hits": 3});
        counts.as_object_mut().unwrap().remove("Packing");
        let old = RuleTotals::from_counts(&serde_json::to_vec(&counts).unwrap()).unwrap();
        assert_eq!(
            old.dashboard()
                .iter()
                .find(|row| row["rule"] == "Packing")
                .unwrap()["calls"],
            0
        );
        let current = Counters::default();
        current.calls[0].store(2, Relaxed);
        current.wins[0].store(1, Relaxed);
        current.ns[0].store(1_000_000, Relaxed);
        let mut run = RuleTotals::default();
        run.include(&current);
        let total = run.combined(&old);
        assert!(total.partial_time && !total.partial);
        let rows = total.dashboard();
        assert_eq!(rows[0]["calls"], 6);
        assert_eq!(rows[0]["hits"], 4);
        assert_eq!(rows[0]["yield_sec"], 1000.);
        counts[NAMES[0]]["hits"] = json!(5);
        assert!(RuleTotals::from_counts(&serde_json::to_vec(&counts).unwrap()).is_none());
    }

    #[test]
    fn cumulative_snapshots_sum_work_once_and_recompute_rates() {
        let first = Counters::default();
        first.calls[1].store(7, Relaxed);
        first.wins[1].store(2, Relaxed);
        first.ns[1].store(2_000_000, Relaxed);
        let mut past = RuleTotals::default();
        past.include(&first);
        let current = Counters::default();
        current.calls[0].store(1, Relaxed);
        current.ns[0].store(1_000_000, Relaxed);
        current.calls[1].store(3, Relaxed);
        current.wins[1].store(1, Relaxed);
        current.ns[1].store(1_000_000, Relaxed);
        let mut run = RuleTotals::default();
        run.include(&current);
        for _ in 0..5 {
            let rows = run.clone().combined(&past).dashboard();
            assert_eq!(rows[0]["rule"], NAMES[1]);
            assert_eq!(rows[0]["calls"], 10);
            assert_eq!(rows[0]["hits"], 3);
            assert_eq!(rows[0]["time_ms"], 3.);
            assert_eq!(rows[0]["share"], 75.);
            assert_eq!(rows[0]["yield_sec"], 1000.);
            assert_eq!(rows[1]["calls"], 1);
            assert_eq!(rows[2]["rule"], NAMES[2]);
            assert!(rows[2]["yield_sec"].is_null());
        }
    }
}
