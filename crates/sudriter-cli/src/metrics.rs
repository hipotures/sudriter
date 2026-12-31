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
    rows.into_iter().map(|(rule, action)| {
        let (status, reason) = match action {
            Some(Entered) => ("Called", ""),
            None => ("Not reached", ""),
            Some(WideUnsupported) => ("Skipped", "Unavailable for axes above 32"),
            Some(CoveredByQ4) => ("Skipped", "Q4 already searched this partition"),
            Some(Filtered) => ("Skipped", requirements(rule)),
        };
        json!({"rule":NAMES[rule as usize],"action":status,"shape":shape,"target":pass.cap,"reason":reason})
    }).collect()
}

fn requirements(rule: RuleId) -> &'static str {
    match rule {
        RuleId::Contraction => "Needs two axes larger than the target",
        RuleId::Capacity => "Needs an axis of size at most 10",
        RuleId::SpanCut => "Needs c ≤ 18, ab ≤ 128 and target − c in 0…5",
        RuleId::Multiplicity => "Needs a in 3…4 and target ≥ 2",
        RuleId::TightCover => {
            "Needs a in 3…6, b in 2…8, target ≥ 2, 2c > target and 3c+2 > 2×target"
        }
        RuleId::MixedGrid => "Needs a,b in 2…9, a+b ≤ 16 and target in 2…c+7",
        RuleId::Weights1C => "Needs a+b ≤ 16, ab ≤ 64, d = target − c in 0…5 and 2^d ≤ target",
        RuleId::Q4 => "Needs a+b ≤ 16, ab ≤ 64 and target − c = 4",
        RuleId::Labels2A => "Needs a+b ≤ 16, ab ≤ 64 and target ≤ c+5",
        RuleId::Quotient => "Needs a or b in 2…9 and target ≥ 1",
        RuleId::RestrictedRQ => "Needs a,b ≤ 9, a+b ≤ 16, ab ≤ 64 and target ≥ 1",
        RuleId::Packing => "Needs an axis of size at most 16 and both others at least 3",
        _ => "Root condition not met",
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
