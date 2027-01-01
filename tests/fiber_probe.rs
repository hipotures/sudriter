//! Constructive diagnostic on a fresh SS input. No solver state is loaded.
//! An unsuccessful one-slot test only concerns the supplied quotient model.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    path::PathBuf,
    time::{Duration, Instant},
};
use sudriter_core::{
    Budget, TensorF2, Term,
    frontier::{OneSlot, feasible_orbit, fiber_id, one_slot},
    generate, rank,
};
use sudriter_search::{
    check_entries,
    walk::{WalkParams, Walker},
};
use sudriter_telemetry::View;

#[derive(Parser)]
#[command(about = "Probe distinct 30-term quotient fibers of symmetric 4 by 4 multiplication")]
struct Args {
    /// Number of additional fibers after the symmetry controls.
    #[arg(long, default_value_t = 500)]
    cases: usize,
    /// Reproducible salt for the local flip walks.
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// Additional verified parent decomposition (JSON array of 32 triples). Repeatable.
    #[arg(long)]
    parent: Vec<PathBuf>,
    /// Include the first local witness in each direction in the output.
    #[arg(long)]
    examples: bool,
}

// Conjugation of the outputs and transposition preserve the ranks of
// individual matrices and of their pairwise sums. A changed histogram
// separates a witness from the whole control orbit. Equality is inconclusive.
fn signature(w: &[Term]) -> [u16; 10] {
    let matrix_rank = |v: u32| rank((0..4).map(|i| (v >> (4 * i)) & 15u32));
    let mut counts = [0; 10];
    for (i, &v) in w.iter().enumerate() {
        counts[matrix_rank(v[2])] += 1;
        for u in &w[..i] {
            counts[5 + matrix_rank(u[2] ^ v[2])] += 1;
        }
    }
    counts
}

#[derive(Default, Serialize)]
struct Counts {
    controls: usize,
    local: usize,
    outside_control_orbits: usize,
    minor: usize,
    infeasible: usize,
    incomplete: usize,
    models: usize,
}

#[derive(Default, Serialize)]
struct Direction {
    #[serde(flatten)]
    counts: Counts,
    first_local_attempt: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    example: Option<Vec<Term>>,
}

#[derive(Default)]
struct Probe {
    seen: HashSet<(usize, u32, Vec<Term>)>,
    fibers: HashSet<(usize, u32, [u8; 32])>,
    controls: HashSet<[u16; 10]>,
    signatures: HashSet<[u16; 10]>,
    directions: BTreeMap<(usize, u32), Direction>,
    total: Counts,
    parent: Option<Vec<Term>>,
    duplicate_witnesses: usize,
    duplicate_fibers: usize,
}

impl Probe {
    fn check(
        &mut self,
        t: &TensorF2,
        (axis, x): (usize, u32),
        w: &[Term],
        attempt: Option<usize>,
        budget: &Budget,
        examples: bool,
    ) -> Result<bool> {
        ensure!(
            axis < 2 && x > 0 && x < (1 << t.dims[axis]) && w.len() == 30,
            "unexpected quotient"
        );
        ensure!(
            check_entries(&t.quotient(axis, x), w),
            "invalid quotient witness on axis {axis} at {x}"
        );
        let mut ordered = w.to_vec();
        ordered.sort_unstable();
        if !self.seen.insert((axis, x, ordered)) {
            self.duplicate_witnesses += 1;
            return Ok(false);
        }
        let sig = signature(w);
        if attempt.is_none() {
            self.controls.insert(sig);
        }
        if !self.fibers.insert((axis, x, fiber_id(t, axis, x, w))) {
            self.duplicate_fibers += 1;
            return Ok(false);
        }
        self.signatures.insert(sig);
        let direction = self.directions.entry((axis, x)).or_default();
        if let Some(i) = attempt
            && direction.first_local_attempt.is_none()
        {
            direction.first_local_attempt = Some(i);
            if examples {
                direction.example = Some(w.to_vec());
            }
        }
        let outcome = one_slot(t, axis, x, w, budget);
        if let OneSlot::Model(model) = &outcome {
            ensure!(
                model.len() <= 31 && check_entries(t, model),
                "failed parent verification"
            );
            self.parent = Some(model.clone());
        }
        for counters in [&mut direction.counts, &mut self.total] {
            if attempt.is_some() {
                counters.local += 1;
                counters.outside_control_orbits += usize::from(!self.controls.contains(&sig));
            } else {
                counters.controls += 1;
            }
            match &outcome {
                OneSlot::Model(_) => counters.models += 1,
                OneSlot::Minor => counters.minor += 1,
                OneSlot::Infeasible => counters.infeasible += 1,
                OneSlot::Incomplete => counters.incomplete += 1,
            }
        }
        Ok(true)
    }
}

fn probe(args: &Args) -> Result<Value> {
    let started = Instant::now();
    let t = generate::ss(4)?;
    let mut parents: Vec<Vec<Term>> =
        vec![serde_json::from_slice(include_bytes!("ss4-model.json"))?];
    for path in &args.parent {
        parents.push(serde_json::from_slice(
            &fs::read(path).with_context(|| path.display().to_string())?,
        )?);
    }
    let budget = Budget::new(1_000_000, Duration::from_secs(30));
    let mut probe = Probe::default();
    let mut starts = Vec::new();
    let mut skipped_controls = 0usize;
    for parent in &parents {
        ensure!(
            parent.len() == 32 && check_entries(&t, parent),
            "invalid 32-term parent"
        );
        let mut orbit = Vec::new();
        feasible_orbit(&t, 31, parent, &budget, |axis, x, w| {
            orbit.push((axis, x, w));
            true
        });
        for (axis, x, w) in orbit {
            // Only 30-term input quotients preserve the four-by-four output
            // signature and match the one-slot question at cap 31.
            if axis == 2 || w.len() != 30 {
                skipped_controls += 1;
                continue;
            }
            if probe.check(&t, (axis, x), &w, None, &budget, args.examples)? {
                starts.push((
                    axis,
                    x,
                    w.into_iter()
                        .map(|term| term.map(u128::from))
                        .collect::<Vec<_>>(),
                ));
            }
            if probe.parent.is_some() || budget.expired() {
                break;
            }
        }
        if probe.parent.is_some() || budget.expired() {
            break;
        }
    }
    ensure!(!starts.is_empty(), "no 30-term quotient controls");
    // Pure equal-factor flips preserve the length unless a reduction is
    // exposed. Restart independently from an orbit representative each time.
    let params = WalkParams {
        plateau: u64::MAX,
        slack: 0,
        ..Default::default()
    };
    let mut attempts = 0usize;
    let mut flips = 0u64;
    let mut shorter = 0usize;
    let mut first_shorter = None;
    let limit = args.cases.saturating_mul(64);
    while probe.total.local < args.cases
        && attempts < limit
        && !budget.expired()
        && probe.parent.is_none()
    {
        let (axis, x, base) = &starts[attempts % starts.len()];
        let salt = args
            .seed
            .wrapping_add((attempts as u64).wrapping_mul(0x9e3779b97f4a7c15));
        let mut walker = Walker::from_terms(base, salt);
        let mut best = base.clone();
        walker.run(1 + (salt >> 56) % 31, &params, &mut best, 29, |_| {});
        attempts += 1;
        flips += walker.stats.flips;
        if walker.stats.flips == 0 && walker.rank() == 30 {
            continue;
        }
        let terms: Vec<Term> = walker
            .terms
            .iter()
            .map(|term| {
                term.map(|v| u32::try_from(v).expect("F2 flips preserve coordinate widths"))
            })
            .collect();
        if terms.len() < 30 {
            ensure!(
                check_entries(&t.quotient(*axis, *x), &terms),
                "invalid shorter quotient"
            );
            shorter += 1;
            first_shorter.get_or_insert_with(|| {
                json!({
                    "attempt":attempts, "axis":axis, "x":x, "terms":terms
                })
            });
            continue;
        }
        probe.check(
            &t,
            (*axis, *x),
            &terms,
            Some(attempts),
            &budget,
            args.examples,
        )?;
    }
    let directions = probe
        .directions
        .iter()
        .map(|(&(axis, x), d)| {
            let mut row = json!(d);
            row["axis"] = json!(axis);
            row["x"] = json!(x);
            row
        })
        .collect::<Vec<_>>();
    Ok(json!({
        "target":31, "verdict":if probe.parent.is_some() { "SAT" } else { "UNKNOWN" },
        "requested_local":args.cases, "seed":args.seed, "parents":parents.len(),
        "attempts":attempts, "flips":flips, "shorter_quotients":shorter,
        "first_shorter":first_shorter, "skipped_controls":skipped_controls,
        "distinct_witnesses":probe.seen.len(), "distinct_fibers":probe.fibers.len(),
        "duplicate_witnesses":probe.duplicate_witnesses, "duplicate_fibers":probe.duplicate_fibers,
        "rank_signatures":probe.signatures.len(), "control_signatures":probe.controls.len(),
        "totals":probe.total, "directions":directions, "direction_count":directions.len(),
        "verified_parent":probe.parent,
        "elapsed_ms":started.elapsed().as_secs_f64()*1000.,
    }))
}

fn main() -> Result<()> {
    let args = Args::parse();
    let view = View::gate(&format!(
        "SS 4 · {} local quotient fibers · seed {}",
        args.cases, args.seed
    ))?;
    view.event("running")?;
    let result = probe(&args).and_then(|mut data| {
        data["experiment_id"] = json!(view.id);
        println!("{data}");
        ensure!(
            !data["verified_parent"].is_null()
                || (data["totals"]["local"] == args.cases && data["totals"]["incomplete"] == 0),
            "fixed-fiber probe did not complete"
        );
        Ok(())
    });
    view.event(if result.is_ok() {
        "completed"
    } else {
        "failed"
    })?;
    result
}
