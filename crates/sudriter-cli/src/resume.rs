//! Unfinished searches retain their verified bounds and geometric frontier.
//! A continuation rechecks the saved evidence before dispatching open work.
use super::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::env;
use sudriter_telemetry::{View, ident};

fn label(value: &str) -> Result<&str> {
    let value = value.trim();
    ensure!(
        (1..=256).contains(&value.len()) && !value.chars().any(char::is_control),
        "titles must contain 1 to 256 UTF-8 bytes with no control characters"
    );
    Ok(value)
}

fn label_id(kind: &str, name: &str) -> String {
    let hash = format!("{:x}", Sha256::digest(name.as_bytes()));
    format!("{kind}-{}", &hash[..32])
}

impl Experiment {
    fn membership(&self) -> Result<Value> {
        let mut session = View::default_session()?;
        if let Some(selector) = &self.session {
            let selector = label(selector)?;
            if let Some(prior) = View::find_session(selector)? {
                session["id"] = prior["id"].clone();
                session["title"] = prior["title"].clone();
                if let Some(count) = prior.get("planned_trials") {
                    session["planned_trials"] = count.clone();
                }
            } else if selector != session["id"] && selector != session["title"] {
                // Stable across concurrent first launches, including offline launches.
                ensure!(
                    !selector
                        .strip_prefix("session-")
                        .is_some_and(|s| s.len() == 32 && s.bytes().all(|c| c.is_ascii_hexdigit())),
                    "unknown session ID. Use the original local spool or a new title"
                );
                session["id"] = json!(label_id("session", selector));
                session["title"] = json!(selector);
            }
            if let Ok(assigned) = env::var("A2_SESSION") {
                ensure!(
                    assigned == session["id"],
                    "--session conflicts with A2_SESSION"
                );
            }
        }
        if let Some(name) = &self.name {
            let name = label(name)?;
            session["group_id"] = json!(label_id("group", name));
            session["group_title"] = json!(name);
        }
        Ok(session)
    }
}

#[derive(Deserialize, Serialize)]
struct Totals {
    budget_s: u64,
    wall_ms: f64,
    flips: u64,
    gpu_flips: u64,
    lifts: u64,
    attempts: [u64; 3],
    histogram: [u64; 32],
    #[serde(default)]
    rules: Option<metrics::RuleTotals>,
}

#[derive(Deserialize, Serialize)]
struct Checkpoint {
    id: String,
    work_id: String,
    name: String,
    session: Value,
    visualis: bool,
    model: Vec<wide::Term>,
    lower: usize,
    totals: Totals,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    frontier: Option<frontier::Snapshot>,
}

pub struct History {
    pub name: String,
    pub completed: Option<Value>,
    dir: PathBuf,
    work_id: String,
    session: Value,
    parent: Option<Checkpoint>,
}

fn check_bounds(t: &wide::Tensor, meta: &Value, saved: &Checkpoint) -> Result<()> {
    ensure!(
        saved.model.len() <= t.bits.len(),
        "oversized checkpoint model"
    );
    validate_witness(t, meta, &saved.model).context("invalid checkpoint decomposition")?;
    let lower = saved.lower;
    ensure!(lower <= saved.model.len(), "inconsistent checkpoint bounds");
    // Rebuild each possible source of a root lower bound independently.
    if lower > t.ranks().into_iter().max().unwrap() {
        let checked = if let Some(t) = t.narrow() {
            t.dims.iter().enumerate().any(|(axis, &n)| {
                n <= 10
                    && sudriter_cert::verify(
                        &t,
                        lower - 1,
                        &Step::Dual(axis as u8, (1..1 << n).map(|h| (h, 1)).collect()),
                    )
                    .is_ok()
            }) || rules::packing::recheck(&t, lower)
        } else {
            (0..3).any(|axis| {
                rules::capacity::Capacity::projected(t, axis)
                    .is_some_and(|(_, p)| wide::verify(t, lower - 1, &p).is_ok())
            })
        };
        ensure!(checked, "invalid checkpoint lower bound");
    }
    Ok(())
}

impl History {
    fn latest(&self, session: Option<&str>) -> PathBuf {
        self.dir.join(format!(
            "latest-{}-{}",
            session.unwrap_or_default(),
            self.work_id
        ))
    }

    pub fn open(
        t: &wide::Tensor,
        meta: &Value,
        cap: Option<usize>,
        experiment: &Experiment,
        fallback: &str,
    ) -> Result<Self> {
        // Tensor serialization includes the field, shape and all coefficients.
        // None identifies rank, Some(r) identifies solve with exactly cap r.
        let key = Sha256::digest(serde_json::to_vec(&("sudriter-v1", t, cap))?);
        let name = label(experiment.name.as_deref().unwrap_or(fallback))?;
        let mut history = Self {
            name: name.to_owned(),
            completed: None,
            dir: env::var_os("SUDRITER_STATE_DIR")
                .map_or_else(|| ".sudriter".into(), PathBuf::from),
            work_id: format!("{key:x}"),
            session: experiment.membership()?,
            parent: None,
        };
        let Some(request) = &experiment.resume else {
            return Ok(history);
        };
        let scoped = experiment.session.is_some() || env::var_os("A2_SESSION").is_some();
        let session = if scoped {
            history.session["id"].as_str()
        } else {
            None
        };
        let id = match request {
            Some(id) => id.clone(),
            None => match fs::read_to_string(history.latest(session)) {
                Ok(id) => id,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => bail!(
                    "No unfinished search or saved result for this tensor, command, cap and session in {}. Older completed runs have no checkpoint. Start the first run without --resume only if you want a new search.",
                    history.dir.display()
                ),
                Err(e) => return Err(e).context("cannot read the local search index"),
            },
        };
        ensure!(
            id.len() == 32 && id.bytes().all(|b| b.is_ascii_hexdigit()),
            "expected the full Sudriter checkpoint ID"
        );
        let marker = history.dir.join(format!("{id}.resolved"));
        let path = history.dir.join(format!("{id}.json"));
        if marker.try_exists()? && (request.is_none() || !path.try_exists()?) {
            // A receipt is only a UI hint. Never import it as a proof or a bound.
            let data = fs::read(marker)?;
            if let Ok(receipt) = serde_json::from_slice::<Value>(&data) {
                ensure!(
                    receipt["work_id"] == history.work_id
                        && receipt["experiment_id"] == id
                        && session.is_none_or(|s| receipt["session_id"] == s),
                    "saved result does not match the requested search"
                );
                history.completed = Some(receipt);
                return Ok(history);
            }
            bail!(
                "The last matching search has already been resolved. There is nothing to resume."
            );
        }
        let bytes = match fs::read(&path) {
            Ok(data) => data,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => bail!(
                "No local checkpoint for {id} in {}. Only unfinished searches can be resumed.",
                history.dir.display()
            ),
            Err(e) => {
                return Err(e)
                    .with_context(|| format!("cannot read checkpoint {}", path.display()));
            }
        };
        let mut saved: Checkpoint = serde_json::from_slice(&bytes)?;
        ensure!(
            saved.id == id && saved.work_id == history.work_id,
            "checkpoint does not match the tensor, command or cap"
        );
        let prior = saved.session["id"]
            .as_str()
            .context("missing checkpoint session")?;
        ensure!(
            ident(prior) && session.is_none_or(|id| id == prior),
            "cannot change session on resume"
        );
        ensure!(
            experiment.name.is_none() || history.session["group_id"] == saved.session["group_id"],
            "cannot change the experiment group on resume"
        );
        history.session.clone_from(&saved.session);
        history.name = label(&saved.name)?.to_owned();
        let spool = env::var_os("VISUALIS_SPOOL");
        ensure!(
            saved.visualis == spool.is_some(),
            "keep the same VISUALIS_SPOOL setting on resume"
        );
        if let Some(root) = spool {
            let path = PathBuf::from(root)
                .join(&id)
                .join("definitions/00000001.json");
            let def: Value = serde_json::from_slice(
                &fs::read(path).context("missing predecessor definition in VISUALIS_SPOOL")?,
            )?;
            ensure!(
                def["experiment_id"] == id
                    && def["session"] == saved.session
                    && def["run"]["work_id"] == saved.work_id,
                "predecessor definition mismatch"
            );
        }
        check_bounds(t, meta, &saved)?;
        if saved.totals.rules.is_none() && saved.visualis {
            let file = format!("{:x}.json", Sha256::digest(&bytes));
            let installed = env::current_exe()
                .ok()
                .and_then(|exe| Some(exe.parent()?.parent()?.join("share/sudriter/rule-counts")));
            let local = history.dir.join("rule-counts");
            saved.totals.rules = std::iter::once(local).chain(installed).find_map(|dir| {
                let path = dir.join(&file);
                if fs::metadata(&path).ok()?.len() > 16384 {
                    return None;
                }
                metrics::RuleTotals::from_counts(&fs::read(path).ok()?)
            });
            if saved.totals.rules.is_some() {
                eprintln!("Loaded archived rule counts. Timing starts with this run.");
            }
        }
        history.parent = Some(saved);
        Ok(history)
    }

    pub fn annotate(&self, def: &mut Value) {
        def["session"] = self.session.clone();
        def["run"]["work_id"] = json!(self.work_id);
        if let Some(parent) = &self.parent {
            def["continuation"] = json!({"from":parent.id, "elapsed":["wall"]});
            let qualifier = match &parent.totals.rules {
                Some(r) if r.partial_time => Some("timing since upgrade"),
                Some(r) if !r.partial => None,
                _ => Some("partial history"),
            };
            if let Some(note) = qualifier {
                for widget in def["widgets"].as_array_mut().unwrap() {
                    if widget["id"] == "breakdown" || widget["id"] == "cost" {
                        widget["title"] =
                            json!(format!("{} ({note})", widget["title"].as_str().unwrap()));
                    }
                }
            }
        }
    }

    pub fn model(&self) -> Option<&[wide::Term]> {
        self.parent.as_ref().map(|p| p.model.as_slice())
    }

    pub fn restore_frontier(
        &mut self,
        state: &frontier::FrontierState,
        tensor: &wide::Tensor,
        cap: Option<usize>,
    ) -> Result<bool> {
        let Some(parent) = &mut self.parent else {
            return Ok(false);
        };
        // An older checkpoint or a run interrupted during warmup may contain
        // just the verified model and bounds.
        let Some(snapshot) = parent.frontier.take() else {
            return Ok(false);
        };
        let input = tensor
            .narrow()
            .context("frontier does not match the tensor width")?;
        let target = match cap {
            Some(r) => r,
            None => parent
                .model
                .len()
                .checked_sub(1)
                .context("empty model has no lower target")?,
        };
        state
            .restore(snapshot, &input, target)
            .context("invalid checkpoint frontier")?;
        Ok(true)
    }

    pub fn restore(&self, live: &mut Live) -> Result<()> {
        let Some(parent) = &self.parent else {
            return Ok(());
        };
        live.lower = live.lower.max(parent.lower);
        live.upper = Some(parent.model.len());
        let a = Activity::with_walk_salt(u64::from_str_radix(&live.id[..16], 16)?);
        // Accumulate only work counters. Rates and GPU activation are local.
        let prev = &parent.totals;
        if let Some(rules) = &prev.rules {
            live.previous_rules = rules.clone();
        } else {
            live.previous_rules.partial = true;
        }
        live.inherited = live::Flips {
            cpu: prev
                .flips
                .checked_sub(prev.gpu_flips)
                .context("invalid checkpoint flip totals")?,
            gpu: prev.gpu_flips,
        };
        a.lifts.store(prev.lifts, Relaxed);
        for (counter, value) in [&a.full, &a.residuals, &a.quotients]
            .into_iter()
            .zip(prev.attempts)
        {
            counter.store(value, Relaxed);
        }
        for (counter, value) in a.histogram.iter().zip(prev.histogram) {
            counter.store(value, Relaxed);
        }
        live.activity = Arc::new(a);
        eprintln!(
            "Resumed {} at bounds {}..{}",
            parent.id,
            live.lower,
            parent.model.len()
        );
        Ok(())
    }

    pub fn finish(&self, live: &mut Live, budget_s: u64, out: &mut Value) -> Result<()> {
        let a = &live.activity;
        let flips = live.inherited.plus(live.flips());
        let mut totals = Totals {
            budget_s,
            wall_ms: ms(live.started),
            flips: flips.total(),
            gpu_flips: flips.gpu,
            lifts: a.lifts.load(Relaxed),
            attempts: [&a.full, &a.residuals, &a.quotients].map(|x| x.load(Relaxed)),
            histogram: a.histogram.each_ref().map(|x| x.load(Relaxed)),
            rules: Some(live.all_rules()),
        };
        if let Some(parent) = &self.parent {
            let prev = &parent.totals;
            totals.budget_s = totals.budget_s.saturating_add(prev.budget_s);
            totals.wall_ms += prev.wall_ms;
            out["resumed_from"] = json!(parent.id);
        }
        out["experiment_id"] = json!(live.id);
        out["name"] = json!(self.name);
        out["session_id"] = self.session["id"].clone();
        out["cumulative"] = json!(&totals);
        out["cumulative"]["cpu_flips"] = json!(flips.cpu);
        fs::create_dir_all(&self.dir)?;
        if let Some(model) = live.checkpoint.take() {
            let saved = Checkpoint {
                id: live.id.clone(),
                work_id: self.work_id.clone(),
                name: self.name.clone(),
                session: self.session.clone(),
                visualis: live.view.is_some(),
                model,
                lower: live.current_lower(),
                totals,
                frontier: a.frontier.take_snapshot(),
            };
            let path = self.dir.join(format!("{}.json", saved.id));
            atomic(&path, &serde_json::to_vec(&saved)?, false)?;
            eprintln!(
                "Checkpoint {} (continue with --resume {})",
                path.display(),
                saved.id
            );
            out["checkpoint"] = json!(path);
        } else if matches!(out["verdict"].as_str(), Some("EXACT" | "SAT" | "UNSAT")) {
            let receipt = json!({"experiment_id":live.id,"session_id":self.session["id"],
                "work_id":self.work_id,"prior_verdict":out["verdict"],"prior_rank":out["rank"],
                "prior_cap":out["cap"]});
            let marker = self.dir.join(format!("{}.resolved", live.id));
            atomic(&marker, &serde_json::to_vec(&receipt)?, false)?;
        } else {
            return Ok(());
        }
        // Keep older checkpoint IDs valid as explicit branches.
        atomic(
            &self.latest(self.session["id"].as_str()),
            live.id.as_bytes(),
            true,
        )?;
        atomic(&self.latest(None), live.id.as_bytes(), true)?;
        Ok(())
    }
}
