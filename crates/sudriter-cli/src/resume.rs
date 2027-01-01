//! Unfinished searches retain their verified bounds and geometric frontier.
//! A continuation rechecks bounds and graph integrity. The final certificate
//! supplies the proof of any new lower bound.
use super::*;
use serde::{Deserialize, Deserializer, Serialize, de};
use sha2::{Digest, Sha256};
use std::{
    cell::Cell,
    env,
    io::{BufReader, BufWriter, Read, Seek, SeekFrom, Write},
    path::Path,
};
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

fn small_file(path: &Path, max: u64) -> Result<Vec<u8>> {
    let mut bytes = vec![];
    fs::File::open(path)?
        .take(max + 1)
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 <= max, "oversized {}", path.display());
    Ok(bytes)
}

// Before allocating the graph, skip its arrays and check the recorded charge.
// Check the actual graph, counters and payloads after the second pass.
// Keep metadata (especially arbitrary JSON in session) out of the graph budget.
const HEADER_BYTES: u64 = 64 << 10;
const BUFFER: usize = 64 << 10;

struct Progress<'a> {
    input: std::io::Take<&'a mut fs::File>,
    position: &'a Cell<u64>,
    digest: Sha256,
}
impl Read for Progress<'_> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.input.read(buf)?;
        self.position.set(self.position.get() + n as u64);
        self.digest.update(&buf[..n]);
        Ok(n)
    }
}

struct Preview<'a> {
    position: &'a Cell<u64>,
    limit: u64,
    model_bytes: u64,
}
impl<'de> de::Visitor<'de> for Preview<'_> {
    type Value = ();
    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("a checkpoint object")
    }
    fn visit_map<A: de::MapAccess<'de>>(self, mut map: A) -> Result<(), A::Error> {
        #[derive(Deserialize)]
        struct Charge {
            bytes: u64,
        }
        #[derive(Deserialize)]
        struct Graph {
            metrics: Charge,
        }
        let mut metadata = 0;
        while let Some(key) = map.next_key::<String>()? {
            let before = self.position.get();
            if key == "frontier" {
                let graph: Option<Graph> = map.next_value()?;
                let charge = graph.map_or(0, |g| g.metrics.bytes);
                // JSON represents a certificate byte as up to three digits and
                // a separator. Other graph fields have lower expansion ratios.
                if charge > self.limit
                    || self.position.get() - before
                        > charge
                            .saturating_mul(4)
                            .saturating_add(HEADER_BYTES + BUFFER as u64)
                {
                    return Err(de::Error::custom(
                        "saved frontier exceeds --frontier-mib or its declared size",
                    ));
                }
            } else {
                map.next_value::<de::IgnoredAny>()?;
                let bytes = self.position.get() - before;
                if key == "model" {
                    if bytes > self.model_bytes + BUFFER as u64 {
                        return Err(de::Error::custom("oversized checkpoint model"));
                    }
                } else {
                    metadata += bytes;
                    if metadata > HEADER_BYTES + BUFFER as u64 {
                        return Err(de::Error::custom("oversized checkpoint metadata"));
                    }
                }
            }
        }
        Ok(())
    }
}

fn read_checkpoint(mut file: fs::File, terms: usize, mib: usize) -> Result<(Checkpoint, String)> {
    let limit = (mib as u64).saturating_mul(1 << 20);
    // At most three 39-digit u128 masks per model term, plus JSON delimiters.
    let model_bytes = terms as u64 * 122 + 2;
    let meta = file.metadata()?;
    let len = meta.len();
    ensure!(
        meta.is_file()
            && len
                <= limit
                    .saturating_mul(4)
                    .saturating_add(model_bytes + HEADER_BYTES),
        "checkpoint file exceeds --frontier-mib and model allowance"
    );
    let position = Cell::new(0);
    let mut reader = BufReader::with_capacity(
        BUFFER,
        Progress {
            input: (&mut file).take(len),
            position: &position,
            digest: Sha256::new(),
        },
    );
    let mut de = serde_json::Deserializer::from_reader(&mut reader);
    (&mut de).deserialize_map(Preview {
        position: &position,
        limit,
        model_bytes,
    })?;
    de.end()?;
    let digest = format!("{:x}", reader.into_inner().digest.finalize());
    file.rewind()?;
    let saved = serde_json::from_reader(BufReader::with_capacity(BUFFER, file.take(len)))?;
    Ok((saved, digest))
}

// Publish the immutable pack before its manifest. An empty delta needs no
// new pack. Neither publication can replace a file from another branch.
fn publish_file(
    path: &Path,
    write: impl FnOnce(&mut BufWriter<fs::File>) -> Result<()>,
) -> Result<u64> {
    let dir = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = dir.join(format!(".{}.tmp", sudriter_telemetry::uid()?));
    let mut writer = BufWriter::with_capacity(BUFFER, fs::File::create_new(&tmp)?);
    let result = (|| -> Result<u64> {
        write(&mut writer)?;
        writer.flush()?;
        let bytes = writer.get_ref().metadata()?.len();
        if bytes != 0 {
            writer.get_ref().sync_all()?;
            fs::hard_link(&tmp, path)?;
        }
        Ok(bytes)
    })();
    drop(writer);
    let cleanup = fs::remove_file(&tmp);
    let bytes = result?;
    cleanup?;
    fs::File::open(dir)?.sync_all()?;
    Ok(bytes)
}

fn save_checkpoint(path: &Path, saved: &mut Checkpoint) -> Result<u64> {
    let mut bytes = 0;
    if let Some(graph) = saved.frontier.take() {
        bytes = publish_file(&path.with_extension("sdb"), |file| {
            saved.frontier = Some(graph.pack(&saved.id, |block| Ok(file.write_all(block)?))?);
            Ok(())
        })?;
    }
    bytes += publish_file(path, |file| Ok(serde_json::to_writer(file, saved)?))?;
    Ok(bytes)
}

fn load_blocks(dir: &Path, graph: &mut frontier::Snapshot, mib: usize) -> Result<()> {
    let mut current: Option<(String, fs::File)> = None;
    graph.unpack(mib.saturating_mul(1 << 20), |id, offset, size| {
        if current.as_ref().is_none_or(|(name, _)| name != id) {
            let path = dir.join(format!("{id}.sdb"));
            let file = fs::File::open(&path)
                .with_context(|| format!("missing frontier pack {}", path.display()))?;
            ensure!(file.metadata()?.is_file(), "not a regular frontier pack");
            current = Some((id.to_owned(), file));
        }
        let (_, file) = current.as_mut().unwrap();
        file.seek(SeekFrom::Start(offset))?;
        let mut data = vec![0; size];
        file.read_exact(&mut data)?;
        Ok(data)
    })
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
        frontier_mib: usize,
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
            None => match fs::File::open(history.latest(session)) {
                Ok(file) => {
                    let mut id = String::new();
                    file.take(33).read_to_string(&mut id)?;
                    id
                }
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
            let data = small_file(&marker, HEADER_BYTES)?;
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
        let file = match fs::File::open(&path) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => bail!(
                "No local checkpoint for {id} in {}. Only unfinished searches can be resumed.",
                history.dir.display()
            ),
            Err(e) => {
                return Err(e)
                    .with_context(|| format!("cannot read checkpoint {}", path.display()));
            }
        };
        eprintln!(
            "Loading checkpoint {id} (JSON: {} bytes). Frontier proof replay skipped (0 s).",
            file.metadata()?.len()
        );
        let (mut saved, digest) = read_checkpoint(file, t.bits.len(), frontier_mib)?;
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
                &small_file(&path, 4 << 20)
                    .context("missing predecessor definition in VISUALIS_SPOOL")?,
            )?;
            ensure!(
                def["experiment_id"] == id
                    && def["session"] == saved.session
                    && def["run"]["work_id"] == saved.work_id,
                "predecessor definition mismatch"
            );
        }
        check_bounds(t, meta, &saved)?;
        if let Some(graph) = &mut saved.frontier {
            load_blocks(&history.dir, graph, frontier_mib).context("invalid frontier blocks")?;
        }
        if saved.totals.rules.is_none() && saved.visualis {
            let file = format!("{digest}.json");
            let installed = env::current_exe()
                .ok()
                .and_then(|exe| Some(exe.parent()?.parent()?.join("share/sudriter/rule-counts")));
            let local = history.dir.join("rule-counts");
            saved.totals.rules = std::iter::once(local).chain(installed).find_map(|dir| {
                let path = dir.join(&file);
                metrics::RuleTotals::from_counts(&small_file(&path, 16384).ok()?)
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
        eprintln!(
            "Restoring frontier at cap {target} with {} threads",
            rayon::current_num_threads()
        );
        let seed = parent
            .model
            .iter()
            .map(|w| {
                Ok([
                    u32::try_from(w[0])?,
                    u32::try_from(w[1])?,
                    u32::try_from(w[2])?,
                ])
            })
            .collect::<Result<Vec<_>>>()?;
        state
            .restore_with_seed(snapshot, &input, target, Some(&seed))
            .context("invalid checkpoint frontier")?;
        let m = state.metrics();
        eprintln!(
            "Frontier restored (open {}, refuted {}, exclusions {})",
            m.open, m.refuted, m.exclusions
        );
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
            let mut saved = Checkpoint {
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
            let tree = a.frontier.metrics();
            let nodes = tree.open.saturating_add(tree.closed);
            let save_start = Instant::now();
            if nodes > 0 {
                eprintln!("Saving checkpoint {} ({nodes} nodes)...", path.display());
            } else {
                eprintln!("Saving checkpoint {}...", path.display());
            }
            let bytes = save_checkpoint(&path, &mut saved)?;
            eprintln!(
                "Checkpoint {} ({bytes} new bytes, {:.1}s, continue with --resume {})",
                path.display(),
                save_start.elapsed().as_secs_f64(),
                saved.id
            );
            out["checkpoint"] = json!(path);
            out["checkpoint_bytes_written"] = json!(bytes);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resume_rejects_oversize_before_deserializing_the_graph() -> Result<()> {
        let path = env::temp_dir().join(sudriter_telemetry::uid()?);
        let file = fs::File::create_new(&path)?;
        file.set_len(5 << 20)?;
        let failure = || -> Result<String> {
            let err = read_checkpoint(fs::File::open(&path)?, 1, 1)
                .err()
                .context("accepted oversized checkpoint")?;
            Ok(err.to_string())
        };
        assert!(failure()?.contains("checkpoint file exceeds"));
        // The declared graph charge alone must reject this file. A full decode
        // would reach the deliberately invalid node array.
        fs::write(
            &path,
            br#"{"frontier":{"nodes":false,"metrics":{"bytes":1048577}}}"#,
        )?;
        assert!(failure()?.contains("saved frontier exceeds"));
        fs::write(
            &path,
            serde_json::to_vec(&json!({"session":"X".repeat(256 << 10)}))?,
        )?;
        assert!(failure()?.contains("oversized checkpoint metadata"));
        fs::remove_file(path)?;
        Ok(())
    }

    #[test]
    fn streamed_checkpoint_keeps_archive_key_and_never_replaces_state() -> Result<()> {
        let dir = env::temp_dir().join(sudriter_telemetry::uid()?);
        fs::create_dir(&dir)?;
        let path = dir.join("state.json");
        let mut saved = Checkpoint {
            id: "original".into(),
            work_id: "work".into(),
            name: "test".into(),
            session: json!({"id":"session"}),
            visualis: false,
            model: vec![[u128::MAX; 3]; 1024],
            lower: 0,
            totals: Totals {
                budget_s: 1,
                wall_ms: 1.,
                flips: 0,
                gpu_flips: 0,
                lifts: 0,
                attempts: [0; 3],
                histogram: [0; 32],
                rules: None,
            },
            frontier: None,
        };
        let bytes = save_checkpoint(&path, &mut saved)?;
        assert_eq!(bytes, path.metadata()?.len());
        let expected = Sha256::digest(serde_json::to_vec(&saved)?);
        saved.id = "replacement".into();
        assert!(save_checkpoint(&path, &mut saved).is_err());
        assert_eq!(fs::read_dir(&dir)?.count(), 1);
        let (original, digest) = read_checkpoint(fs::File::open(&path)?, 1024, 1)?;
        assert_eq!(digest, format!("{expected:x}"));
        assert_eq!(original.id, "original");
        assert_eq!(original.model, saved.model);
        fs::remove_file(path)?;
        fs::remove_dir(dir)?;
        Ok(())
    }
}
