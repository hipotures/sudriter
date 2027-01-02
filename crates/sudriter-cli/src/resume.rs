//! Unfinished searches retain their verified bounds and geometric frontier.
//! A continuation rechecks bounds and graph integrity. The final certificate
//! supplies the proof of any new lower bound.
use super::*;
use serde::{Deserialize, Deserializer, Serialize, de};
use sha2::{Digest, Sha256};
use std::{
    cell::Cell,
    env,
    io::{BufReader, BufWriter, Read, Seek, Write},
    path::Path,
};
use sudriter_telemetry::{ProfileLayout, View, ident};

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

pub(super) const LOWER_CERT_JSON_LIMIT: u64 = 1 << 20;

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct LowerCert {
    pub lower: usize,
    pub sdt_zst_b64: String,
}

const B64_TABLE: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn b64_encode(input: &[u8]) -> String {
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = chunk.get(1).copied().unwrap_or(0) as u32;
        let b2 = chunk.get(2).copied().unwrap_or(0) as u32;
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(B64_TABLE[(n >> 18) as usize & 63] as char);
        out.push(B64_TABLE[(n >> 12) as usize & 63] as char);
        out.push(if chunk.len() > 1 {
            B64_TABLE[(n >> 6) as usize & 63] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            B64_TABLE[n as usize & 63] as char
        } else {
            '='
        });
    }
    out
}

fn b64_decode(input: &str) -> Result<Vec<u8>> {
    let bytes = input.as_bytes();
    ensure!(bytes.len().is_multiple_of(4), "invalid base64 length");
    let val = |b: u8| -> Result<u32> {
        Ok(match b {
            b'A'..=b'Z' => (b - b'A') as u32,
            b'a'..=b'z' => (b - b'a' + 26) as u32,
            b'0'..=b'9' => (b - b'0' + 52) as u32,
            b'+' => 62,
            b'/' => 63,
            _ => bail!("invalid base64 character"),
        })
    };
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for (idx, chunk) in bytes.chunks_exact(4).enumerate() {
        let is_last = idx + 1 == bytes.len() / 4;
        let a = val(chunk[0])?;
        let b = val(chunk[1])?;
        let pad2 = chunk[2] == b'=';
        let pad3 = chunk[3] == b'=';
        ensure!(!pad2 || pad3, "invalid base64 padding");
        ensure!((!pad2 && !pad3) || is_last, "non-terminal base64 padding");
        let c = if pad2 { 0 } else { val(chunk[2])? };
        let d = if pad3 { 0 } else { val(chunk[3])? };
        let n = (a << 18) | (b << 12) | (c << 6) | d;
        out.push((n >> 16) as u8);
        if !pad2 {
            out.push((n >> 8) as u8);
        }
        if !pad3 {
            out.push(n as u8);
        }
    }
    Ok(out)
}

impl LowerCert {
    pub fn from_bytes(lower: usize, bytes: &[u8]) -> Option<Self> {
        let cert = Self {
            lower,
            sdt_zst_b64: b64_encode(bytes),
        };
        serde_json::to_vec(&cert)
            .ok()
            .is_some_and(|raw| raw.len() as u64 <= LOWER_CERT_JSON_LIMIT)
            .then_some(cert)
    }

    pub fn decode_bytes(&self) -> Result<Vec<u8>> {
        b64_decode(&self.sdt_zst_b64).context("invalid checkpoint lower bound")
    }

    pub fn replay(&self, t: &wide::Tensor, lower: usize) -> Result<()> {
        ensure!(
            lower > 0 && self.lower == lower,
            "invalid checkpoint lower bound"
        );
        let bytes = self.decode_bytes()?;
        sudriter_cert::verify_input(t, lower - 1, &bytes)
            .context("invalid checkpoint lower bound")?;
        Ok(())
    }
}

#[derive(Deserialize, Serialize)]
struct Checkpoint {
    id: String,
    work_id: String,
    name: String,
    session: Value,
    visualis: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    analysis: Option<Value>,
    model: Vec<wide::Term>,
    lower: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    shared_bound: Option<shared_products::Bound>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lower_cert: Option<LowerCert>,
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
                } else if key == "shared_bound" {
                    if bytes > shared_products::JSON_LIMIT + BUFFER as u64 {
                        return Err(de::Error::custom("oversized shared products proof"));
                    }
                } else if key == "lower_cert" {
                    if bytes > LOWER_CERT_JSON_LIMIT + BUFFER as u64 {
                        return Err(de::Error::custom("oversized lower bound proof"));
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
    // Coalesce small compressed blocks into sequential writes at checkpoint time.
    let mut writer = BufWriter::with_capacity(4 << 20, fs::File::create_new(&tmp)?);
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

pub struct History {
    pub name: String,
    pub completed: Option<Value>,
    dir: PathBuf,
    work_id: String,
    session: Value,
    parent: Option<Checkpoint>,
    analysis: Option<analysis::Export>,
    visualis_parent: Option<String>,
    pub profile_layout: ProfileLayout,
}

fn check_bounds(t: &wide::Tensor, meta: &Value, saved: &Checkpoint) -> Result<()> {
    ensure!(
        saved.model.len() <= t.bits.len(),
        "oversized checkpoint model"
    );
    validate_witness(t, meta, &saved.model).context("invalid checkpoint decomposition")?;
    let lower = saved.lower;
    ensure!(lower <= saved.model.len(), "inconsistent checkpoint bounds");
    if let Some(cert) = &saved.lower_cert {
        return cert.replay(t, lower);
    }
    if let Some(bound) = &saved.shared_bound {
        return bound.replay(t, lower);
    }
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

fn predecessor(root: &Path, id: &str, saved: &Checkpoint) -> Result<Value> {
    ensure!(ident(id), "invalid Visualis predecessor ID");
    let path = root.join(id).join("definitions/00000001.json");
    let def: Value = serde_json::from_slice(
        &small_file(&path, 4 << 20).context("missing predecessor definition in VISUALIS_SPOOL")?,
    )?;
    ensure!(
        def["experiment_id"] == id
            && def["session"] == saved.session
            && def["run"]["work_id"] == saved.work_id,
        "predecessor definition mismatch"
    );
    Ok(def)
}

fn inherited_profile(root: &Path, mut def: Value, saved: &Checkpoint) -> ProfileLayout {
    // Look past runs without analysis. Earlier spool entries can have
    // expired, and optional historical data must not prevent a resume.
    let mut seen = std::collections::HashSet::new();
    loop {
        if let Some(layout) = ProfileLayout::from_definition(&def) {
            return layout;
        }
        let Some(id) = def["continuation"]["from"].as_str() else { break };
        if !seen.insert(id.to_owned()) {
            break;
        }
        let Ok(parent) = predecessor(root, id, saved) else { break };
        def = parent;
    }
    ProfileLayout::default()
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
        let dir = env::var_os("SUDRITER_STATE_DIR")
            .map_or_else(|| ".sudriter".into(), PathBuf::from);
        Self::open_in(dir, t, meta, cap, experiment, fallback, frontier_mib)
    }

    fn open_in(
        dir: PathBuf,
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
            dir,
            work_id: format!("{key:x}"),
            session: experiment.membership()?,
            parent: None,
            analysis: None,
            visualis_parent: None,
            profile_layout: ProfileLayout::default(),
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
            let root = PathBuf::from(root);
            let mut def = predecessor(&root, &id, &saved)?;
            // A recovered dashboard has a fresh Visualis ID. Keep the
            // original ID for all solver state and proof references.
            let alias = history.dir.join("visualis").join(&id);
            if alias.try_exists()? {
                let key = String::from_utf8(small_file(&alias, 81)?)?;
                let key = key.trim();
                let replacement = predecessor(&root, key, &saved)?;
                ensure!(
                    replacement["continuation"] == def["continuation"],
                    "recovered dashboard has a different predecessor"
                );
                history.visualis_parent = Some(key.to_owned());
                def = replacement;
                eprintln!("Continuing recovered Visualis dashboard {key}");
            }
            if !experiment.no_analysis && (experiment.analysis.is_some()
                || experiment.analysis_secs.is_some() || saved.analysis.is_some())
            {
                history.profile_layout = inherited_profile(&root, def, &saved);
            }
        }
        check_bounds(t, meta, &saved)?;
        if let Some(graph) = &mut saved.frontier {
            graph
                .unpack_files(frontier_mib.saturating_mul(1 << 20), &history.dir)
                .context("invalid frontier blocks")?;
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

    pub fn prepare_analysis(
        &mut self,
        t: &wide::Tensor,
        request: &Experiment,
    ) -> Result<(Option<sudriter_search::analysis::Guide>, Option<u64>)> {
        // Only inherit the cadence. A checkpoint never authorizes reading
        // arbitrary file paths, and its export can be moved or removed.
        let inherited = self.parent.as_ref()
            .and_then(|p| p.analysis.as_ref())
            .and_then(|a| a["interval_s"].as_u64())
            .filter(|&s| s <= 31_536_000);
        let interval = request.analysis_secs.or(inherited)
            .or_else(|| request.analysis.as_ref().map(|_| 60));
        let Some(seconds) = interval.filter(|_| !request.no_analysis) else {
            return Ok((None, None));
        };
        let (export, guide) = analysis::Export::prepare(t, request.analysis.as_deref(), seconds)?;
        self.analysis = Some(export);
        Ok((Some(guide), Some(seconds)))
    }

    pub fn annotate(&self, def: &mut Value) {
        def["session"] = self.session.clone();
        def["run"]["work_id"] = json!(self.work_id);
        if let Some(parent) = &self.parent {
            let from = self.visualis_parent.as_deref().unwrap_or(&parent.id);
            def["continuation"] = json!({"from":from, "elapsed":["wall"]});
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
        live.shared_bound = parent.shared_bound.clone();
        live.lower_cert = parent.lower_cert.clone();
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
        let analysis = self.analysis.as_ref().zip(a.analysis.as_ref()).map(|(export, guide)| {
            export.finish(&self.dir, &live.id, &out["verdict"], guide)
        });
        if let Some(summary) = &analysis {
            out["analysis"] = summary.clone();
        }
        if let Some(model) = live.checkpoint.take() {
            let mut saved = Checkpoint {
                id: live.id.clone(),
                work_id: self.work_id.clone(),
                name: self.name.clone(),
                session: self.session.clone(),
                visualis: live.view.is_some(),
                analysis,
                model,
                lower: live.current_lower(),
                shared_bound: live
                    .shared_bound
                    .clone()
                    .filter(|w| w.lower == live.current_lower()),
                lower_cert: live
                    .lower_cert
                    .clone()
                    .filter(|c| c.lower == live.current_lower()),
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
            let mut receipt = json!({"experiment_id":live.id,"session_id":self.session["id"],
                "work_id":self.work_id,"prior_verdict":out["verdict"],"prior_rank":out["rank"],
                "prior_cap":out["cap"]});
            if let Some(summary) = analysis {
                receipt["analysis"] = summary;
            }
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
            analysis: None,
            model: vec![[u128::MAX; 3]; 1024],
            shared_bound: None,
            lower_cert: None,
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

    #[test]
    fn checkpoint_backward_compat_and_lower_cert_round_trip() -> Result<()> {
        let t = sudriter_core::generate::mm(2, 3, 5)?;
        let wide_t = wide::Tensor {
            dims: t.dims,
            bits: t.bits.iter().map(|&x| x as u128).collect(),
        };
        let b = Budget::new(500_000, Duration::from_secs(5));
        let (lower, step) = rules::probe_root_lower(&t, 15, 29, &b)
            .context("expected probe_root_lower bound on MM 2x3x5")?;
        assert!(lower >= 22);
        let (bytes, _) = sudriter_cert::encode_input(&wide_t, lower - 1, &step)?;
        let cert = LowerCert::from_bytes(lower, &bytes).context("cert fits JSON limit")?;

        let saved = Checkpoint {
            id: "0123456789abcdef0123456789abcdef".into(),
            work_id: "work".into(),
            name: "test".into(),
            session: json!({"id":"session"}),
            visualis: false,
            analysis: None,
            model: wide_t.terms(),
            lower,
            shared_bound: None,
            lower_cert: Some(cert.clone()),
            totals: Totals {
                budget_s: 1,
                wall_ms: 1.0,
                flips: 0,
                gpu_flips: 0,
                lifts: 0,
                attempts: [0; 3],
                histogram: [0; 32],
                rules: None,
            },
            frontier: None,
        };
        // Round-trip with lower_cert and zero-trust replay check.
        let encoded = serde_json::to_vec(&saved)?;
        let decoded: Checkpoint = serde_json::from_slice(&encoded)?;
        assert_eq!(decoded.lower_cert.as_ref(), Some(&cert));
        check_bounds(&wide_t, &json!({}), &decoded)?;

        // Mismatched lower or tampered bytes must be rejected.
        let mut wrong_lower = decoded;
        wrong_lower.lower = lower + 1;
        assert!(check_bounds(&wide_t, &json!({}), &wrong_lower).is_err());
        let mut bad_bytes = bytes;
        let last = bad_bytes.len() - 1;
        bad_bytes[last] ^= 1;
        let bad_cert = LowerCert::from_bytes(lower, &bad_bytes).unwrap();
        assert!(bad_cert.replay(&wide_t, lower).is_err());

        // Legacy checkpoint JSON without lower_cert (and with or without shared_bound) still loads.
        let mut legacy = serde_json::to_value(&saved)?;
        legacy.as_object_mut().unwrap().remove("lower_cert");
        legacy["lower"] = json!(15);
        let legacy_decoded: Checkpoint = serde_json::from_value(legacy)?;
        assert!(legacy_decoded.lower_cert.is_none());
        check_bounds(&wide_t, &json!({}), &legacy_decoded)?;
        Ok(())
    }

    fn mm225_rank18_witness() -> Vec<wide::Term> {
        let a = |i: usize, j: usize| 1u128 << (i * 2 + j);
        let b = |j: usize, k: usize| 1u128 << (j * 5 + k);
        let c = |i: usize, k: usize| 1u128 << (i * 5 + k);
        let mut terms = Vec::with_capacity(18);
        // Strassen(2,2,2) on output columns (c0, c1) for (0,1) and (2,3).
        for (c0, c1) in [(0, 1), (2, 3)] {
            terms.extend([
                [a(0, 0) ^ a(1, 1), b(0, c0) ^ b(1, c1), c(0, c0) ^ c(1, c1)],
                [a(1, 0) ^ a(1, 1), b(0, c0), c(1, c0) ^ c(1, c1)],
                [a(0, 0), b(0, c1) ^ b(1, c1), c(0, c1) ^ c(1, c1)],
                [a(1, 1), b(1, c0) ^ b(0, c0), c(0, c0) ^ c(1, c0)],
                [a(0, 0) ^ a(0, 1), b(1, c1), c(0, c0) ^ c(0, c1)],
                [a(1, 0) ^ a(0, 0), b(0, c0) ^ b(0, c1), c(1, c1)],
                [a(0, 1) ^ a(1, 1), b(1, c0) ^ b(1, c1), c(0, c0)],
            ]);
        }
        // Remaining column 4 (4 terms).
        terms.extend([
            [a(0, 0), b(0, 4), c(0, 4)],
            [a(0, 1), b(1, 4), c(0, 4)],
            [a(1, 0), b(0, 4), c(1, 4)],
            [a(1, 1), b(1, 4), c(1, 4)],
        ]);
        terms
    }

    fn make_open_snapshot(t: &TensorF2, cap: usize) -> Result<frontier::Snapshot> {
        struct NoopExchange;
        impl frontier::Exchange for NoopExchange {
            fn decide(&self, _answer: RuleOutcome) -> Result<()> {
                Ok(())
            }
            fn enabled(&self) -> bool {
                false
            }
            fn observe(&self, _start: Instant, _end: Instant, _nodes: u64, _rules: u64) {}
            fn send(&self, _id: usize, _t: &TensorF2, _cap: usize, _seed: Vec<Term>) -> bool {
                false
            }
            fn receive(&self) -> Option<frontier::Incoming> {
                None
            }
            fn exclude(&self, _masks: [Vec<u32>; 3]) {}
            fn lift(&self, _residual: usize) {}
        }
        let state = frontier::FrontierState::default();
        state.configure(64);
        let b = Budget::new(0, Duration::ZERO);
        b.interrupted.store(true, Relaxed);
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build()?;
        state.run(t, cap, &b, &pool, &NoopExchange, None)?;
        state
            .take_snapshot()
            .context("expected open root snapshot from interrupted frontier run")
    }

    fn make_problem_for_resume(
        dir: &Path,
        t: &TensorF2,
        cap: Option<usize>,
        model: Vec<wide::Term>,
        lower: usize,
        lower_cert: Option<LowerCert>,
        frontier_cap: usize,
    ) -> Result<(Problem, History, PathBuf)> {
        let wide_t = wide::Tensor {
            dims: t.dims,
            bits: t.bits.iter().map(|&x| x as u128).collect(),
        };
        let meta = json!({});
        let id = sudriter_telemetry::uid()?;
        let key = Sha256::digest(serde_json::to_vec(&("sudriter-v1", &wide_t, cap))?);
        let work_id = format!("{key:x}");
        let session = View::default_session()?;
        let mut saved = Checkpoint {
            id: id.clone(),
            work_id,
            name: "resume-exact-test".into(),
            session,
            visualis: false,
            analysis: None,
            model,
            lower,
            shared_bound: None,
            lower_cert,
            totals: Totals {
                budget_s: 1,
                wall_ms: 1.0,
                flips: 0,
                gpu_flips: 0,
                lifts: 0,
                attempts: [0; 3],
                histogram: [0; 32],
                rules: None,
            },
            frontier: Some(make_open_snapshot(t, frontier_cap)?),
        };
        save_checkpoint(&dir.join(format!("{id}.json")), &mut saved)?;
        let req = Experiment {
            analysis: None,
            analysis_secs: None,
            no_analysis: false,
            revalidate_secs: 0,
            orbit_propagate: None,
            name: None,
            session: None,
            resume: Some(Some(id.clone())),
        };
        let mut history = History::open_in(dir.to_path_buf(), &wide_t, &meta, cap, &req, "test", 64)?;
        let frontier = frontier::FrontierState::default();
        frontier.configure(64);
        assert!(history.restore_frontier(&frontier, &wide_t, cap)?);
        let cert_path = dir.join(format!("{id}.cert.sdt.zst"));
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build()?;
        let opt = Options {
            tensor: dir.join("tensor.json"),
            threads: 2,
            gpu: Device::Off,
            no_flips: true,
            device: 0,
            pin: Pin::Off,
            time_limit: 30,
            nodes: 500_000,
            frontier_mib: 64,
            cert: Some(cert_path.clone()),
            max_cert_bytes: sudriter_cert::MAX_BYTES,
            min_emit_mbps: 0.0,
            max_emit_mbps: 0.0,
            witness: None,
            seed: None,
            debug: None,
            plateau_secs: 0,
        };
        let backend: Box<dyn ConstructiveBackend> = Box::new(Disabled);
        let mut live = Live::new(
            &wide_t,
            "raw".into(),
            2,
            live::Display {
                title: "resume-exact-test",
                problem: "test".into(),
                cap,
                revalidate_secs: 0,
                orbit_propagate: false,
                analysis_secs: None,
            },
            30,
            Some(&history),
            backend.as_ref(),
        )?;
        Arc::get_mut(&mut live.activity).unwrap().frontier = frontier;
        let problem = Problem {
            t: wide_t,
            meta,
            opt,
            backend,
            walk_workers: 0,
            pool,
            cpus: Arc::new(Vec::new()),
            live: Mutex::new(live),
            control: Control::install()?,
            until: Instant::now() + Duration::from_secs(30),
        };
        Ok((problem, history, cert_path))
    }

    #[test]
    fn resumed_rank_closes_exact_when_probe_lower_meets_upper() -> Result<()> {
        let dir = env::temp_dir().join(format!("sudriter-resume-exact-{}", sudriter_telemetry::uid()?));
        fs::create_dir_all(&dir)?;
        let result = (|| -> Result<()> {
            let t = sudriter_core::generate::mm(2, 2, 5)?;
            let wide_t = wide::Tensor {
                dims: t.dims,
                bits: t.bits.iter().map(|&x| x as u128).collect(),
            };
            let model = mm225_rank18_witness();
            assert_eq!(model.len(), 18);
            assert!(check_entries(&wide_t, &model));

            let (problem, history, cert_path) =
                make_problem_for_resume(&dir, &t, None, model, 10, None, 17)?;
            let before = problem.lock().activity.frontier.metrics();
            assert!(before.restored > 0);
            let mut out = problem.run(None, 0, history.model())?;
            assert_eq!(out["verdict"], "EXACT");
            assert_eq!(out["cap"], 17);
            assert_eq!(out["rank"], 18);
            assert_eq!(out["upper"], 18);
            assert_eq!(out["lower"], 18);
            assert_eq!(
                out["upper"].as_u64().unwrap() - out["lower"].as_u64().unwrap(),
                0
            );
            assert_eq!(out["frontier"]["expanded"], before.expanded);
            let cert_bytes = fs::read(&cert_path)?;
            sudriter_cert::verify_input(&wide_t, 17, &cert_bytes)?;

            history.finish(&mut problem.lock(), 30, &mut out)?;
            let req = Experiment {
                analysis: None,
                analysis_secs: None,
                no_analysis: false,
                revalidate_secs: 0,
                orbit_propagate: None,
                name: None,
                session: None,
                resume: Some(Some(out["experiment_id"].as_str().unwrap().into())),
            };
            let reopened = History::open_in(dir.clone(), &wide_t, &json!({}), None, &req, "test", 64)?;
            assert!(reopened.completed.is_some());
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        result
    }

    #[test]
    fn resumed_rank_closes_exact_when_lower_cert_already_equals_upper() -> Result<()> {
        let dir = env::temp_dir().join(format!("sudriter-resume-cert-{}", sudriter_telemetry::uid()?));
        fs::create_dir_all(&dir)?;
        let result = (|| -> Result<()> {
            let t = sudriter_core::generate::mm(2, 2, 5)?;
            let wide_t = wide::Tensor {
                dims: t.dims,
                bits: t.bits.iter().map(|&x| x as u128).collect(),
            };
            let model = mm225_rank18_witness();
            assert!(check_entries(&wide_t, &model));
            let b = Budget::new(500_000, Duration::from_secs(5));
            let (lb, step) = rules::probe_root_lower(&t, 10, 17, &b)
                .context("expected exact root lower bound on MM 2x2x5")?;
            assert_eq!(lb, 18);
            let (bytes, _) = sudriter_cert::encode_input(&wide_t, 17, &step)?;
            let cert = LowerCert::from_bytes(18, &bytes).context("cert fits JSON limit")?;

            let (problem, history, cert_path) =
                make_problem_for_resume(&dir, &t, None, model, 18, Some(cert), 17)?;
            let before = problem.lock().activity.frontier.metrics();
            assert!(before.restored > 0);
            let out = problem.run(None, 0, history.model())?;
            assert_eq!(out["verdict"], "EXACT");
            assert_eq!(out["cap"], 17);
            assert_eq!(out["rank"], 18);
            assert_eq!(out["upper"], 18);
            assert_eq!(out["lower"], 18);
            assert_eq!(out["frontier"]["expanded"], before.expanded);
            let cert_bytes = fs::read(&cert_path)?;
            sudriter_cert::verify_input(&wide_t, 17, &cert_bytes)?;
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        result
    }

    #[test]
    fn resumed_solve_closes_unsat_when_probe_lower_refutes_cap() -> Result<()> {
        let dir = env::temp_dir().join(format!("sudriter-resume-unsat-{}", sudriter_telemetry::uid()?));
        fs::create_dir_all(&dir)?;
        let result = (|| -> Result<()> {
            let t = sudriter_core::generate::mm(2, 3, 5)?;
            let wide_t = wide::Tensor {
                dims: t.dims,
                bits: t.bits.iter().map(|&x| x as u128).collect(),
            };
            let (problem, history, cert_path) =
                make_problem_for_resume(&dir, &t, Some(24), wide_t.terms(), 15, None, 24)?;
            let before = problem.lock().activity.frontier.metrics();
            assert!(before.restored > 0);
            let out = problem.run(Some(24), 0, history.model())?;
            assert_eq!(out["verdict"], "UNSAT");
            assert_eq!(out["cap"], 24);
            assert_eq!(out["lower"], 25);
            assert_eq!(out["rule"], "SimultaneousLifts");
            assert_eq!(out["frontier"]["expanded"], before.expanded);
            let cert_bytes = fs::read(&cert_path)?;
            sudriter_cert::verify_input(&wide_t, 24, &cert_bytes)?;
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        result
    }
}
