//! Local Visualis v1 producer. All network and delivery state belongs to the source.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    time::Instant,
};
pub fn uid() -> Result<String> {
    let mut b = [0; 16];
    fs::File::open("/dev/urandom")?.read_exact(&mut b)?;
    Ok(format!("{:032x}", u128::from_le_bytes(b)))
}
fn now() -> String {
    chrono::Utc::now().to_rfc3339_opts(chrono::SecondsFormat::Nanos, true)
}
pub fn atomic(dst: &Path, data: &[u8], replace: bool) -> Result<()> {
    let dir = dst
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = dir.join(format!(".{}.tmp", uid()?));
    let mut f = fs::File::create_new(&tmp)?;
    f.write_all(data)?;
    f.sync_all()?;
    drop(f);
    if replace {
        fs::rename(tmp, dst)?
    } else {
        #[cfg(target_os = "linux")]
        {
            use std::{ffi::CString, os::unix::ffi::OsStrExt};
            let a = CString::new(tmp.as_os_str().as_bytes())?;
            let b = CString::new(dst.as_os_str().as_bytes())?;
            // SAFETY: both paths are NUL-terminated, with lifetime covering this call.
            if unsafe {
                libc::renameat2(
                    libc::AT_FDCWD,
                    a.as_ptr(),
                    libc::AT_FDCWD,
                    b.as_ptr(),
                    libc::RENAME_NOREPLACE,
                )
            } != 0
            {
                return Err(std::io::Error::last_os_error().into());
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            fs::hard_link(&tmp, dst)?;
            fs::remove_file(tmp)?
        }
    }
    fs::File::open(dir)?.sync_all()?;
    Ok(())
}
pub struct View {
    pub dir: PathBuf,
    pub id: String,
    pub epoch: Instant,
    sequence: std::sync::atomic::AtomicU64,
}
pub fn ident(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= 80
        && id
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"-_".contains(&c))
}
impl View {
    pub fn default_session() -> Result<Value> {
        let id = env::var("A2_SESSION").unwrap_or_else(|_| "sudriter-development".into());
        ensure!(ident(&id), "invalid session ID");
        Ok(
            json!({"id":id,"title":"Sudriter","group_id":"free-rank","group_title":"Binary tensor rank"}),
        )
    }

    /// Resolve an explicit selector against the local spool without contacting the server.
    pub fn find_session(selector: &str) -> Result<Option<Value>> {
        let Some(root) = env::var_os("VISUALIS_SPOOL")
            .map(PathBuf::from)
            .filter(|p| p.exists())
        else {
            return Ok(None);
        };
        let mut matched = std::collections::BTreeMap::new();
        for dir in fs::read_dir(root)? {
            let dir = dir?;
            if !dir.file_type()?.is_dir() {
                continue;
            }
            let path = dir.path().join("definitions/00000001.json");
            let Some(def) = fs::read(path)
                .ok()
                .and_then(|b| serde_json::from_slice::<Value>(&b).ok())
            else {
                continue;
            };
            let prior = &def["session"];
            let Some(id) = prior["id"].as_str().filter(|id| ident(id)) else {
                continue;
            };
            if id == selector {
                return Ok(Some(prior.clone()));
            }
            if prior["title"] == selector {
                matched.insert(id.to_owned(), prior.clone());
            }
        }
        ensure!(
            matched.len() <= 1,
            "ambiguous session title. Use --session with one of these IDs: {}",
            matched.keys().cloned().collect::<Vec<_>>().join(", ")
        );
        Ok(matched.into_values().next())
    }

    pub fn open(title: &str, mut desc: Value) -> Result<Self> {
        let id = uid()?;
        if desc.get("session").is_none() {
            desc["session"] = Self::default_session()?;
        }
        let root = env::var_os("VISUALIS_SPOOL").context("configure VISUALIS_SPOOL")?;
        let dir = PathBuf::from(root).join(&id);
        for d in ["definitions", "pending"] {
            fs::create_dir_all(dir.join(d))?
        }
        if let Ok(run) = env::var("A2_RUN_ID") {
            ensure!(ident(&run), "bad run id");
            fs::create_dir_all(".a2")?;
            atomic(
                Path::new(".a2/visualis-experiment"),
                format!("{run} {id}\n").as_bytes(),
                true,
            )?;
        }
        let rev = env::var("SUDRITER_REV").unwrap_or_else(|_| env!("CARGO_PKG_VERSION").to_owned());
        desc["protocol_version"] = json!(1);
        desc["experiment_id"] = json!(id);
        desc["version"] = json!(1);
        desc["title"] = json!(format!("{title} · {rev} · {}", &id[..6]));
        let v = Self {
            dir,
            id,
            epoch: Instant::now(),
            sequence: Default::default(),
        };
        v.put("definitions/00000001.json", &desc)?;
        eprintln!("Visualis {}", v.dir.display());
        Ok(v)
    }
    fn put(&self, file: &str, v: &Value) -> Result<()> {
        let data = serde_json::to_vec(v)?;
        ensure!(data.len() < 1 << 20, "Visualis file too large");
        atomic(&self.dir.join(file), &data, false)
    }
    pub fn sample(&self, status: &str, datasets: Value) -> Result<()> {
        // The archive sorts events sharing a millisecond by measurement ID.
        let sequence = self
            .sequence
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mid = format!("{sequence:016x}-{}", uid()?);
        self.put(&format!("pending/{mid}.json"),&json!({"protocol_version":1,"experiment_id":self.id,"measurement_id":mid,"definition_version":1,"observed_at":now(),"status":status,"datasets":datasets}))
    }
    pub fn gate(title: &str) -> Result<Self> {
        let mut session = Self::default_session()?;
        if env::var_os("A2_SESSION").is_none() {
            session["id"] = json!("sudriter-tests");
            session["title"] = json!("Sudriter tests");
        }
        session["group_id"] = json!("checks");
        session["group_title"] = json!("Build and verification");
        Self::open(
            &format!("Test · {title}"),
            json!({
                "session": session,
                "description":"Software check. Status and wall time refer to the check itself. Tensor ranks and targets belong to the solver runs.",
                "datasets":[{"id":"gate","mode":"append","dimensions":[
                    {"id":"time","type":"time","domain":"temporal"},
                    {"id":"status","type":"string"},
                    {"id":"wall","type":"number","unit":"s","precision":4}
                ]}],
                "widgets":[
                    {"id":"status","title":"Result","kind":"kpi","datasets":["gate"],"field":"status","reduce":"last"},
                    {"id":"elapsed","title":"Elapsed seconds","kind":"kpi","datasets":["gate"],"field":"wall","reduce":"last"}
                ],
                "layout":[{"title":"Build and verification","panels":[
                    {"title":"Checks","columns":2,"widgets":["status","elapsed"]}
                ]}]
            }),
        )
    }
    pub fn event(&self, status: &str) -> Result<()> {
        self.sample(status,json!({"gate":[{"time":now(),"status":status,"wall":self.epoch.elapsed().as_secs_f64()}]}))
    }
}

mod dashboard;
pub use dashboard::*;
pub fn timestamp() -> String {
    now()
}
pub struct Control {
    pub interrupted: std::sync::Arc<std::sync::atomic::AtomicBool>,
    pub paused: std::sync::Arc<std::sync::atomic::AtomicBool>,
    registrations: Vec<signal_hook::SigId>,
    pub dir: Option<PathBuf>,
}
impl Drop for Control {
    fn drop(&mut self) {
        for id in self.registrations.drain(..) {
            signal_hook::low_level::unregister(id);
        }
    }
}
impl Control {
    pub fn install() -> Result<Self> {
        let dir = env::var_os("A2_RUN_ID").map(|_| PathBuf::from(".a2"));
        let interrupted = std::sync::Arc::default();
        let mut registrations = vec![];
        for sig in [signal_hook::consts::SIGINT, signal_hook::consts::SIGTERM] {
            registrations.push(signal_hook::flag::register(
                sig,
                std::sync::Arc::clone(&interrupted),
            )?);
        }
        if let Some(d) = &dir {
            fs::create_dir_all(d)?
        }
        Ok(Self {
            interrupted,
            registrations,
            dir,
            paused: Default::default(),
        })
    }
    /// Check only control markers between publications.
    pub fn check_markers(&self) -> Result<()> {
        use std::sync::atomic::Ordering::Relaxed;
        if let Some(d) = &self.dir {
            if d.join("stop").exists() {
                self.interrupted.store(true, Relaxed)
            }
            let pause = d.join("pause").exists() && !self.interrupted.load(Relaxed);
            self.paused.store(pause, Relaxed);
            let ack = d.join("paused");
            if pause && !ack.exists() {
                atomic(&ack, b"paused\n", true)?;
            } else if !pause && ack.exists() {
                fs::remove_file(ack)?;
            }
        }
        Ok(())
    }
    pub fn tick(&self, snapshot: &Value) -> Result<()> {
        self.check_markers()?;
        if let Some(d) = &self.dir {
            let data = serde_json::to_vec(snapshot)?;
            atomic(&d.join("progress.json"), &data, true)?;
            let path = env::var_os("A2_HEARTBEAT")
                .map(PathBuf::from)
                .unwrap_or_else(|| d.join("heartbeat"));
            atomic(&path, &data, true)?;
        }
        Ok(())
    }
    pub fn finish(&self, snapshot: &Value) -> Result<bool> {
        self.tick(snapshot)?;
        let stopped = self.interrupted.load(std::sync::atomic::Ordering::Relaxed);
        if stopped && let Some(d) = &self.dir {
            atomic(
                &d.join("checkpoint.json"),
                &serde_json::to_vec(snapshot)?,
                true,
            )?;
            if d.join("stop").exists() {
                fs::remove_file(d.join("stop"))?;
            }
        }
        Ok(stopped)
    }
}
