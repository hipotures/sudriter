//! One local archive per invocation. Sampling never changes the checkpoint,
//! proof, or Visualis protocol. Only the coordinator writes the archive.
use super::*;
use serde::Serialize;
use std::io::BufWriter;

pub(super) struct Output {
    path: PathBuf,
    clock_utc: String,
    clock_ns: u64,
}

#[derive(Serialize)]
struct Archive<'a> {
    format: &'static str,
    experiment_id: &'a str,
    clock_utc: &'a str,
    clock_ns: u64,
    input: &'a wide::Tensor,
    phase: &'a str,
    proof_workers: usize,
    limit_per_rule: usize,
    streams: &'a [debug_samples::Stream],
}

impl Output {
    pub fn start(p: &Problem) -> Option<Self> {
        let path = p.opt.debug.as_ref()?;
        let live = p.lock();
        let path = path
            .clone()
            .unwrap_or_else(|| PathBuf::from(format!("sudriter-debug-{}.json.zst", live.id)));
        let clock_utc = sudriter_telemetry::timestamp();
        let clock_ns = live.started.elapsed().as_nanos() as u64;
        let seed = u64::from_str_radix(&live.id[..16], 16).unwrap_or_default();
        debug_samples::install(&p.pool, live.started, seed);
        eprintln!(
            "Sampling rule inputs in memory. Debug output on exit: {}",
            path.display()
        );
        Some(Self {
            path,
            clock_utc,
            clock_ns,
        })
    }

    fn save(&self, p: &Problem) -> Result<Value> {
        let streams = debug_samples::drain(&p.pool);
        let count = streams.iter().map(|s| s.samples.len()).sum::<usize>();
        let (id, phase) = {
            let live = p.lock();
            (live.id.clone(), live.phase)
        };
        let archive = Archive {
            format: "sudriter-rule-samples-v1",
            experiment_id: &id,
            clock_utc: &self.clock_utc,
            clock_ns: self.clock_ns,
            input: &p.t,
            phase,
            proof_workers: p.pool.current_num_threads(),
            limit_per_rule: debug_samples::PER_RULE,
            streams: &streams,
        };
        let mut writer = BufWriter::new(zstd::Encoder::new(Vec::new(), 1)?);
        serde_json::to_writer(&mut writer, &archive)?;
        let bytes = writer.into_inner().map_err(|e| e.into_error())?.finish()?;
        // A single atomic publication (one file sync and one directory sync)
        // after worker completion, including cooperative interruption.
        atomic(&self.path, &bytes, false)?;
        eprintln!(
            "Saved {count} rule samples ({} bytes) to {}",
            bytes.len(),
            self.path.display()
        );
        Ok(json!({"path":self.path, "samples":count, "bytes":bytes.len()}))
    }

    pub fn finish(self, p: &Problem, result: &mut Result<Value>) {
        // A diagnostic I/O error cannot discard a proof or a checkpoint.
        let info = match self.save(p) {
            Ok(info) => info,
            Err(error) => {
                eprintln!(
                    "Could not save debug samples to {}: {error:#}",
                    self.path.display()
                );
                json!({"error": format!("{error:#}")})
            }
        };
        if let Ok(out) = result
            && out.is_object()
        {
            out["debug"] = info;
        }
    }
}
