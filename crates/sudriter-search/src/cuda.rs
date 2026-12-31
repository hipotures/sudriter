//! Optional CUDA driver for the Rust NVPTX walker. The device sees only
//! term buffers, per-walk counters and a numerical stopping threshold.
use super::{
    Activity, ConstructiveBackend, Job, Random, Request, allowed, check_entries, seed, task,
};
use crate::rng::Rng;
use anyhow::{Context, Result, ensure};
use cudarc::{
    driver::{CudaContext, CudaFunction, CudaSlice, CudaStream, LaunchConfig, PushKernelArg, sys},
    nvrtc::Ptx,
};
use std::{
    sync::{Arc, atomic::Ordering::Relaxed},
    time::Instant,
};
use sudriter_core::{TensorF2, Term};
mod large;

const PTX: &str = include_str!(concat!(env!("OUT_DIR"), "/walk.ptx"));
const WARPS: usize = 4096;
const MAX_WIDTH: usize = 128;
const SLACK: usize = 4;
const RECORD: usize = 4;

pub struct Cuda {
    ctx: Arc<CudaContext>,
    name: String,
    kernels: [CudaFunction; 3],
}

impl Cuda {
    pub fn open(device: usize) -> Result<Self> {
        ensure!(i32::try_from(device).is_ok(), "CUDA ordinal out of range");
        // SAFETY: resolve the system CUDA driver through the normal dynamic
        // loader before cudarc makes its first call to that library.
        ensure!(unsafe { sys::is_culib_present() }, "CUDA driver not found");
        let ctx = CudaContext::new(device).with_context(|| format!("CUDA device {device}"))?;
        ensure!(
            ctx.compute_capability()? >= (7, 0),
            "CUDA requires compute capability 7.0 or later"
        );
        let name = ctx.name()?;
        let module = ctx
            .load_module(Ptx::from_src(PTX))
            .context("loading the Rust flip kernels")?;
        let kernels = [
            module.load_function("walk32")?,
            module.load_function("walk64")?,
            module.load_function("walk128")?,
        ];
        Ok(Self { ctx, name, kernels })
    }
}

// One row per warp, grouped by slot, mode and lane. Zero triples are
// unoccupied slots. No indices depend on values returned by the device.
fn pack(row: &mut [u32], v: &[Term]) {
    row.fill(0);
    for (i, t) in v.iter().enumerate() {
        let p = (i / 32) * 96 + i % 32;
        for k in 0..3 {
            row[p + 32 * k] = t[k];
        }
    }
}

fn unpack(row: &[u32], length: usize) -> Result<Vec<Term>> {
    let mut v = Vec::new();
    let (slots, tail) = row.as_chunks::<96>();
    ensure!(tail.is_empty(), "CUDA returned a truncated warp");
    for slot in slots {
        for lane in 0..32 {
            let t = [slot[lane], slot[32 + lane], slot[64 + lane]];
            if t != [0; 3] {
                ensure!(!t.contains(&0), "CUDA returned a partial triple");
                v.push(t);
            }
        }
    }
    ensure!(length == v.len(), "CUDA rank does not match the live slots");
    Ok(v)
}

struct Population {
    current: CudaSlice<u32>,
    best: CudaSlice<u32>,
    state: CudaSlice<u32>,
    records: Vec<u32>,
    width: usize,
    // Above device capacity, reduce a random part of the sum and restore
    // the complement before considering even a local model.
    complement: Vec<Term>,
}

impl Population {
    fn new(
        stream: &Arc<CudaStream>,
        mut starts: Vec<Vec<Term>>,
        rng: &mut Rng,
        warps: usize,
    ) -> Result<Self> {
        ensure!(
            !starts.is_empty() && warps > 0 && warps <= WARPS && warps.is_multiple_of(4),
            "invalid CUDA population"
        );
        let mut complement = Vec::new();
        let limit = starts.iter().map(Vec::len).min().unwrap() + SLACK;
        let width = limit.next_power_of_two().clamp(32, MAX_WIDTH);
        if limit > MAX_WIDTH {
            starts.sort_by_key(Vec::len);
            starts.truncate(1);
            let start = &mut starts[0];
            let len = start.len();
            for i in 0..MAX_WIDTH - SLACK {
                start.swap(i, i + rng.below(len - i));
            }
            complement = start.split_off(MAX_WIDTH - SLACK);
        } else {
            starts.retain(|v| v.len() <= width);
        }
        let mut records = vec![0; warps * RECORD];
        let mut rows = vec![0; warps * width * 3];
        for (row, record) in rows
            .chunks_exact_mut(width * 3)
            .zip(records.as_chunks_mut::<RECORD>().0)
        {
            // Never correlate the warm start with the per-warp plateau
            // length. Give the shortest two seeds half the population.
            let index = if rng.coin() {
                rng.below(starts.len().min(2))
            } else if starts.len() == 1 {
                0
            } else {
                rng.below(starts.len())
            };
            let v = &mut starts[index];
            for j in 1..v.len() {
                v.swap(j, rng.below(j + 1));
            }
            pack(row, v);
            record[0] = v.len() as u32;
            record[1] = v.len() as u32;
        }
        let current = stream.clone_htod(&rows)?;
        let best = stream.clone_dtod(&current)?;
        let state = stream.clone_htod(&records)?;
        Ok(Self {
            current,
            best,
            state,
            records,
            width,
            complement,
        })
    }

    fn launch(
        &mut self,
        stream: &Arc<CudaStream>,
        gpu: &Cuda,
        steps: u32,
        nonce: u32,
        target: usize,
    ) -> Result<()> {
        let kernel = match self.width {
            32 => &gpu.kernels[0],
            64 => &gpu.kernels[1],
            128 => &gpu.kernels[2],
            _ => unreachable!(),
        };
        let target = target.saturating_sub(self.complement.len()).min(self.width) as u32;
        let warps = self.records.len() / RECORD;
        let shape = LaunchConfig {
            grid_dim: ((warps / 4) as u32, 1, 1),
            block_dim: (128, 1, 1),
            shared_mem_bytes: 0,
        };
        let mut args = stream.launch_builder(kernel);
        args.arg(&mut self.current)
            .arg(&mut self.best)
            .arg(&mut self.state)
            .arg(&steps)
            .arg(&nonce)
            .arg(&target);
        // SAFETY: the three pointers are disjoint, initialized u32 slices of
        // lengths warps * width * 3, warps * width * 3 and warps * RECORD.
        // Each block has exactly four whole warps. The Rust kernel has the
        // same parameter order, row stride and scalar widths. The enclosing
        // stream orders every subsequent access, including deallocation.
        unsafe { args.launch(shape) }?;
        Ok(())
    }

    fn read_best(&self, stream: &Arc<CudaStream>, warp: usize) -> Result<Vec<Term>> {
        let p = warp * self.width * 3;
        let words = stream.clone_dtoh(&self.best.slice(p..p + self.width * 3))?;
        let mut v = unpack(&words, self.records[warp * RECORD + 1] as usize)?;
        v.extend_from_slice(&self.complement);
        Ok(v)
    }
}

fn starts(
    req: &Request<'_>,
    job: &Job,
    tensor: &TensorF2,
    best: &[Term],
    rng: &mut Rng,
) -> Vec<Vec<Term>> {
    let base = match job {
        Job::Full => best.to_vec(),
        Job::Residual(t) => {
            let mut v = best.to_vec();
            v.swap_remove(v.iter().position(|x| x == t).unwrap());
            v
        }
        Job::Quotient(x) => Job::projected(*x, best),
    };
    let mut starts = vec![base, tensor.terms()];
    for i in 0..24 {
        starts.push(seed(tensor, i % 3, &mut Random(rng.next_u64() | 1)));
    }
    // A support conflict affects seeding priority only. It never vetoes
    // a verified positive witness and cannot modify the proof state.
    starts.sort_by_key(|v| {
        (
            matches!(job, Job::Full) && !allowed(v, &req.budget),
            v.len(),
        )
    });
    starts
}

fn consider(
    req: &Request<'_>,
    best: &mut Vec<Term>,
    last: &mut Instant,
    model: Vec<Term>,
) -> Result<()> {
    if model.len() < best.len() {
        ensure!(
            check_entries(req.input, &model),
            "invalid CUDA parent decomposition"
        );
        *best = model;
        *last = Instant::now();
        req.activity.publish(best);
    }
    Ok(())
}

fn record(act: &Activity, records: &[u32], ms: f32) {
    let flips: u64 = records
        .as_chunks::<RECORD>()
        .0
        .iter()
        .map(|row| row[3] as u64)
        .sum();
    act.gpu_flips.fetch_add(flips, Relaxed);
    act.gpu_ns.fetch_add((ms as f64 * 1e6) as u64, Relaxed);
    act.gpu_batches.fetch_add(1, Relaxed);
}

impl ConstructiveBackend for Cuda {
    fn search_wide(&self, req: crate::WideRequest<'_>) -> Result<Vec<sudriter_core::wide::Term>> {
        large::search(self, req)
    }
    fn device(&self) -> Option<&str> {
        Some(&self.name)
    }
    fn search(&self, req: Request<'_>) -> Result<Option<Vec<Term>>> {
        let mut best = req.start();
        if best.len() <= req.target || req.budget.expired() {
            return Ok(Some(best));
        }
        self.ctx.bind_to_thread()?;
        let stream = self.ctx.new_stream()?;
        let before = self
            .ctx
            .new_event(Some(sys::CUevent_flags::CU_EVENT_DEFAULT))?;
        let after = self
            .ctx
            .new_event(Some(sys::CUevent_flags::CU_EVENT_BLOCKING_SYNC))?;
        let mut last = Instant::now();
        let mut rng = Rng::new(
            0x73d7_4e53_257f_2199 ^ req.activity.gpu_batches.load(Relaxed) ^ req.activity.walk_salt,
        );
        let mut epoch = 0;
        let mut steps = 256_u32;
        let mut pending = Vec::<(Job, Vec<Term>)>::new();
        let expired = |last: Instant| {
            req.budget.expired() || (!req.plateau.is_zero() && last.elapsed() >= req.plateau)
        };
        'race: while best.len() > req.target && !expired(last) {
            if (req.activity.best.load(Relaxed) as usize) < best.len()
                && let Some(v) = req.activity.best_model()
            {
                consider(&req, &mut best, &mut last, v)?;
                if best.len() <= req.target {
                    break;
                }
            }
            let (kind, job, target) = task(req.input, epoch, &best, req.target, req.activity);
            epoch += 1;
            let seeds = starts(&req, &kind, &job, &best, &mut rng);
            let mut pop = Population::new(&stream, seeds, &mut rng, WARPS)?;
            // Retain full walks across short launches. Rotate the residual
            // and quotient targets frequently, even on a long plateau.
            let batches = if matches!(kind, Job::Full) { 16 } else { 2 };
            let mut local = usize::MAX;
            for _ in 0..batches {
                if expired(last) {
                    break 'race;
                }
                before.record(&stream)?;
                pop.launch(&stream, self, steps, rng.next_u64() as u32, target)?;
                after.record(&stream)?;
                // Bounded work from the previous quotient runs concurrently
                // with this launch. It has no access to the device buffer.
                for (j, v) in pending.drain(..) {
                    if let Some(model) = j.recover(&req, v) {
                        consider(&req, &mut best, &mut last, model)?;
                        if best.len() <= req.target {
                            break;
                        }
                    }
                }
                let ms = before.elapsed_ms(&after)?;
                stream.memcpy_dtoh(&pop.state, &mut pop.records)?;
                record(req.activity, &pop.records, ms);
                // Aim for a few milliseconds of cancellation latency. Cap
                // growth after a launch where most walks finished early.
                steps =
                    ((steps as f32 * 4.0 / ms.max(0.01)) as u32).clamp(64, (steps * 2).min(8192));
                if best.len() <= req.target || req.budget.stop.load(Relaxed) {
                    break 'race;
                }
                let records = pop.records.as_chunks::<RECORD>().0;
                let (index, row) = records
                    .iter()
                    .enumerate()
                    .min_by_key(|(_, r)| r[1])
                    .unwrap();
                let length = row[1] as usize + pop.complement.len();
                if matches!(kind, Job::Quotient(_)) && length <= target {
                    for (i, _) in records
                        .iter()
                        .enumerate()
                        .filter(|(_, r)| r[1] as usize + pop.complement.len() <= target)
                        .take(8)
                    {
                        let v = pop.read_best(&stream, i)?;
                        ensure!(job.verified(&v), "invalid CUDA quotient candidate");
                        pending.push((kind, v));
                    }
                    break;
                }
                if length < local && !matches!(kind, Job::Quotient(_)) {
                    local = length;
                    let v = pop.read_best(&stream, index)?;
                    ensure!(job.verified(&v), "invalid CUDA walk candidate");
                    if let Some(model) = kind.recover(&req, v) {
                        consider(&req, &mut best, &mut last, model)?;
                        if best.len() <= req.target {
                            break 'race;
                        }
                    }
                }
            }
        }
        Ok(Some(best))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sudriter_core::generate;

    #[test]
    fn soa_roundtrip_and_malformed_records() {
        for width in [32, 64, 128] {
            let terms = (0..width)
                .map(|i| [1 << (i % 32), i as u32 + 1, 1 << (31 - (i % 32))])
                .collect::<Vec<_>>();
            let mut row = vec![0; width * 3];
            pack(&mut row, &terms);
            assert_eq!(unpack(&row, width).unwrap(), terms);
            assert!(unpack(&row, width - 1).is_err());
            assert!(unpack(&row[1..], width - 32).is_err());
            row[0] = 0;
            assert!(unpack(&row, width).is_err());
        }
    }

    #[test]
    #[ignore = "requires a CUDA device"]
    fn check_every_warp() -> Result<()> {
        let gpu = Cuda::open(0)?;
        let stream = gpu.ctx.new_stream()?;
        let mut rng = Rng::new(173);
        for n in [2, 3, 4, 5, 6] {
            let t = if n == 6 {
                generate::mm(6, 5, 5)?
            } else {
                generate::mm(n, n, n)?
            };
            let mut v = t.terms();
            // Exercise a full-width factor on the first input as well.
            let mut t = t;
            t.dims[0] = 32;
            t.bits.resize(32 * t.dims[1], 0);
            t.add([1 << 31, 1, 1]);
            v.push([1 << 31, 1, 1]);
            let mut p = Population::new(&stream, vec![v], &mut rng, 64)?;
            for steps in [1, 64, 512, 2048] {
                p.launch(&stream, &gpu, steps, rng.next_u64() as u32, 0)?;
                stream.memcpy_dtoh(&p.state, &mut p.records)?;
                let rows = stream.clone_dtoh(&p.current)?;
                assert!(p.records.as_chunks::<RECORD>().0.iter().any(|s| s[3] != 0));
                for (i, row) in rows.chunks_exact(p.width * 3).enumerate() {
                    let s = &p.records[RECORD * i..];
                    assert!(s[1] <= s[0] && s[3] <= steps);
                    let mut v = unpack(row, s[0] as usize)?;
                    v.extend_from_slice(&p.complement);
                    assert!(t.verified(&v), "current walk {i}, size {n}, steps {steps}");
                    assert!(
                        t.verified(&p.read_best(&stream, i)?),
                        "best walk {i}, size {n}, steps {steps}"
                    );
                }
            }
        }
        Ok(())
    }
}
