//! Optional CUDA driver for the Rust NVPTX walker. The device sees only
//! term buffers, per-walk counters and a numerical stopping threshold.
use super::{Activity, ConstructiveBackend, Request, allowed, check_entries};
use crate::bridge::{DeviceTask, TaskKind};
use crate::rng::Rng;
use anyhow::{Context, Result, ensure};
use cudarc::{
    driver::{CudaContext, CudaFunction, CudaSlice, CudaStream, LaunchConfig, PushKernelArg, sys},
    nvrtc::Ptx,
};
use std::{
    sync::{
        Arc,
        atomic::Ordering::{Acquire, Relaxed},
    },
    time::{Duration, Instant},
};
use sudriter_core::Term;
mod large;

const PTX: &str = include_str!(concat!(env!("OUT_DIR"), "/walk.ptx"));
const WARPS: usize = 4096;
const MAX_WIDTH: usize = 128;
const SLACK: usize = 4;
const RECORD: usize = 4;
const GROUPS: usize = 4;
const ELITES: usize = 24;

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
    staging: Vec<u32>,
    width: usize,
    // Above device capacity, reduce a random part of the sum and restore
    // the complement before considering even a local model.
    complement: Vec<Term>,
}

// Reset every field, including the per-warp adaptive escape history. Shuffling
// the summands independently also changes which pairs share a register lane.
fn initialize(
    rows: &mut [u32],
    records: &mut [u32],
    width: usize,
    starts: &mut [Vec<Term>],
    rng: &mut Rng,
) {
    for (row, record) in rows
        .chunks_exact_mut(width * 3)
        .zip(records.as_chunks_mut::<RECORD>().0)
    {
        let count = if rng.coin() {
            starts.len().min(2)
        } else {
            starts.len()
        };
        let v = &mut starts[rng.below(count)];
        for j in 1..v.len() {
            v.swap(j, rng.below(j + 1));
        }
        pack(row, v);
        *record = [v.len() as u32, v.len() as u32, 0, 0];
    }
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
        initialize(&mut rows, &mut records, width, &mut starts, rng);
        let current = stream.clone_htod(&rows)?;
        let best = stream.clone_dtod(&current)?;
        let state = stream.clone_htod(&records)?;
        Ok(Self {
            current,
            best,
            state,
            records,
            staging: rows,
            width,
            complement,
        })
    }

    // Leave all other cohorts, including their adaptive state, on the device.
    // A population with a fixed complement may only be replaced as a whole.
    fn replace(
        &mut self,
        stream: &Arc<CudaStream>,
        range: std::ops::Range<usize>,
        starts: &mut [Vec<Term>],
        rng: &mut Rng,
    ) -> Result<()> {
        ensure!(
            self.complement.is_empty()
                && !starts.is_empty()
                && starts.iter().all(|v| v.len() <= self.width),
            "incompatible CUDA restart"
        );
        let words = range.start * self.width * 3..range.end * self.width * 3;
        let state = range.start * RECORD..range.end * RECORD;
        initialize(
            &mut self.staging[words.clone()],
            &mut self.records[state.clone()],
            self.width,
            starts,
            rng,
        );
        stream.memcpy_htod(
            &self.staging[words.clone()],
            &mut self.current.slice_mut(words.clone()),
        )?;
        stream.memcpy_dtod(
            &self.current.slice(words.clone()),
            &mut self.best.slice_mut(words),
        )?;
        stream.memcpy_htod(
            &self.records[state.clone()],
            &mut self.state.slice_mut(state),
        )?;
        Ok(())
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
        self.read(stream, warp, true)
    }

    fn read(&self, stream: &Arc<CudaStream>, warp: usize, best: bool) -> Result<Vec<Term>> {
        let p = warp * self.width * 3;
        let source = if best { &self.best } else { &self.current };
        let words = stream.clone_dtoh(&source.slice(p..p + self.width * 3))?;
        let mut v = unpack(
            &words,
            self.records[warp * RECORD + usize::from(best)] as usize,
        )?;
        v.extend_from_slice(&self.complement);
        Ok(v)
    }
}

// Distinct verified anchors. Sorting the terms identifies a walk independently
// of the random permutation chosen for its next launch.
#[derive(Default)]
struct Anchors {
    schemes: Vec<Vec<Term>>,
    excluded: [Vec<u32>; 3],
}

impl Anchors {
    fn insert(&mut self, mut terms: Vec<Term>) -> bool {
        terms.sort_unstable();
        if self.schemes.contains(&terms) {
            return false;
        }
        self.schemes.push(terms);
        true
    }

    fn starts(&mut self, req: &Request<'_>, best: &[Term]) -> Vec<Vec<Term>> {
        self.insert(best.to_owned());
        // Proven support exclusions change restart priority only. A model
        // satisfying the original tensor is always checked on its merits.
        self.schemes.sort_by_cached_key(|v| {
            let conflict = !allowed(v, &req.budget)
                || v.iter().any(|w| {
                    (0..3).any(|axis| self.excluded[axis].binary_search(&w[axis]).is_ok())
                });
            let weight: u32 = v.iter().flatten().map(|x| x.count_ones()).sum();
            (conflict, v.len(), weight)
        });
        self.schemes.truncate(ELITES);
        let mut starts = self.schemes.clone();
        if !starts.iter().any(|v| v.len() == best.len()) {
            starts.push(best.to_vec());
        }
        starts
    }
}

// ATS retains independent resident populations and migrates a lagging
// group. Break ties using the accumulated plateau count from the kernel.
fn lagging_group(records: &[u32], best: usize) -> (usize, bool) {
    let count = records.len() / (GROUPS * RECORD);
    let mut worst = (0, 0);
    let mut index = 0;
    for (i, rows) in records.chunks_exact(count * RECORD).enumerate() {
        let mut loss = (0usize, 0usize);
        for row in rows.as_chunks::<RECORD>().0 {
            loss.0 += (row[1] as usize).saturating_sub(best);
            loss.1 += (row[2] >> 21) as usize;
        }
        if loss > worst {
            worst = loss;
            index = i;
        }
    }
    (index, worst.0 >= 2 * count || worst.1 >= 16 * count)
}

impl Population {
    fn migrate(
        &mut self,
        stream: &Arc<CudaStream>,
        mut starts: Vec<Vec<Term>>,
        group: usize,
        rng: &mut Rng,
    ) -> Result<()> {
        let limit = starts.iter().map(Vec::len).min().unwrap() + SLACK;
        if !self.complement.is_empty() || (self.width > 32 && limit <= self.width / 2) {
            // A smaller kernel uses fewer registers. Oversized walks also
            // need a new random window to avoid freezing their complement.
            *self = Self::new(stream, starts, rng, WARPS)?;
        } else {
            starts.retain(|v| v.len() <= self.width);
            let count = WARPS / GROUPS;
            self.replace(stream, group * count..(group + 1) * count, &mut starts, rng)?;
        }
        Ok(())
    }

    fn for_task<'a>(
        slot: &'a mut Option<Self>,
        stream: &Arc<CudaStream>,
        task: DeviceTask,
        rng: &mut Rng,
    ) -> Result<(&'a mut Self, TaskKind, usize)> {
        const AUX: usize = WARPS / GROUPS;
        let DeviceTask {
            tensor,
            seed,
            target,
            kind,
        } = task;
        ensure!(tensor.verified(&seed), "invalid CPU subproblem seed");
        let mut starts = vec![seed, tensor.terms()];
        starts.sort_by_key(Vec::len);
        // Keep searching for distinct lifts if the seed itself hits the cap.
        let stop = target.min(starts[0].len().saturating_sub(1));
        let limit = starts[0].len() + SLACK;
        let width = limit.next_power_of_two().clamp(32, MAX_WIDTH);
        if let Some(pop) = slot.as_mut()
            && pop.width == width
            && pop.complement.is_empty()
            && limit <= MAX_WIDTH
        {
            starts.retain(|v| v.len() <= width);
            pop.replace(stream, 0..AUX, &mut starts, rng)?;
        } else {
            *slot = Some(Self::new(stream, starts, rng, AUX)?);
        }
        Ok((slot.as_mut().unwrap(), kind, stop))
    }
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

fn record(act: &Activity, records: &[u32], ms: f32) -> u64 {
    let flips: u64 = records
        .as_chunks::<RECORD>()
        .0
        .iter()
        .map(|row| row[3] as u64)
        .sum();
    act.gpu_flips.fetch_add(flips, Relaxed);
    act.gpu_ns.fetch_add((ms as f64 * 1e6) as u64, Relaxed);
    act.gpu_batches.fetch_add(1, Relaxed);
    flips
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
        let bridge = &req.activity.bridge;
        let active = bridge.active();
        let expired = |last: Instant| {
            req.budget.expired() || (!req.plateau.is_zero() && last.elapsed() >= req.plateau)
        };
        let mut anchors = Anchors::default();
        anchors.insert(req.input.terms());
        // A post-hit boost may have only milliseconds left. Never spend its
        // entire budget rebuilding a contraction basis or preparing children.
        if req.budget.until.saturating_duration_since(Instant::now()) >= Duration::from_millis(100)
        {
            for v in crate::seeds::portfolio(req.input, rng.next_u64()) {
                ensure!(req.input.verified(&v), "invalid initial decomposition");
                if v.len() < best.len() {
                    consider(&req, &mut best, &mut last, v.clone())?;
                }
                anchors.insert(v);
            }
        }
        if best.len() <= req.target || expired(last) {
            return Ok(Some(best));
        }
        let mut root = Population::new(&stream, anchors.starts(&req, &best), &mut rng, WARPS)?;
        let mut auxiliary = None;
        let mut steps = [256_u32; 3];
        let mut local_population: Option<Population> = None;
        let mut batch = 0usize;
        let mut since_migration = 0usize;
        let mut rotate = 0;
        // The elite list converges to permutations and small variations of a
        // single decomposition. Give each fresh cohort time to descend before
        // its rank gap makes it eligible for another migration.
        let mut refresh = Instant::now();
        let mut exploring = None;
        let mut explorer = 0;
        while best.len() > req.target && !expired(last) {
            let mut reseed = false;
            if (req.activity.best.load(Acquire) as usize) < best.len()
                && let Some(v) = req.activity.best_model()
            {
                consider(&req, &mut best, &mut last, v)?;
                if best.len() <= req.target {
                    break;
                }
                reseed = true;
            }
            if active
                && let Some(banned) = bridge.exclusions()
                && banned != anchors.excluded
            {
                anchors.excluded = banned;
                reseed = true;
            }

            // Seven launches out of eight are reserved for the original
            // tensor. An empty inbox immediately gives that slot back too.
            let mut subtask = None;
            if active
                && batch % 8 == 7
                && let Some(task) = bridge.try_task()
            {
                if matches!(task.kind, TaskKind::Root) {
                    ensure!(
                        task.tensor == *req.input && req.input.verified(&task.seed),
                        "invalid CPU root seed"
                    );
                    if task.seed.len() < best.len() {
                        consider(&req, &mut best, &mut last, task.seed.clone())?;
                        if best.len() <= req.target {
                            break;
                        }
                    }
                    reseed |= anchors.insert(task.seed);
                } else {
                    subtask = Some(task);
                }
            }

            // Escape an extended warmup plateau with one independent cohort.
            // Retain the incumbent and all other resident device populations.
            // Subproblem races keep their own bridge-driven restart policy.
            if !active
                && root.complement.is_empty()
                && root.width > 32
                && last.elapsed() >= Duration::from_millis(240)
                && refresh.elapsed() >= Duration::from_millis(240)
                && req.budget.until.saturating_duration_since(Instant::now())
                    >= Duration::from_millis(100)
            {
                let mut fresh = crate::seeds::portfolio(req.input, rng.next_u64());
                fresh.retain(|v| v.len() <= root.width);
                for v in &fresh {
                    ensure!(req.input.verified(v), "invalid restart decomposition");
                    if v.len() < best.len() {
                        consider(&req, &mut best, &mut last, v.clone())?;
                    }
                }
                if best.len() <= req.target {
                    break;
                }
                if !fresh.is_empty() {
                    let group = explorer % GROUPS;
                    let count = WARPS / GROUPS;
                    root.replace(
                        &stream,
                        group * count..(group + 1) * count,
                        &mut fresh,
                        &mut rng,
                    )?;
                    exploring = Some(group);
                    explorer += 1;
                    since_migration = 0;
                }
                refresh = Instant::now();
            }
            if reseed || (since_migration >= 8 && since_migration.is_multiple_of(8)) {
                let (worst, lagging) = lagging_group(&root.records, best.len());
                let group = if lagging { worst } else { rotate % GROUPS };
                let protected =
                    exploring == Some(group) && refresh.elapsed() < Duration::from_millis(160);
                if reseed || (!protected && (lagging || since_migration >= 64)) {
                    root.migrate(&stream, anchors.starts(&req, &best), group, &mut rng)?;
                    since_migration = 0;
                    rotate += 1;
                }
            }
            // On a plateau, search overlapping random sub-sums with a
            // single register slot per lane. Preserve the full population
            // and alternate equal blocks of local and unrestricted work.
            // Each local block gets a new subset, never fixed directions.
            const LOCAL_TERMS: usize = 32 - SLACK;
            let local = !active
                && best.len() > LOCAL_TERMS
                && best.len() <= 2 * LOCAL_TERMS
                && last.elapsed() >= Duration::from_millis(160)
                && batch % 32 >= 16;
            let (pop, kind, target) = if local {
                if batch % 32 == 16 || local_population.is_none() {
                    let mut sample = best.clone();
                    for i in 0..LOCAL_TERMS {
                        let j = i + rng.below(sample.len() - i);
                        sample.swap(i, j);
                    }
                    let rest = sample.split_off(LOCAL_TERMS);
                    let mut pop = Population::new(&stream, vec![sample], &mut rng, WARPS)?;
                    pop.complement = rest;
                    local_population = Some(pop);
                }
                (
                    local_population.as_mut().unwrap(),
                    TaskKind::Root,
                    req.target,
                )
            } else if let Some(task) = subtask {
                Population::for_task(&mut auxiliary, &stream, task, &mut rng)?
            } else {
                since_migration += 1;
                (&mut root, TaskKind::Root, req.target)
            };
            if expired(last) {
                break;
            }
            let counter = match kind {
                TaskKind::Root => &req.activity.full,
                TaskKind::Residual(_) => &req.activity.residuals,
                TaskKind::Quotient(_) => &req.activity.quotients,
            };
            counter.fetch_add(1, Relaxed);
            let full = matches!(kind, TaskKind::Root);
            let size = &mut steps[if local { 2 } else { usize::from(!full) }];
            let begin = Instant::now();
            before.record(&stream)?;
            pop.launch(&stream, self, *size, rng.next_u64() as u32, target)?;
            after.record(&stream)?;
            let ms = before.elapsed_ms(&after)?;
            let end = Instant::now();
            stream.memcpy_dtoh(&pop.state, &mut pop.records)?;
            let flips = record(req.activity, &pop.records, ms);
            req.activity.mark_gpu(begin, end, flips);
            batch += 1;
            // Keep independent step counts: a fast small job cannot inflate
            // the next root launch and delay observing cancellation.
            *size = ((*size as f32 * 4.0 / ms.max(0.01)) as u32).clamp(64, (*size * 2).min(8192));
            if req.budget.stop.load(Acquire) {
                break;
            }
            let records = pop.records.as_chunks::<RECORD>().0;
            let (index, row) = records
                .iter()
                .enumerate()
                .min_by_key(|(_, r)| r[1])
                .unwrap();
            let length = row[1] as usize + pop.complement.len();
            if !full {
                // A quotient or residual cannot set the parent bound. Send a
                // small, diverse sample to the CPU for validation and lifting.
                bridge.submit(kind, pop.read_best(&stream, index)?);
                let start = rng.below(records.len());
                for best_row in [true, false] {
                    // A neutral walk can reach a liftable model without
                    // changing its per-warp minimum. Keep current hits too.
                    for i in (0..records.len())
                        .map(|i| (start + i) % records.len())
                        .filter(|&i| i != index && records[i][usize::from(best_row)] <= row[1])
                        .take(2)
                    {
                        bridge.submit(kind, pop.read(&stream, i, best_row)?);
                    }
                }
                continue;
            }

            if length < best.len() {
                let model = pop.read_best(&stream, index)?;
                consider(&req, &mut best, &mut last, model)?;
                if best.len() <= req.target {
                    break;
                }
                if active {
                    bridge.submit(kind, best.clone());
                }
                anchors.insert(best.clone());
                // Spread a real gain into one cohort on the next launch.
                since_migration = 64;
            } else if (local && batch.is_multiple_of(16))
                || (!local && since_migration.is_multiple_of(8))
            {
                // ATS harvests both current states and per-walk bests. Read
                // just two eligible rows, never the entire device population.
                let start = rng.below(records.len());
                for best_row in [true, false] {
                    let field = usize::from(best_row);
                    let Some(i) = (0..records.len())
                        .map(|i| (start + i) % records.len())
                        .find(|&i| {
                            records[i][field] as usize + pop.complement.len() <= best.len() + 1
                        })
                    else {
                        continue;
                    };
                    let v = pop.read(&stream, i, best_row)?;
                    ensure!(
                        req.input.verified(&v),
                        "invalid intermediate CUDA decomposition"
                    );
                    if anchors.insert(v.clone()) && active {
                        bridge.submit(kind, v);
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
    use sudriter_core::{TensorF2, generate};

    #[test]
    fn population_reseeding_clears_counters_and_preserves_every_term() {
        let mut rng = Rng::new(0x593a);
        let mut starts = vec![vec![[1, 2, 3], [4, 5, 6]]];
        let mut records = vec![u32::MAX; 4 * RECORD];
        let mut rows = vec![u32::MAX; 4 * 3 * 32];
        initialize(&mut rows, &mut records, 32, &mut starts, &mut rng);
        for (row, record) in rows
            .as_chunks::<96>()
            .0
            .iter()
            .zip(records.as_chunks::<RECORD>().0)
        {
            assert_eq!(record, &[2, 2, 0, 0]);
            let mut terms = unpack(row, 2).unwrap();
            terms.sort_unstable();
            assert_eq!(terms, [[1, 2, 3], [4, 5, 6]]);
        }
    }

    #[test]
    fn migrate_on_stagnation_or_rank_gap() {
        let mut records = [12, 12, 0, 0].repeat(4 * GROUPS);
        assert_eq!(lagging_group(&records, 12), (0, false));
        for row in records
            .as_chunks_mut::<RECORD>()
            .0
            .iter_mut()
            .take(8)
            .skip(4)
        {
            row[2] = 16 << 21;
        }
        assert_eq!(lagging_group(&records, 12), (1, true));
        for row in records.as_chunks_mut::<RECORD>().0.iter_mut().skip(12) {
            row[1] = 14;
        }
        assert_eq!(lagging_group(&records, 12), (3, true));
        let mut anchors = Anchors::default();
        assert!(anchors.insert(vec![[1, 1, 1], [1, 2, 1]]));
        assert!(!anchors.insert(vec![[1, 2, 1], [1, 1, 1]]));
    }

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
    fn drop_dependent_group_without_charging_flips() -> Result<()> {
        let gpu = Cuda::open(0)?;
        let stream = gpu.ctx.new_stream()?;
        let mut rng = Rng::new(3245);
        let v = vec![[1, 1, 1], [1, 2, 2], [1, 3, 4]];
        let mut t = TensorF2::zero([1, 2, 3]);
        for &term in &v {
            t.add(term);
        }
        let mut pop = Population::new(&stream, vec![v], &mut rng, 64)?;
        pop.launch(&stream, &gpu, 3, rng.next_u64() as u32, 2)?;
        stream.memcpy_dtoh(&pop.state, &mut pop.records)?;
        for (i, row) in pop.records.as_chunks::<RECORD>().0.iter().enumerate() {
            assert_eq!((row[0], row[1], row[3]), (2, 2, 0));
            for best in [true, false] {
                assert!(check_entries(&t, &pop.read(&stream, i, best)?));
            }
        }
        Ok(())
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
