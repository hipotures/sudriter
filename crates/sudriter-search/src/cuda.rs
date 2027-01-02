//! Optional CUDA driver for the Rust NVPTX walker. The device sees only
//! term buffers, per-walk counters and a numerical stopping threshold.
use super::{Activity, ConstructiveBackend, Request, allowed, check_entries};
use crate::bridge::{DeviceTask, TaskKind};
use crate::rng::Rng;
use anyhow::{Context, Result, ensure};
use cudarc::{
    driver::{
        CudaContext, CudaEvent, CudaFunction, CudaSlice, CudaStream, LaunchConfig, PinnedHostSlice,
        PushKernelArg, result, sys,
    },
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
mod escape;
mod large;
mod persistence;
mod recurrence;
mod sym;
mod verify;

const PTX: &str = include_str!(concat!(env!("OUT_DIR"), "/walk.ptx"));
const WARPS: usize = 4096;
const MAX_WIDTH: usize = 128;
const SLACK: usize = 4;
const RECORD: usize = 4;
const GROUPS: usize = 4;
const ELITES: usize = 24;

const LOCAL_TERMS: usize = 32 - SLACK;
const CYCLE: usize = 16;

// A single-slot walk is most useful when the window covers most of the
// scheme. Keep the first quarter of each cycle for unrestricted exploration
// even then. The bridge can claim its regular slots in either region.
fn local_start(rank: usize) -> usize {
    if rank <= LOCAL_TERMS || rank > 2 * LOCAL_TERMS {
        CYCLE
    } else if 3 * rank <= 4 * LOCAL_TERMS {
        CYCLE / 4
    } else {
        CYCLE / 2
    }
}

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
    trails: recurrence::Trails,
    current: CudaSlice<u32>,
    best: CudaSlice<u32>,
    state: CudaSlice<u32>,
    history: CudaSlice<u32>,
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
    // Equal-length isolated variants share one sampling slot. Otherwise
    // global exchanges take both preferred starts away from mobile walks.
    // Cycle within the slot without consuming additional random draws.
    let family = escape::leading_family(starts);
    let slots = starts.len() - family + 1;
    let mut variants = (0..family).cycle();
    for (row, record) in rows
        .chunks_exact_mut(width * 3)
        .zip(records.as_chunks_mut::<RECORD>().0)
    {
        let count = if rng.coin() { slots.min(2) } else { slots };
        let index = match rng.below(count) {
            0 => variants.next().unwrap(),
            i => i + family - 1,
        };
        let v = &mut starts[index];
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
        let history = persistence::allocate(stream, warps)?;
        Ok(Self {
            trails: Default::default(),
            current,
            best,
            state,
            history,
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
        self.trails.reset(range.clone());
        persistence::reset(stream, &mut self.history, range.clone())?;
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
        self.launch_part(stream, gpu, steps, nonce, target, 0)
    }

    fn launch_part(
        &mut self,
        stream: &Arc<CudaStream>,
        gpu: &Cuda,
        steps: u32,
        nonce: u32,
        target: usize,
        accumulate: u32,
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
            .arg(&target)
            .arg(&mut self.history)
            .arg(&accumulate);
        // SAFETY: the four pointers are disjoint, initialized u32 slices.
        // Each warp owns two width * 3 term rows, one RECORD and the
        // device history allocated by persistence::allocate.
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

// Distinct, diverse verified anchors. Sorting identifies a scheme regardless
// of lane ordering, and equal-rank entries must differ in at least four terms
// on each side (sym_diff >= 8 for rank >= 8, rejecting 1-flip clones).
const MIN_ANCHOR_TERM_DIFF: usize = 4;

fn sym_diff(a: &[Term], b: &[Term]) -> usize {
    let (mut i, mut j, mut diff) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                diff += 1;
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                diff += 1;
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    diff + (a.len() - i) + (b.len() - j)
}

fn scheme_weight(terms: &[Term]) -> u32 {
    terms.iter().flatten().map(|x| x.count_ones()).sum()
}

#[derive(Default)]
struct Anchors {
    schemes: Vec<Vec<Term>>,
    excluded: [Vec<u32>; 3],
    escapes: escape::Exchange,
}

impl Anchors {
    fn insert(&mut self, mut terms: Vec<Term>) -> bool {
        terms.sort_unstable();
        if self.schemes.contains(&terms) {
            return false;
        }
        let min_sym = if terms.len() >= 2 * MIN_ANCHOR_TERM_DIFF {
            2 * MIN_ANCHOR_TERM_DIFF
        } else {
            MIN_ANCHOR_TERM_DIFF
        };
        if self
            .schemes
            .iter()
            .any(|v| v.len() == terms.len() && sym_diff(v, &terms) < min_sym)
        {
            return false;
        }
        self.schemes.push(terms);
        true
    }

    fn starts(
        &mut self,
        req: &Request<'_>,
        best: &[Term],
        stagnant: bool,
        checks: &mut verify::Queue<Term>,
    ) -> Result<Vec<Vec<Term>>> {
        self.insert(best.to_owned());
        // Probe only at population boundaries. Never expand an exchange
        // recursively or make a device read just to look for one.
        for v in self
            .escapes
            .probe(req.input, &self.schemes, best.len(), stagnant)
        {
            let is_tie = v.len() == best.len();
            if v.len() < best.len() {
                checks.submit(v.clone())?;
            }
            if self.insert(v.clone()) && is_tie {
                req.activity.publish(&v);
            }
        }
        // Proven support exclusions change restart priority only. A model
        // satisfying the original tensor is always checked on its merits.
        self.schemes.sort_by_cached_key(|v| {
            let conflict = !allowed(v, &req.budget)
                || v.iter().any(|w| {
                    (0..3).any(|axis| self.excluded[axis].binary_search(&w[axis]).is_ok())
                });
            (conflict, v.len(), scheme_weight(v))
        });
        self.schemes.truncate(ELITES);
        self.escapes.scanned = self.schemes.len();
        let mut starts = self.schemes.clone();
        if !starts.iter().any(|v| v.len() == best.len()) {
            starts.push(best.to_vec());
        }
        Ok(starts)
    }
}

fn expand_coupled_window(
    terms: &[Term],
    k: usize,
    chosen: &mut [bool],
    selected: &mut Vec<usize>,
    allowed_pool: Option<&[usize]>,
    rng: &mut Rng,
) {
    let n = terms.len();
    let mut cursor = 0usize;
    let pool_len = allowed_pool.map_or(n, <[usize]>::len);
    let pick_seed = |chosen: &[bool], rng: &mut Rng| -> Option<usize> {
        for _ in 0..4 {
            let cand = match allowed_pool {
                Some(p) => p[rng.below(pool_len)],
                None => rng.below(n),
            };
            if !chosen[cand]
                && (0..3).any(|a| {
                    terms
                        .iter()
                        .enumerate()
                        .any(|(j, w)| j != cand && w[a] == terms[cand][a])
                })
            {
                return Some(cand);
            }
        }
        let start = rng.below(pool_len);
        (0..pool_len)
            .map(|off| {
                let idx = (start + off) % pool_len;
                allowed_pool.map_or(idx, |p| p[idx])
            })
            .find(|&cand| !chosen[cand])
    };
    while selected.len() < k {
        // Close two-factor overlaps against the current cluster first.
        let mut closed = false;
        let scan_len = pool_len;
        let offset = rng.below(scan_len);
        for off in 0..scan_len {
            if selected.len() == k {
                break;
            }
            let pos = (offset + off) % scan_len;
            let j = allowed_pool.map_or(pos, |p| p[pos]);
            if chosen[j] {
                continue;
            }
            let w = terms[j];
            let shared = (0..3)
                .filter(|&a| selected.iter().any(|&i| terms[i][a] == w[a]))
                .count();
            if shared >= 2 {
                chosen[j] = true;
                selected.push(j);
                closed = true;
            }
        }
        if selected.len() == k {
            break;
        }
        if cursor < selected.len() {
            let u = selected[cursor];
            cursor += 1;
            let rot = rng.below(3);
            for off in 0..3 {
                if selected.len() == k {
                    break;
                }
                let a = (rot + off) % 3;
                let key = terms[u][a];
                let mut added = 0usize;
                let start = rng.below(scan_len);
                for s in 0..scan_len {
                    let pos = (start + s) % scan_len;
                    let j = allowed_pool.map_or(pos, |p| p[pos]);
                    if !chosen[j] && terms[j][a] == key {
                        chosen[j] = true;
                        selected.push(j);
                        added += 1;
                        if selected.len() == k || added >= 8 {
                            break;
                        }
                    }
                }
            }
        } else if !closed {
            let Some(seed) = pick_seed(chosen, rng) else {
                break;
            };
            chosen[seed] = true;
            selected.push(seed);
        }
    }
}

/// Without a guide, partition `terms` into a `k`-term local window and its complement using
/// 50% factor-coupled BFS, 30% single-contraction-slice neighborhood, and 20%
/// uniform random sampling for diversity.
fn select_local_window(
    terms: &[Term],
    k: usize,
    rng: &mut Rng,
    guide: Option<&crate::analysis::Guide>,
) -> (Vec<Term>, Vec<Term>) {
    let n = terms.len();
    if n <= k {
        return (terms.to_vec(), Vec::new());
    }
    let guided = guide.and_then(|g| g.window(terms, k, rng, false));
    let mode = rng.below(10);
    if guided.is_none() && mode >= 8 {
        let mut sample = terms.to_vec();
        for i in 0..k {
            let j = i + rng.below(sample.len() - i);
            sample.swap(i, j);
        }
        let rest = sample.split_off(k);
        return (sample, rest);
    }
    let mut chosen = vec![false; n];
    let mut selected = Vec::with_capacity(k);
    if let Some(indices) = guided {
        for i in indices {
            chosen[i] = true;
            selected.push(i);
        }
    } else if mode >= 5 {
        // Single-contraction-slice neighborhood along an active coordinate bit.
        let axis = rng.below(3);
        let active = terms.iter().fold(0u32, |acc, t| acc | t[axis]);
        if active != 0 {
            let count = active.count_ones() as usize;
            let pick = rng.below(count);
            let mut rem = active;
            for _ in 0..pick {
                rem &= rem - 1;
            }
            let bit = 1u32 << rem.trailing_zeros();
            let slice: Vec<usize> = (0..n).filter(|&i| terms[i][axis] & bit != 0).collect();
            if slice.len() >= k {
                expand_coupled_window(terms, k, &mut chosen, &mut selected, Some(&slice), rng);
            } else {
                for &i in &slice {
                    chosen[i] = true;
                    selected.push(i);
                }
            }
        }
    }
    if selected.len() < k {
        expand_coupled_window(terms, k, &mut chosen, &mut selected, None, rng);
    }
    let mut sample = Vec::with_capacity(selected.len());
    let mut rest = Vec::with_capacity(n - selected.len());
    for (i, &t) in terms.iter().enumerate() {
        if chosen[i] {
            sample.push(t);
        } else {
            rest.push(t);
        }
    }
    (sample, rest)
}

/// Apply 1..=3 controlled F2 `plus` splits and compress, staying at or below
/// `max_len`. Preserves the exact tensor sum over F2.
fn plus_perturb(terms: &[Term], max_len: usize, rng: &mut Rng) -> Option<Vec<Term>> {
    if terms.len() < 2 || terms.len() >= max_len {
        return None;
    }
    let mut cur = terms.to_vec();
    let splits = 1 + rng.below(3);
    let mut applied = 0usize;
    for _ in 0..splits {
        if cur.len() >= max_len || cur.len() < 2 {
            break;
        }
        let mut found = None;
        for _ in 0..32 {
            let x = rng.below(cur.len());
            let y = rng.below(cur.len());
            if x != y && (0..3).all(|d| cur[x][d] != cur[y][d]) {
                found = Some((x, y));
                break;
            }
        }
        let Some((x, y)) = found else {
            break;
        };
        let d = rng.below(3);
        let (e, f) = if rng.coin() {
            ((d + 1) % 3, (d + 2) % 3)
        } else {
            ((d + 2) % 3, (d + 1) % 3)
        };
        let a = cur[x];
        let b = cur[y];
        let mut left = a;
        left[d] ^= b[d];
        let mut mid = a;
        mid[d] = b[d];
        mid[e] ^= b[e];
        let mut right = b;
        right[f] ^= a[f];
        let (hi, lo) = if x > y { (x, y) } else { (y, x) };
        cur.swap_remove(hi);
        cur.swap_remove(lo);
        for t in [left, mid, right] {
            if !t.contains(&0) {
                cur.push(t);
            }
        }
        applied += 1;
    }
    if applied == 0 {
        return None;
    }
    let cur = crate::seeds::compress(cur);
    if cur.len() > max_len {
        return None;
    }
    let mut sorted_new = cur.clone();
    sorted_new.sort_unstable();
    let mut sorted_old = terms.to_vec();
    sorted_old.sort_unstable();
    (sorted_new != sorted_old).then_some(cur)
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

// The second launch consumes the first one's resident walk state and
// accumulates flips. Per-warp minima never increase within a pair. This
// makes a single final snapshot sufficient even if the first launch won.
struct Harvest {
    records: PinnedHostSlice<u32>,
    start: CudaEvent,
    end: CudaEvent,
}
impl Harvest {
    fn new(gpu: &Cuda, warps: usize) -> Result<Self> {
        // SAFETY: the buffer is always fully overwritten by a same-sized
        // device transfer before the first host read. Use cached pages for
        // the subsequent CPU scan of all the per-warp minima.
        let records = unsafe { gpu.ctx.alloc_pinned_with_flags::<u32>(warps * RECORD, 0)? };
        let event = || {
            gpu.ctx
                .new_event(Some(sys::CUevent_flags::CU_EVENT_DEFAULT))
        };
        Ok(Self {
            records,
            start: event()?,
            end: event()?,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn run(
        &mut self,
        stream: &Arc<CudaStream>,
        gpu: &Cuda,
        pop: &mut Population,
        rng: &mut Rng,
        steps: u32,
        target: usize,
        paired: bool,
        activity: &Activity,
    ) -> Result<f32> {
        ensure!(
            self.records.len() == pop.records.len(),
            "wrong readback size"
        );
        let begin = Instant::now();
        self.start.record(stream)?;
        pop.launch(stream, gpu, steps, rng.next_u64() as u32, target)?;
        if paired {
            pop.launch_part(stream, gpu, steps, rng.next_u64() as u32, target, 1)?;
        }
        self.end.record(stream)?;
        stream.memcpy_dtoh(&pop.state, &mut self.records)?;
        // This is the only fence for the group. Both timing events precede
        // the copy on the same stream. No separate event waits are needed.
        pop.records.copy_from_slice(self.records.as_slice()?);
        let end = Instant::now();
        // SAFETY: both live events belong to this stream's current context,
        // have timing enabled, and completed before the pinned read above.
        let ms = unsafe { result::event::elapsed(self.start.cu_event(), self.end.cu_event())? };
        let launches = 1 + u64::from(paired);
        let flips: u64 = pop
            .records
            .as_chunks::<RECORD>()
            .0
            .iter()
            .map(|row| row[3] as u64)
            .sum();
        activity.gpu_flips.fetch_add(flips, Relaxed);
        activity.gpu_ns.fetch_add((ms as f64 * 1e6) as u64, Relaxed);
        activity.gpu_batches.fetch_add(launches, Relaxed);
        activity.mark_gpu(begin, end, flips);
        Ok(ms / launches as f32)
    }
}

impl ConstructiveBackend for Cuda {
    fn search_wide(&self, req: crate::WideRequest<'_>) -> Result<Vec<sudriter_core::wide::Term>> {
        large::search(self, req)
    }
    fn device(&self) -> Option<&str> {
        Some(&self.name)
    }
    fn search(&self, req: Request<'_>) -> Result<Option<Vec<Term>>> {
        let best = req.start();
        if best.len() <= req.target || req.budget.expired() {
            return Ok(Some(best));
        }
        verify::run(
            best,
            |model| {
                ensure!(
                    check_entries(req.input, model),
                    "invalid CUDA parent decomposition"
                );
                req.activity.publish(model);
                Ok(())
            },
            |best, checks| self.drive(&req, best, checks),
        )
        .map(Some)
    }
}

impl Cuda {
    fn drive(
        &self,
        req: &Request<'_>,
        best: &mut Vec<Term>,
        checks: &mut verify::Queue<Term>,
    ) -> Result<()> {
        self.ctx.bind_to_thread()?;
        let stream = self.ctx.new_stream()?;
        let mut primary = Harvest::new(self, WARPS)?;
        let mut secondary = Harvest::new(self, WARPS / GROUPS)?;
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
        let mut sym_actions = Vec::new();
        // A post-hit boost may have only milliseconds left. Never spend its
        // entire budget rebuilding a contraction basis or preparing children.
        if req.budget.until.saturating_duration_since(Instant::now()) >= Duration::from_millis(100)
        {
            for v in crate::seeds::portfolio(req.input, rng.next_u64()) {
                ensure!(req.input.verified(&v), "invalid initial decomposition");
                if v.len() < best.len() {
                    checks.submit(v.clone())?;
                }
                anchors.insert(v);
            }
            sym_actions = sym::fast_actions(req.input);
        }
        checks.collect(best)?;
        if best.len() <= req.target || expired(last) {
            return Ok(());
        }
        let starts = anchors.starts(req, best, false, checks)?;
        let mut root = Population::new(&stream, starts, &mut rng, WARPS)?;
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
        let mut lns_jumps: std::collections::VecDeque<Vec<Term>> =
            std::collections::VecDeque::new();
        crate::sat_lns::with_polisher(req, best.len(), active, |polisher| -> Result<()> {
        while best.len() > req.target && !expired(last) {
            let previous = best.len();
            checks.collect(best)?;
            if let Some(p) = polisher {
                for cand in p.drain_reductions() {
                    if cand.len() < best.len() && req.input.verified(&cand) {
                        checks.submit(cand)?;
                    }
                }
                for cand in p.drain_jumps() {
                    if cand.len() < best.len() && req.input.verified(&cand) {
                        checks.submit(cand)?;
                    } else if cand.len() == best.len()
                        && cand.len() <= root.width
                        && req.input.verified(&cand)
                        && anchors.insert(cand.clone())
                    {
                        if check_entries(req.input, &cand) {
                            req.activity.publish(&cand);
                        }
                        if lns_jumps.len() >= 4 {
                            lns_jumps.pop_front();
                        }
                        lns_jumps.push_back(cand);
                    }
                }
            }
            // Other CPU reductions may have independently checked a parent.
            if (req.activity.best.load(Acquire) as usize) < best.len()
                && let Some(v) = req.activity.best_model()
                && v.len() < best.len()
                && req.input.verified(&v)
            {
                *best = v;
            }
            let mut reseed = best.len() < previous;
            if reseed {
                local_population = None;
                lns_jumps.clear();
                last = Instant::now();
                if best.len() <= req.target {
                    break;
                }
                if active {
                    bridge.submit(TaskKind::Root, best.clone());
                }
                anchors.insert(best.clone());
            }
            if active
                && let Some(banned) = bridge.exclusions()
                && banned != anchors.excluded
            {
                anchors.excluded = banned;
                reseed = true;
            }

            // Seven groups out of eight are reserved for the original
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
                        checks.submit(task.seed.clone())?;
                    }
                    reseed |= anchors.insert(task.seed);
                } else {
                    subtask = Some(task);
                }
            }

            // Inject verified SAT-LNS cross-component rewrites directly into
            // the lagging cohort so the GPU immediately explores the new basin.
            if subtask.is_none()
                && root.complement.is_empty()
                && since_migration >= 4
                && last.elapsed() >= Duration::from_millis(160)
                && let Some(jump) = lns_jumps.pop_front()
                && jump.len() <= root.width
                && req.input.verified(&jump)
            {
                let (worst, _) = lagging_group(&root.records, best.len());
                let count = WARPS / GROUPS;
                let mut starts = vec![jump, best.clone()];
                root.replace(
                    &stream,
                    worst * count..(worst + 1) * count,
                    &mut starts,
                    &mut rng,
                )?;
                exploring = Some(worst);
                refresh = Instant::now();
                since_migration = 0;
            }

            // Retain full search diversity in both the warmup and the
            // boundary race. Never replace a scheduled bridge subproblem.
            if subtask.is_none()
                && root.complement.is_empty()
                && root.width > 32
                && last.elapsed() >= Duration::from_millis(240)
                && refresh.elapsed() >= Duration::from_millis(240)
                && req.budget.until.saturating_duration_since(Instant::now())
                    >= Duration::from_millis(100)
            {
                let mut fresh = crate::seeds::refresh(req.input, rng.next_u64());
                fresh.retain(|v| v.len() <= root.width);
                for v in &fresh {
                    ensure!(req.input.verified(v), "invalid restart decomposition");
                    if v.len() < best.len() {
                        checks.submit(v.clone())?;
                    }
                }
                // Once `best` is well below the from-scratch portfolio rank,
                // keep 3/4 of refreshes anchored near `best` via verified
                // Aut(T) conjugations and controlled plus perturbations, while
                // keeping 1/4 fresh from scratch for long-range diversity.
                let min_fresh = fresh.iter().map(Vec::len).min().unwrap_or(usize::MAX);
                if explorer % 4 != 3 && best.len() + 2 < min_fresh {
                    let cap = (best.len() + 3).min(root.width);
                    let mut blended = Vec::new();
                    for _ in 0..4 {
                        if let Some(c) = sym::conjugate(&sym_actions, best, &mut rng)
                            && c.len() <= root.width
                            && req.input.verified(&c)
                        {
                            blended.push(c);
                        }
                    }
                    for _ in 0..6 {
                        let base = if !blended.is_empty() && rng.coin() {
                            blended[rng.below(blended.len())].as_slice()
                        } else {
                            best.as_slice()
                        };
                        if let Some(p) = plus_perturb(base, cap, &mut rng)
                            && req.input.verified(&p)
                        {
                            if p.len() < best.len() {
                                checks.submit(p.clone())?;
                            }
                            blended.push(p);
                        }
                    }
                    if let Some(p) = fresh.first().filter(|v| v.len() <= best.len() + 8) {
                        blended.push(p.clone());
                    }
                    if !blended.is_empty() {
                        blended.sort_by_cached_key(|v| (v.len(), scheme_weight(v)));
                        fresh = blended;
                    }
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
                    let starts = anchors.starts(req, best, !reseed, checks)?;
                    root.migrate(&stream, starts, group, &mut rng)?;
                    since_migration = 0;
                    rotate += 1;
                }
            }
            // Sample a new sub-sum every cycle. Once the parent improves,
            // never continue a window with an obsolete complementary sum.
            let start = local_start(best.len());
            let slot = batch % CYCLE;
            let local =
                subtask.is_none() && slot >= start && last.elapsed() >= Duration::from_millis(160);
            let (pop, kind, target) = if local {
                if slot == start || local_population.is_none() {
                    let (sample, rest) = select_local_window(
                        best, LOCAL_TERMS, &mut rng, req.activity.analysis.as_ref(),
                    );
                    if let Some(pop) = &mut local_population {
                        // Replace all walks and the complementary terms
                        // together. The register width is unchanged.
                        pop.complement.clear();
                        pop.replace(&stream, 0..WARPS, &mut [sample], &mut rng)?;
                        pop.complement = rest;
                    } else {
                        let mut pop = Population::new(&stream, vec![sample], &mut rng, WARPS)?;
                        pop.complement = rest;
                        local_population = Some(pop);
                    }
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
            let full = matches!(kind, TaskKind::Root);
            let size = &mut steps[if local { 2 } else { usize::from(!full) }];
            // Keep auxiliary jobs and the first few descent attempts short.
            // A pair takes about 7 ms, bounding the cancellation delay.
            let paired = full
                && batch >= 4
                && req.budget.until.saturating_duration_since(Instant::now())
                    >= Duration::from_millis(10);
            counter.fetch_add(1 + u64::from(paired), Relaxed);
            let harvest = if full { &mut primary } else { &mut secondary };
            let ms = harvest.run(
                &stream,
                self,
                pop,
                &mut rng,
                *size,
                target,
                paired,
                req.activity,
            )?;
            batch += 1;
            // Keep independent step counts: a fast small job cannot inflate
            // the next root launch and delay observing cancellation.
            *size = ((*size as f32 * 3.5 / ms.max(0.01)) as u32).clamp(64, (*size * 2).min(8192));
            if req.budget.stop.load(Acquire) {
                break;
            }
            if full && let Some(guide) = &req.activity.analysis {
                pop.trace_endpoints(&stream, guide)?;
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
                checks.submit(pop.read_best(&stream, index)?)?;
            } else if (local && batch % CYCLE == CYCLE * 3 / 4)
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
                    if let Some(guide) = &req.activity.analysis
                        && v.len() == best.len()
                    {
                        guide.observe_cuda(&v);
                    }
                    if anchors.insert(v.clone()) {
                        if v.len() == best.len() && check_entries(req.input, &v) {
                            req.activity.publish(&v);
                        }
                        if active {
                            bridge.submit(kind, v);
                        }
                    }
                }
            }
        }
        Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sudriter_core::{TensorF2, generate};

    #[test]
    fn local_walks_keep_full_exploration_and_bridge_slots() {
        for rank in 1..=MAX_WIDTH {
            let start = local_start(rank);
            assert!(start >= CYCLE / 4);
            assert_eq!(
                start < CYCLE,
                (LOCAL_TERMS + 1..=2 * LOCAL_TERMS).contains(&rank)
            );
            assert_ne!(start % 8, 7);
            if start == CYCLE / 4 {
                assert!(3 * rank <= 4 * LOCAL_TERMS);
            }
        }
        assert_eq!(local_start(LOCAL_TERMS + 1), CYCLE / 4);
        assert_eq!(local_start(LOCAL_TERMS * 2), CYCLE / 2);
    }

    #[test]
    fn local_window_preserves_multiset_and_couples_factors() {
        let mut rng = Rng::new(0x1234_5678);
        for t in [generate::mm(3, 3, 4).unwrap(), generate::ss(4).unwrap()] {
            let terms = t.terms();
            let mut expected = terms.clone();
            expected.sort_unstable();
            let mut shared_pairs = 0usize;
            for _ in 0..32 {
                let (sample, rest) = select_local_window(&terms, LOCAL_TERMS, &mut rng, None);
                assert_eq!(sample.len(), LOCAL_TERMS);
                assert_eq!(sample.len() + rest.len(), terms.len());
                let mut combined = sample.clone();
                combined.extend_from_slice(&rest);
                combined.sort_unstable();
                assert_eq!(combined, expected);
                for i in 0..sample.len() {
                    for j in (i + 1)..sample.len() {
                        if (0..3).any(|a| sample[i][a] == sample[j][a]) {
                            shared_pairs += 1;
                        }
                    }
                }
            }
            assert!(shared_pairs > 0);
        }
    }

    #[test]
    fn anchors_enforces_diversity_without_blocking_better_rank() {
        let mut anchors = Anchors::default();
        let base: Vec<Term> = (0..10).map(|i| [1 << i, 1, i + 1]).collect();
        assert!(anchors.insert(base.clone()));
        assert!(!anchors.insert(base.iter().copied().rev().collect()));
        // 1-flip neighbor differs in 2 terms on each side (sym_diff == 4 < 8).
        let mut one_flip = base.clone();
        one_flip[0][1] = 2;
        one_flip[1][1] = 2;
        assert_eq!(sym_diff(&sorted_copy(&base), &sorted_copy(&one_flip)), 4);
        assert!(!anchors.insert(one_flip));
        // Distant equal-rank scheme differs in 4 terms on each side (sym_diff == 8).
        let mut distant = base.clone();
        for item in distant.iter_mut().take(4) {
            item[1] = 3;
        }
        assert_eq!(sym_diff(&sorted_copy(&base), &sorted_copy(&distant)), 8);
        assert!(anchors.insert(distant));
        // Strictly lower rank is always admitted even when close to a higher rank.
        let lower = base[..9].to_vec();
        assert!(anchors.insert(lower));
    }

    fn sorted_copy(v: &[Term]) -> Vec<Term> {
        let mut s = v.to_vec();
        s.sort_unstable();
        s
    }

    #[test]
    fn plus_perturb_preserves_tensor_and_respects_bound() {
        let mut rng = Rng::new(0xfeed_face);
        for t in [generate::mm(3, 3, 3).unwrap(), generate::ss(4).unwrap()] {
            let base = t.terms();
            let mut produced = 0usize;
            for _ in 0..16 {
                if let Some(p) = plus_perturb(&base, base.len() + 3, &mut rng) {
                    assert!(p.len() <= base.len() + 3);
                    assert!(check_entries(&t, &p));
                    produced += 1;
                }
            }
            assert!(produced > 0);
        }
    }

    #[test]
    #[ignore = "requires a CUDA device"]
    fn cross_slot_reshuffle_moves_terms_and_preserves_multiset() -> Result<()> {
        let gpu = Cuda::open(0)?;
        let stream = gpu.ctx.new_stream()?;
        let mut rng = Rng::new(0x5107);
        for (width, slots, steps) in [(64usize, 2usize, 512u32), (128usize, 4usize, 1024u32)] {
            // Full capacity with all factors distinct in every mode: flips
            // always miss, group_reduce cannot fire, and plus is blocked by
            // `rank == S * 32`. Only `Walk::reshuffle` can move any term.
            let initial: Vec<Term> = (1..=width as u32).map(|k| [k, k, k]).collect();
            let mut expected = initial.clone();
            expected.sort_unstable();
            let warps = 32usize;
            let mut records = vec![0u32; warps * RECORD];
            let mut rows = vec![0u32; warps * width * 3];
            initialize(&mut rows, &mut records, width, &mut [initial], &mut rng);
            let current = stream.clone_htod(&rows)?;
            let best = stream.clone_dtod(&current)?;
            let state = stream.clone_htod(&records)?;
            let history = persistence::allocate(&stream, warps)?;
            let mut pop = Population {
                trails: Default::default(),
                current,
                best,
                state,
                history,
                records,
                staging: rows,
                width,
                complement: Vec::new(),
            };
            assert_eq!(pop.width, width);
            let before = stream.clone_dtoh(&pop.current)?;
            // Warp 3 has plateau = 2048 (> steps), so it never reloads `best`
            // on stall during this launch; all movement is purely `reshuffle`.
            const TRACK_WARP: usize = 3;
            let mut start_slot = std::collections::HashMap::<Term, usize>::new();
            let track_before = &before[TRACK_WARP * width * 3..(TRACK_WARP + 1) * width * 3];
            for (slot, chunk) in track_before.as_chunks::<96>().0.iter().enumerate() {
                for lane in 0..32 {
                    start_slot.insert([chunk[lane], chunk[32 + lane], chunk[64 + lane]], slot);
                }
            }
            pop.launch(&stream, &gpu, steps, rng.next_u64() as u32, 0)?;
            stream.memcpy_dtoh(&pop.state, &mut pop.records)?;
            let after = stream.clone_dtoh(&pop.current)?;
            let mut seen_dest_slots = vec![false; slots];
            for (w, row) in after.chunks_exact(width * 3).enumerate() {
                let rec = &pop.records[w * RECORD..];
                assert_eq!(rec[0] as usize, width, "rank corrupted in warp {w}");
                assert_eq!(rec[3], 0, "unexpected flip in warp {w}");
                let mut got = unpack(row, width)?;
                got.sort_unstable();
                assert_eq!(got, expected, "term multiset corrupted in warp {w}");
                if w == TRACK_WARP {
                    for (slot, chunk) in row.as_chunks::<96>().0.iter().enumerate() {
                        for lane in 0..32 {
                            let term = [chunk[lane], chunk[32 + lane], chunk[64 + lane]];
                            if start_slot[&term] == 0 {
                                seen_dest_slots[slot] = true;
                            }
                        }
                    }
                }
            }
            assert!(
                seen_dest_slots.iter().all(|&s| s),
                "width {width}: terms from slot 0 did not reach all slots: {seen_dest_slots:?}"
            );
        }
        Ok(())
    }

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
    fn paired_harvest_matches_one_continuous_walk_and_counts_each_flip_once() -> Result<()> {
        let gpu = Cuda::open(0)?;
        let stream = gpu.ctx.new_stream()?;
        let seed = generate::mm(3, 3, 4)?.terms();
        let make = || Population::new(&stream, vec![seed.clone()], &mut Rng::new(1), 16);
        let mut once = make()?;
        let mut paired = make()?;
        let a = Activity::default();
        let mut harvest = Harvest::new(&gpu, 16)?;
        let mut rng = Rng::new(2);
        let nonce = rng.clone().next_u64() as u32;
        once.launch(&stream, &gpu, 1024, nonce, 0)?;
        stream.memcpy_dtoh(&once.state, &mut once.records)?;
        harvest.run(&stream, &gpu, &mut paired, &mut rng, 512, 0, true, &a)?;
        assert_eq!(paired.records, once.records);
        assert_eq!(a.gpu_batches.load(Relaxed), 2);
        let expected: u64 = once
            .records
            .as_chunks::<RECORD>()
            .0
            .iter()
            .map(|w| u64::from(w[3]))
            .sum();
        assert!(expected > 0);
        assert_eq!(a.gpu_flips.load(Relaxed), expected);
        // A fresh pair at an already met target must clear the old count.
        harvest.run(
            &stream,
            &gpu,
            &mut paired,
            &mut rng,
            512,
            seed.len(),
            true,
            &a,
        )?;
        assert!(
            paired
                .records
                .as_chunks::<RECORD>()
                .0
                .iter()
                .all(|w| w[3] == 0)
        );
        assert_eq!(a.gpu_flips.load(Relaxed), expected);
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
