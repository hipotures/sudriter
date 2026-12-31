//! One independent mailbox per direction of the boundary race. Entries are
//! search hints only. A dropped or duplicate hint never proves an exclusion.
use crate::Activity;
use crossbeam_queue::ArrayQueue;
use serde::Serialize;
use std::{
    collections::VecDeque,
    hash::{DefaultHasher, Hash, Hasher},
    sync::{
        Mutex, OnceLock,
        atomic::{
            AtomicBool, AtomicU64,
            Ordering::{AcqRel, Acquire, Relaxed, Release},
        },
    },
    time::{Duration, Instant},
};
use sudriter_core::{TensorF2, Term};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum TaskKind {
    #[cfg_attr(not(any(feature = "cuda", test)), allow(dead_code))]
    Root,
    Residual(Term),
    Quotient(usize),
}

pub(crate) struct DeviceTask {
    pub tensor: TensorF2,
    pub seed: Vec<Term>,
    pub target: usize,
    pub kind: TaskKind,
}

// Each mailbox has one producer and one consumer. The sequence number
// publishes a slot and also prevents a consumer from taking an entry that
// was replaced while it scanned priorities. Neither end waits for the other.
const EMPTY: u64 = 0;
const CLAIMED: u64 = 1;
const SLOTS: usize = 64;
struct Slot<T> {
    seq: AtomicU64,
    score: AtomicU64,
    fingerprint: AtomicU64,
    item: ArrayQueue<T>,
}

struct Mailbox<T> {
    slots: OnceLock<Box<[Slot<T>]>>,
    next: AtomicU64,
    turns: AtomicU64,
    pending: AtomicU64,
}

impl<T> Default for Mailbox<T> {
    fn default() -> Self {
        Self {
            slots: OnceLock::new(),
            next: AtomicU64::new(2),
            turns: AtomicU64::new(0),
            pending: AtomicU64::new(0),
        }
    }
}

impl<T> Mailbox<T> {
    // Warmup and CPU-only runs need no candidate or task storage.
    fn slots(&self) -> &[Slot<T>] {
        self.slots.get_or_init(|| {
            (0..SLOTS)
                .map(|_| Slot {
                    seq: AtomicU64::new(EMPTY),
                    score: AtomicU64::new(0),
                    fingerprint: AtomicU64::new(0),
                    item: ArrayQueue::new(1),
                })
                .collect()
        })
    }

    fn reset(&self) {
        let Some(slots) = self.slots.get() else {
            return;
        };
        for slot in slots.iter() {
            let _ = slot.item.pop();
            slot.seq.store(EMPTY, Relaxed);
        }
        self.next.store(2, Relaxed);
        self.turns.store(0, Relaxed);
        self.pending.store(0, Relaxed);
    }

    fn send(&self, value: T, score: u64, fingerprint: u64) -> bool {
        let mut free = None;
        let mut worst = None;
        let mut last = (score, u64::MAX);
        for slot in self.slots() {
            let seq = slot.seq.load(Acquire);
            if seq == EMPTY {
                free = Some((slot, seq));
            } else if seq != CLAIMED {
                if slot.fingerprint.load(Relaxed) == fingerprint {
                    return false;
                }
                let key = (slot.score.load(Relaxed), seq);
                if key > last {
                    last = key;
                    worst = Some((slot, seq));
                }
            }
        }
        let Some((slot, seq)) = free.or(worst) else {
            return false;
        };
        if slot
            .seq
            .compare_exchange(seq, CLAIMED, AcqRel, Relaxed)
            .is_err()
        {
            return false;
        }
        let _ = slot.item.force_push(value);
        if seq == EMPTY {
            self.pending.fetch_add(1, Relaxed);
        }
        slot.score.store(score, Relaxed);
        slot.fingerprint.store(fingerprint, Relaxed);
        slot.seq.store(self.next.fetch_add(1, Relaxed), Release);
        true
    }

    fn pop(&self) -> Option<T> {
        if self.pending.load(Relaxed) == 0 {
            return None;
        }
        // Reserve every eighth selection for the oldest pending proposal.
        let fair = self.turns.load(Relaxed) % 8 == 7;
        let mut best = None;
        let mut first = (u64::MAX, u64::MAX);
        for slot in self.slots() {
            let seq = slot.seq.load(Acquire);
            if seq <= CLAIMED {
                continue;
            }
            let key = (if fair { 0 } else { slot.score.load(Relaxed) }, seq);
            if key < first {
                first = key;
                best = Some(slot);
            }
        }
        let slot = best?;
        slot.seq
            .compare_exchange(first.1, CLAIMED, AcqRel, Relaxed)
            .ok()?;
        let item = slot.item.pop();
        self.pending.fetch_sub(1, Relaxed);
        slot.seq.store(EMPTY, Release);
        self.turns.fetch_add(1, Relaxed);
        item
    }
}

// Vectors are bounded by the packed input shape. Keep smaller gaps first
// for GPU tasks, then rank, then total factor weight. Sorting only changes
// summand order, which has no effect on a decomposition over F2.
fn priority(kind: TaskKind, terms: &mut [Term], gap: usize) -> (u64, u64) {
    terms.sort_unstable();
    let mut hash = DefaultHasher::new();
    kind.hash(&mut hash);
    terms.hash(&mut hash);
    let nnz: u64 = terms
        .iter()
        .flatten()
        .map(|x| u64::from(x.count_ones()))
        .sum();
    let score = (gap.min(65535) as u64) << 48
        | (terms.len().min(65535) as u64) << 32
        | nnz.min(u32::MAX.into());
    (score, hash.finish())
}

pub(crate) struct Bridge {
    active: AtomicBool,
    tasks: Mailbox<DeviceTask>,
    candidates: Mailbox<(TaskKind, Vec<Term>)>,
    masks: ArrayQueue<[Vec<u32>; 3]>,
    cpu: Mutex<Track>,
    gpu: Mutex<Track>,
}

impl Default for Bridge {
    fn default() -> Self {
        Self {
            active: AtomicBool::new(false),
            tasks: Mailbox::default(),
            candidates: Mailbox::default(),
            masks: ArrayQueue::new(1),
            cpu: Mutex::default(),
            gpu: Mutex::default(),
        }
    }
}

impl Bridge {
    // The race owns both endpoints. Reset between scoped worker generations
    // so old quotient IDs and exclusions cannot escape their target.
    pub(crate) fn begin(&self) {
        self.tasks.reset();
        self.candidates.reset();
        let _ = self.masks.pop();
        let now = Instant::now();
        for track in [&self.cpu, &self.gpu] {
            *track.lock().unwrap() = Track {
                origin: Some(now),
                ..Track::default()
            };
        }
        self.active.store(true, Release);
    }

    pub(crate) fn end(&self) {
        self.active.store(false, Release);
        let now = Instant::now();
        for track in [&self.cpu, &self.gpu] {
            track.lock().unwrap().end = Some(now);
        }
    }

    pub(crate) fn active(&self) -> bool {
        self.active.load(Acquire)
    }

    pub(crate) fn offer(&self, mut task: DeviceTask) -> bool {
        if !self.active() {
            return false;
        }
        let gap = task
            .target
            .saturating_sub(*task.tensor.dims.iter().max().unwrap());
        let (score, key) = priority(task.kind, &mut task.seed, gap);
        self.tasks.send(task, score, key)
    }

    #[cfg(any(feature = "cuda", test))]
    pub(crate) fn try_task(&self) -> Option<DeviceTask> {
        self.active().then(|| self.tasks.pop()).flatten()
    }

    #[cfg(any(feature = "cuda", test))]
    pub(crate) fn submit(&self, kind: TaskKind, mut terms: Vec<Term>) {
        if self.active() {
            let (score, key) = priority(kind, &mut terms, 0);
            self.candidates.send((kind, terms), score, key);
        }
    }

    pub(crate) fn receive(&self) -> Option<(TaskKind, Vec<Term>)> {
        self.active().then(|| self.candidates.pop()).flatten()
    }

    pub(crate) fn ban(&self, mut masks: [Vec<u32>; 3]) {
        if self.active() {
            for axis in &mut masks {
                axis.sort_unstable();
                axis.dedup();
            }
            let _ = self.masks.force_push(masks);
        }
    }

    #[cfg(any(feature = "cuda", test))]
    pub(crate) fn exclusions(&self) -> Option<[Vec<u32>; 3]> {
        self.active().then(|| self.masks.pop()).flatten()
    }
}

// Timing is independent of the Visualis heartbeat. Each engine writes its
// own track. A reader joins the two series only when producing diagnostics.
const HISTORY: u64 = 3600;
// At most 8 MiB of interval storage per engine even for very short jobs.
const MAX_INTERVALS: usize = 1 << 20;
const SECOND: u64 = 1_000_000_000;

#[derive(Clone, Default)]
struct Track {
    origin: Option<Instant>,
    end: Option<Instant>,
    bins: VecDeque<Bin>,
    first_retained: u64,
    capacity: usize,
}

#[derive(Clone, Default)]
struct Bin {
    second: u64,
    // Sorted, disjoint, half-open intervals in nanoseconds within this second.
    spans: Vec<(u32, u32)>,
    truncated: bool,
    work: u64,
    rules: u64,
}

impl Bin {
    // CPU workers may complete in any order. Merge their measured activity
    // into a union before comparing with the independent CUDA timeline.
    fn add(&mut self, a: u32, b: u32) {
        if a >= b {
            return;
        }
        let i = self.spans.partition_point(|&(_, end)| end < a);
        if self.spans.get(i).is_none_or(|&(start, _)| start > b) {
            if self.spans.len() == MAX_INTERVALS {
                self.truncated = true;
                return;
            }
            self.spans.insert(i, (a, b));
            return;
        }
        let mut hi = self.spans[i].1.max(b);
        let mut j = i + 1;
        while j < self.spans.len() && self.spans[j].0 <= hi {
            hi = hi.max(self.spans[j].1);
            j += 1;
        }
        self.spans[i] = (self.spans[i].0.min(a), hi);
        if j > i + 1 {
            self.spans.drain(i + 1..j);
        }
    }
}

impl Track {
    fn discard_oldest(&mut self) {
        let bin = self.bins.pop_front().unwrap();
        self.first_retained = bin.second + 1;
        self.capacity -= bin.spans.capacity();
    }

    fn record(&mut self, start: Instant, end: Instant, work: u64, rules: u64) {
        let Some(origin) = self.origin else { return };
        if self.end.is_some() || end <= origin || end < start {
            return;
        }
        let from = start.saturating_duration_since(origin).as_nanos() as u64;
        let to = end.duration_since(origin).as_nanos() as u64;
        let last = to.saturating_sub(1) / SECOND;
        let oldest = self
            .bins
            .back()
            .map_or(last, |s| s.second.max(last))
            .saturating_sub(HISTORY - 1)
            .max(self.first_retained);
        while self.bins.front().is_some_and(|s| s.second < oldest) {
            self.discard_oldest();
        }
        for second in (from / SECOND).min(last).max(oldest)..=last {
            let idx = if self.bins.back().is_some_and(|s| s.second == second) {
                self.bins.len() - 1
            } else {
                let i = self.bins.partition_point(|s| s.second < second);
                if self.bins.get(i).is_none_or(|s| s.second != second) {
                    self.bins.insert(
                        i,
                        Bin {
                            second,
                            ..Bin::default()
                        },
                    );
                }
                i
            };
            let bin = &mut self.bins[idx];
            let base = second * SECOND;
            let a = from.saturating_sub(base) as u32;
            let b = (to - base).min(SECOND) as u32;
            let capacity = bin.spans.capacity();
            bin.add(a, b);
            self.capacity += bin.spans.capacity() - capacity;
            // A long-running operation contributes work exactly once.
            if second == last {
                bin.work = bin.work.saturating_add(work);
                bin.rules = bin.rules.saturating_add(rules);
            }
            while self.capacity > MAX_INTERVALS && self.bins.len() > 1 {
                self.discard_oldest();
            }
        }
    }

    fn at(&self, second: u64) -> Option<&Bin> {
        self.bins
            .get(self.bins.binary_search_by_key(&second, |s| s.second).ok()?)
    }
}

#[derive(Serialize, Debug)]
pub struct Window {
    pub start_ms: f64,
    pub end_ms: f64,
    pub cpu_start_ms: Option<f64>,
    pub cpu_end_ms: Option<f64>,
    pub gpu_start_ms: Option<f64>,
    pub gpu_end_ms: Option<f64>,
    pub duration_ns: u64,
    pub cpu_busy_ns: u64,
    pub gpu_busy_ns: u64,
    pub overlap_ns: u64,
    pub leading_gap_ns: u64,
    pub trailing_gap_ns: u64,
    pub max_gap_ns: u64,
    pub truncated: bool,
    pub flips: u64,
    pub nodes: u64,
    pub rules: u64,
}

impl Window {
    fn from_tracks(second: u64, elapsed: Duration, cpu: &Track, gpu: &Track) -> Self {
        let c = cpu.at(second);
        let g = gpu.at(second);
        let cpu_spans = c.map_or(&[][..], |v| v.spans.as_slice());
        let gpu_spans = g.map_or(&[][..], |v| v.spans.as_slice());
        let duration_ns = (elapsed.as_nanos() as u64)
            .saturating_sub(second * SECOND)
            .min(SECOND);
        let busy =
            |spans: &[(u32, u32)]| -> u64 { spans.iter().map(|&(a, b)| u64::from(b - a)).sum() };
        let mut pair = (cpu_spans.first(), gpu_spans.first());
        let mut overlap_ns = 0;
        let mut leading_gap_ns = duration_ns;
        let mut max_gap_ns = 0;
        let mut cursor = 0;
        // Intersect both unions in linear time. Each nanosecond contributes
        // at most once irrespective of the number of active Rayon workers.
        let (mut i, mut j) = (0, 0);
        while let (Some(a), Some(b)) = (cpu_spans.get(i), gpu_spans.get(j)) {
            let lo = u64::from(a.0.max(b.0));
            let hi = u64::from(a.1.min(b.1));
            if lo < hi {
                if overlap_ns == 0 {
                    leading_gap_ns = lo;
                    pair = (Some(a), Some(b));
                }
                overlap_ns += hi - lo;
                max_gap_ns = max_gap_ns.max(lo - cursor);
                cursor = hi;
            }
            i += usize::from(a.1 <= b.1);
            j += usize::from(b.1 <= a.1);
        }
        let trailing_gap_ns = duration_ns.saturating_sub(cursor);
        let start_ms = (second * 1000) as f64;
        let ms = |x: u32| start_ms + f64::from(x) / 1e6;
        Self {
            start_ms,
            end_ms: (start_ms + 1000.).min(elapsed.as_secs_f64() * 1000.),
            cpu_start_ms: pair.0.map(|s| ms(s.0)),
            cpu_end_ms: pair.0.map(|s| ms(s.1)),
            gpu_start_ms: pair.1.map(|s| ms(s.0)),
            gpu_end_ms: pair.1.map(|s| ms(s.1)),
            duration_ns,
            cpu_busy_ns: busy(cpu_spans),
            gpu_busy_ns: busy(gpu_spans),
            overlap_ns,
            leading_gap_ns,
            trailing_gap_ns,
            max_gap_ns: max_gap_ns.max(trailing_gap_ns),
            truncated: c.is_some_and(|b| b.truncated) || g.is_some_and(|b| b.truncated),
            flips: g.map_or(0, |s| s.work),
            nodes: c.map_or(0, |s| s.work),
            rules: c.map_or(0, |s| s.rules),
        }
    }
}

impl Activity {
    pub(crate) fn mark_cpu(&self, start: Instant, end: Instant, nodes: u64, rules: u64) {
        if self.bridge.active() {
            self.bridge
                .cpu
                .lock()
                .unwrap()
                .record(start, end, nodes, rules);
        }
    }

    #[cfg(feature = "cuda")]
    pub(crate) fn mark_gpu(&self, start: Instant, end: Instant, flips: u64) {
        if self.bridge.active() {
            self.bridge.gpu.lock().unwrap().record(start, end, flips, 0);
        }
    }

    /// One row per retained second. Busy times and overlap cover the union
    /// of CPU tasks and host-observed GPU launch-to-sync intervals. The
    /// latter include driver overhead. They do not measure device occupancy.
    /// Timestamps witness the first intersecting pair when one exists.
    pub fn race_windows(&self) -> Vec<Window> {
        let cpu = self.bridge.cpu.lock().unwrap().clone();
        let Some(origin) = cpu.origin else {
            return vec![];
        };
        let gpu = self.bridge.gpu.lock().unwrap().clone();
        let elapsed = cpu
            .end
            .unwrap_or_else(Instant::now)
            .saturating_duration_since(origin);
        let end = (elapsed.as_nanos() as u64).div_ceil(SECOND);
        let start = end
            .saturating_sub(HISTORY)
            .max(cpu.first_retained)
            .max(gpu.first_retained);
        (start..end)
            .map(|s| Window::from_tracks(s, elapsed, &cpu, &gpu))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn channels_are_scoped_to_one_race_and_coalesce_support_masks() {
        let q = Bridge::default();
        let task = || DeviceTask {
            tensor: TensorF2::zero([3, 3, 3]),
            seed: vec![],
            target: 4,
            kind: TaskKind::Quotient(9),
        };
        assert!(!q.offer(task()));
        q.begin();
        assert!(q.offer(task()));
        assert!(!q.offer(task()));
        assert_eq!(q.try_task().unwrap().kind, TaskKind::Quotient(9));
        q.ban([vec![1], vec![], vec![]]);
        q.ban([vec![1023, 1, 1], vec![], vec![16]]);
        assert_eq!(q.exclusions(), Some([vec![1, 1023], vec![], vec![16]]));
        assert!(q.exclusions().is_none());

        assert!(q.offer(task()));
        q.submit(TaskKind::Root, vec![[2, 1, 1]]);
        q.ban([vec![2], vec![], vec![]]);
        q.end();
        q.begin();
        assert!(q.try_task().is_none());
        assert!(q.receive().is_none());
        assert!(q.exclusions().is_none());
    }

    #[test]
    fn deduplication_preserves_task_identity_and_favors_sparse_terms() {
        let q = Bridge::default();
        q.begin();
        let a = [1, 2, 4];
        let b = [4, 2, 1];
        q.submit(TaskKind::Root, vec![b, a]);
        q.submit(TaskKind::Root, vec![a, b]);
        q.submit(TaskKind::Quotient(7), vec![a, b]);
        q.submit(TaskKind::Residual(a), vec![[3, 3, 3]]);
        q.submit(TaskKind::Quotient(3), vec![a]);
        assert_eq!(q.receive().unwrap().0, TaskKind::Quotient(3));
        assert_eq!(q.receive().unwrap().0, TaskKind::Residual(a));
        assert_eq!(q.receive().unwrap().0, TaskKind::Root);
        assert_eq!(q.receive().unwrap().0, TaskKind::Quotient(7));
        assert!(q.receive().is_none());
    }

    #[test]
    fn pressure_keeps_better_proposals_and_serves_an_old_job() {
        let q = Bridge::default();
        q.begin();
        q.submit(TaskKind::Root, vec![[7; 3]; 3]);
        for i in 0..SLOTS {
            q.submit(TaskKind::Quotient(i), vec![[2; 3]; 2]);
        }
        // The large proposal was evicted. Submit a sparse proposal, then
        // flood the queue with work of equal quality.
        q.submit(TaskKind::Root, vec![[1; 3]]);
        assert_eq!(q.receive().unwrap().0, TaskKind::Root);
        for i in 0..6 {
            q.submit(TaskKind::Quotient(i + SLOTS), vec![[4; 3]]);
            assert_eq!(q.receive().unwrap().0, TaskKind::Quotient(i + SLOTS));
        }
        q.submit(TaskKind::Root, vec![[1; 3]]);
        assert_eq!(q.receive().unwrap().0, TaskKind::Quotient(0));
        assert_eq!(q.receive().unwrap().0, TaskKind::Root);
        assert_eq!(std::iter::from_fn(|| q.receive()).count(), SLOTS - 2);
    }

    #[test]
    fn time_windows_split_work_once_and_never_fill_idle_gaps() {
        let origin = Instant::now();
        let mut cpu = Track {
            origin: Some(origin),
            ..Track::default()
        };
        let mut gpu = cpu.clone();
        let at = |ms| origin + Duration::from_millis(ms);
        cpu.record(at(10), at(20), 8, 24);
        cpu.record(at(950), at(1030), 2, 11);
        gpu.record(at(40), at(900), 300, 0);
        gpu.record(at(1010), at(1060), 800, 0);
        let elapsed = Duration::from_millis(1060);
        let first = Window::from_tracks(0, elapsed, &cpu, &gpu);
        assert_eq!((first.nodes, first.rules, first.flips), (8, 24, 300));
        assert_eq!(first.overlap_ns, 0);
        assert_eq!(first.max_gap_ns, SECOND);
        assert!(first.cpu_end_ms.unwrap() < first.gpu_start_ms.unwrap());
        let next = Window::from_tracks(1, elapsed, &cpu, &gpu);
        assert_eq!((next.nodes, next.rules, next.flips), (2, 11, 800));
        assert_eq!(next.cpu_start_ms, Some(1000.));
        assert!(next.cpu_end_ms.unwrap() > next.gpu_start_ms.unwrap());
        assert_eq!(next.end_ms, 1060.);
        assert_eq!(next.duration_ns, 60_000_000);
        assert_eq!(next.overlap_ns, 20_000_000);
        assert_eq!(next.leading_gap_ns, 10_000_000);
        assert_eq!(next.trailing_gap_ns, 30_000_000);
        assert_eq!(next.max_gap_ns, 30_000_000);
    }

    #[test]
    fn overlapping_workers_count_wall_time_once_and_preserve_subsecond_gaps() {
        let origin = Instant::now();
        let mut cpu = Track {
            origin: Some(origin),
            ..Track::default()
        };
        let mut gpu = cpu.clone();
        let at = |ns| origin + Duration::from_nanos(ns);
        // Two worker intervals joined by a third, followed by isolated work.
        for (lo, hi) in [
            (5000, 9000),
            (1000, 3000),
            (2000, 6000),
            (8000, 9000),
            (11000, 15000),
        ] {
            cpu.record(at(lo), at(hi), 1, 1);
        }
        for (lo, hi) in [(0, 2000), (3000, 6000), (9000, 11000), (13500, 16000)] {
            gpu.record(at(lo), at(hi), 1, 0);
        }
        let row = Window::from_tracks(0, Duration::from_secs(1), &cpu, &gpu);
        assert_eq!(row.nodes, 5);
        assert_eq!(row.cpu_busy_ns, 12000);
        assert_eq!(row.gpu_busy_ns, 9500);
        assert_eq!(row.overlap_ns, 5500);
        assert_eq!(row.leading_gap_ns, 1000);
        assert_eq!(row.trailing_gap_ns, SECOND - 15000);
        assert_eq!(row.max_gap_ns, SECOND - 15000);
    }
}
