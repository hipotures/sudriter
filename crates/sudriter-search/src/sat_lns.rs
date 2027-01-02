//! Asynchronous `nodus` SAT-LNS sub-scheme polisher alongside flip-graph search.
//!
//! Discovers a local `nodus` binary at runtime (`SUDRITER_NODUS_BIN`, then
//! `../nodus/target/release/nodus`, then relative to the executable, then
//! `PATH`). If absent or explicitly disabled (`SUDRITER_NODUS_BIN=off`), spawns
//! nothing and adds zero runtime overhead. No Cargo dependency on `../nodus` is
//! required.
//!
//! Every candidate returned by `nodus` is checked against the concise sub-tensor
//! and then lifted, merged, and verified entrywise against both `TensorF2` and
//! `wide::Tensor` before touching `Activity` or `Cuda`'s anchor pool.

use crate::{Activity, Request, check_entries, rng::Rng, sym_diff_sorted};
use crossbeam_queue::ArrayQueue;
use std::{
    collections::{HashSet, VecDeque},
    fmt::Write as _,
    fs::{self, File},
    hash::{DefaultHasher, Hash, Hasher},
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::atomic::{
        AtomicBool, AtomicU64,
        Ordering::{Acquire, Relaxed, Release},
    },
    time::{Duration, Instant},
};
use sudriter_core::{TensorF2, Term, parity, wide};

const MIN_REMAINING_BUDGET: Duration = Duration::from_secs(2);
const MIN_WINDOW: usize = 7;
const MAX_WINDOW: usize = 12;
const MAX_CONCISE_DIM: usize = 8;
const MAX_CONCISE_VOL: usize = 216;
const POLL_INTERVAL: Duration = Duration::from_millis(2);
const HARD_TIMEOUT_GRACE: Duration = Duration::from_millis(75);
const MAX_SEEN_HASHES: usize = 512;
const MAX_FAILED_HASHES: usize = 2048;
const QUEUE_CAP: usize = 16;

struct BoundedHashCache {
    set: HashSet<u64>,
    order: VecDeque<u64>,
    cap: usize,
}

impl BoundedHashCache {
    fn new(cap: usize) -> Self {
        Self {
            set: HashSet::new(),
            order: VecDeque::new(),
            cap,
        }
    }

    fn contains(&self, h: u64) -> bool {
        self.set.contains(&h)
    }

    fn insert(&mut self, h: u64) -> bool {
        if self.cap == 0 || !self.set.insert(h) {
            return false;
        }
        self.order.push_back(h);
        while self.order.len() > self.cap {
            if let Some(old) = self.order.pop_front() {
                self.set.remove(&old);
            }
        }
        true
    }

    fn clear(&mut self) {
        self.set.clear();
        self.order.clear();
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.set.len()
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct WindowGate {
    // Hard minimum new pair-space directions required (0 for general anchors;
    // set to 3 only for anchors with a proved distance-2 obstruction).
    min_new_dirs: usize,
}

impl WindowGate {
    fn reduce_gap(dims: [usize; 3], sub_k: usize) -> isize {
        let c_dim = dims[0].max(dims[1]).max(dims[2]);
        sub_k.saturating_sub(1) as isize - c_dim as isize
    }

    fn rewrite_gap(dims: [usize; 3], sub_k: usize) -> isize {
        let c_dim = dims[0].max(dims[1]).max(dims[2]);
        sub_k as isize - c_dim as isize
    }

    fn allows_reduce(self, dims: [usize; 3], sub_k: usize) -> bool {
        Self::reduce_gap(dims, sub_k) >= self.min_new_dirs as isize
    }

    fn allows_rewrite(self, dims: [usize; 3], sub_k: usize) -> bool {
        let vol = dims[0] * dims[1] * dims[2];
        vol <= MAX_CONCISE_VOL
            && Self::rewrite_gap(dims, sub_k) >= self.min_new_dirs.max(2) as isize
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum WindowDecision {
    Accept,
    Oversize,
    FailedPeel,
    LowGap,
}

fn classify_window(sub: &SubProblem, sub_k: usize, gate: WindowGate) -> WindowDecision {
    if sub.is_zero() || sub.orig_compact.len() < sub_k {
        return WindowDecision::Accept;
    }
    let dims = sub.compact.dims;
    let [a, b, c] = dims;
    let vol = a * b * c;
    let lb = a.max(b).max(c);
    if lb <= MAX_CONCISE_DIM && vol <= MAX_CONCISE_VOL {
        return if gate.allows_reduce(dims, sub_k) || gate.allows_rewrite(dims, sub_k) {
            WindowDecision::Accept
        } else {
            WindowDecision::LowGap
        };
    }
    if vol > 384 {
        return WindowDecision::Oversize;
    }
    if sub_k <= 1 || !gate.allows_reduce(dims, sub_k) {
        return WindowDecision::LowGap;
    }
    let (res, peeled, _) = peel_rank1_slices(&sub.compact, sub_k - 1);
    let [ra, rb, rc] = res.dims;
    if res.bits.iter().all(|&x| x == 0)
        || (!peeled.is_empty()
            && ra.max(rb).max(rc) <= MAX_CONCISE_DIM
            && ra * rb * rc <= MAX_CONCISE_VOL)
    {
        WindowDecision::Accept
    } else {
        WindowDecision::FailedPeel
    }
}

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SolverOutcome {
    Sat,
    Unsat,
    Unknown,
    Timeout,
    Cancelled,
}

#[derive(Default)]
pub(crate) struct Stats {
    pub attempted: AtomicU64,
    pub sat_reduce: AtomicU64,
    pub unsat_reduce: AtomicU64,
    pub timeout_reduce: AtomicU64,
    pub reductions: AtomicU64,
    pub sat_rewrite: AtomicU64,
    pub unsat_rewrite: AtomicU64,
    pub timeout_rewrite: AtomicU64,
    pub jumps: AtomicU64,
    pub skipped_window: AtomicU64,
    pub reject_duplicate: AtomicU64,
    pub reject_failed_cache: AtomicU64,
    pub reject_oversize: AtomicU64,
    pub reject_failed_peel: AtomicU64,
    pub reject_low_gap: AtomicU64,
    pub rejected_verify: AtomicU64,
    pub solver_timeout: AtomicU64,
    pub solver_unknown: AtomicU64,
    pub solver_cancelled: AtomicU64,
    pub vol_sum: AtomicU64,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct StatsSnapshot {
    pub attempted: u64,
    pub sat_reduce: u64,
    pub unsat_reduce: u64,
    pub timeout_reduce: u64,
    pub reductions: u64,
    pub sat_rewrite: u64,
    pub unsat_rewrite: u64,
    pub timeout_rewrite: u64,
    pub jumps: u64,
    pub skipped_window: u64,
    pub reject_duplicate: u64,
    pub reject_failed_cache: u64,
    pub reject_oversize: u64,
    pub reject_failed_peel: u64,
    pub reject_low_gap: u64,
    pub rejected_verify: u64,
    pub solver_timeout: u64,
    pub solver_unknown: u64,
    pub solver_cancelled: u64,
    pub vol_sum: u64,
}

impl Stats {
    fn snapshot(&self) -> StatsSnapshot {
        StatsSnapshot {
            attempted: self.attempted.load(Relaxed),
            sat_reduce: self.sat_reduce.load(Relaxed),
            unsat_reduce: self.unsat_reduce.load(Relaxed),
            timeout_reduce: self.timeout_reduce.load(Relaxed),
            reductions: self.reductions.load(Relaxed),
            sat_rewrite: self.sat_rewrite.load(Relaxed),
            unsat_rewrite: self.unsat_rewrite.load(Relaxed),
            timeout_rewrite: self.timeout_rewrite.load(Relaxed),
            jumps: self.jumps.load(Relaxed),
            skipped_window: self.skipped_window.load(Relaxed),
            reject_duplicate: self.reject_duplicate.load(Relaxed),
            reject_failed_cache: self.reject_failed_cache.load(Relaxed),
            reject_oversize: self.reject_oversize.load(Relaxed),
            reject_failed_peel: self.reject_failed_peel.load(Relaxed),
            reject_low_gap: self.reject_low_gap.load(Relaxed),
            rejected_verify: self.rejected_verify.load(Relaxed),
            solver_timeout: self.solver_timeout.load(Relaxed),
            solver_unknown: self.solver_unknown.load(Relaxed),
            solver_cancelled: self.solver_cancelled.load(Relaxed),
            vol_sum: self.vol_sum.load(Relaxed),
        }
    }
}

fn format_stats(s: &StatsSnapshot) -> String {
    let avg_vol = if s.attempted > 0 {
        s.vol_sum / s.attempted
    } else {
        0
    };
    format!(
        "sat-lns: attempted={} skipped={} avg_vol={} reject(duplicate={},failed_cache={},oversize={},failed_peel={},low_gap={},verify={}) reduce(sat={},unsat={},timeout={},landed={}) rewrite(sat={},unsat={},timeout={},jumps={}) solver(timeout={},unknown={},cancelled={})",
        s.attempted,
        s.skipped_window,
        avg_vol,
        s.reject_duplicate,
        s.reject_failed_cache,
        s.reject_oversize,
        s.reject_failed_peel,
        s.reject_low_gap,
        s.rejected_verify,
        s.sat_reduce,
        s.unsat_reduce,
        s.timeout_reduce,
        s.reductions,
        s.sat_rewrite,
        s.unsat_rewrite,
        s.timeout_rewrite,
        s.jumps,
        s.solver_timeout,
        s.solver_unknown,
        s.solver_cancelled,
    )
}

fn is_executable(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// Discover the `nodus` CLI binary without adding a Cargo dependency.
/// Search order:
/// 1. `SUDRITER_NODUS_BIN` (`off`/`none`/`0`/`false` disables SAT-LNS).
/// 2. `../nodus/target/release/nodus` relative to the working directory.
/// 3. Relative to the running executable (`<dir>/nodus` or `<root>/../nodus/target/release/nodus`).
/// 4. `nodus` on `PATH`.
pub(crate) fn discover_nodus_bin() -> Option<PathBuf> {
    if let Some(raw) = std::env::var_os("SUDRITER_NODUS_BIN") {
        let s = raw.to_string_lossy();
        let trimmed = s.trim();
        if !trimmed.is_empty() {
            if matches!(
                trimmed.to_ascii_lowercase().as_str(),
                "0" | "off" | "none" | "false"
            ) {
                return None;
            }
            let p = PathBuf::from(trimmed);
            return is_executable(&p).then_some(p);
        }
    }

    let sibling = PathBuf::from("../nodus/target/release/nodus");
    if is_executable(&sibling) {
        return Some(sibling);
    }

    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let beside = dir.join("nodus");
        if is_executable(&beside) {
            return Some(beside);
        }
        // `<repo>/target/{release,debug}/sudriter` -> `<repo>/../nodus/target/release/nodus`
        if let Some(repo_parent) = dir.parent().and_then(Path::parent).and_then(Path::parent) {
            let rel = repo_parent.join("nodus/target/release/nodus");
            if is_executable(&rel) {
                return Some(rel);
            }
        }
    }

    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join("nodus");
            if is_executable(&cand) {
                return Some(cand);
            }
        }
    }
    None
}

fn apply_map(rows: &[u32], x: u32) -> u32 {
    rows.iter()
        .enumerate()
        .fold(0u32, |acc, (i, &r)| acc | (parity(r, x) << i))
}

/// Exact coordinate-slice basis for one mode of `t`.
/// `selected` has length `r_a` (each a unit bit `1 << p_m`) and defines the
/// forward projection `R_a`. `lift` has length `dims[a]` and defines the
/// right-inverse lift `L_a` satisfying `R_a ∘ L_a = id` and `L(R(t)) = t`.
fn mode_basis(t: &TensorF2, axis: usize) -> (Vec<u32>, Vec<u32>) {
    let u = t.permute([axis, (axis + 1) % 3, (axis + 2) % 3]);
    let [n, rows, _] = u.dims;
    let mut piv: Vec<Option<(Vec<u32>, u32)>> = vec![None; 32 * rows];
    let mut selected = Vec::new();
    let mut back = Vec::with_capacity(n);
    for (i, slice) in u.bits.chunks_exact(rows).enumerate() {
        let mut row = slice.to_vec();
        let mut coeff = 0u32;
        while let Some(j) = row.iter().position(|&v| v != 0) {
            let k = j * 32 + row[j].trailing_zeros() as usize;
            if let Some((p_row, p_coeff)) = &piv[k] {
                for (dst, &src) in row.iter_mut().zip(p_row) {
                    *dst ^= src;
                }
                coeff ^= p_coeff;
            } else {
                let bit = 1u32 << selected.len();
                selected.push(1u32 << i);
                piv[k] = Some((row, coeff ^ bit));
                coeff = bit;
                break;
            }
        }
        back.push(coeff);
    }
    (selected, back)
}

fn minimal_dims(terms: &[Term]) -> [usize; 3] {
    let mut dims = [1usize; 3];
    for t in terms {
        for a in 0..3 {
            if t[a] != 0 {
                let need = (32 - t[a].leading_zeros()) as usize;
                dims[a] = dims[a].max(need);
            }
        }
    }
    dims
}

/// Concise projection of a `k`-term sub-scheme together with the exact linear
/// maps needed to lift any solution back to the full tensor space.
#[derive(Clone, Debug)]
pub(crate) struct SubProblem {
    pub compact: TensorF2,
    pub selected: [Vec<u32>; 3],
    pub lift: [Vec<u32>; 3],
    pub orig_compact: Vec<Term>,
    pub rest: Vec<Term>,
    pub orig_full: Vec<Term>,
}

impl SubProblem {
    pub(crate) fn project(full: &[Term], indices: &[usize]) -> Self {
        let mut chosen = vec![false; full.len()];
        for &idx in indices {
            chosen[idx] = true;
        }
        let mut sub_terms = Vec::with_capacity(indices.len());
        let mut rest = Vec::with_capacity(full.len().saturating_sub(indices.len()));
        for (i, &t) in full.iter().enumerate() {
            if chosen[i] {
                sub_terms.push(t);
            } else {
                rest.push(t);
            }
        }
        let mut orig_full = full.to_vec();
        orig_full.sort_unstable();

        let dims = minimal_dims(&sub_terms);
        let mut raw = TensorF2::zero(dims);
        for &t in &sub_terms {
            raw.add(t);
        }
        if raw.bits.iter().all(|&x| x == 0) {
            return Self {
                compact: TensorF2::zero([1, 1, 1]),
                selected: std::array::from_fn(|_| Vec::new()),
                lift: std::array::from_fn(|a| vec![0; dims[a]]),
                orig_compact: Vec::new(),
                rest,
                orig_full,
            };
        }
        let axes: [_; 3] = std::array::from_fn(|a| mode_basis(&raw, a));
        let cdims = axes.each_ref().map(|(sel, _)| sel.len());
        let mut compact = TensorF2::zero(cdims);
        for (i, &x) in axes[0].0.iter().enumerate() {
            let row = x.trailing_zeros() as usize * raw.dims[1];
            for (j, &y) in axes[1].0.iter().enumerate() {
                let v = raw.bits[row + y.trailing_zeros() as usize];
                compact.bits[i * cdims[1] + j] = apply_map(&axes[2].0, v);
            }
        }
        let selected = axes.each_ref().map(|(sel, _)| sel.clone());
        let lift = axes.map(|(_, back)| back);
        let mut orig_compact: Vec<Term> = sub_terms
            .iter()
            .filter_map(|&t| {
                let ct: Term = std::array::from_fn(|a| apply_map(&selected[a], t[a]));
                (!ct.contains(&0)).then_some(ct)
            })
            .collect();
        orig_compact.sort_unstable();
        orig_compact.dedup();
        Self {
            compact,
            selected,
            lift,
            orig_compact,
            rest,
            orig_full,
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.selected[0].is_empty()
    }

    pub(crate) fn lift_term(&self, t: Term) -> Term {
        std::array::from_fn(|a| apply_map(&self.lift[a], t[a]))
    }

    pub(crate) fn lift_and_merge(&self, compact_terms: &[Term]) -> Vec<Term> {
        let mut out = self.rest.clone();
        for &ct in compact_terms {
            let lifted = self.lift_term(ct);
            if !lifted.contains(&0) {
                out.push(lifted);
            }
        }
        crate::seeds::compress(out)
    }
}

fn verify_full(t: &TensorF2, wide_t: &wide::Tensor, cand: &[Term]) -> bool {
    if !check_entries(t, cand) {
        return false;
    }
    let wide_cand: Vec<wide::Term> = cand.iter().map(|w| w.map(u128::from)).collect();
    wide::check_entries(wide_t, &wide_cand)
}

/// Choose a `k`-term factor-coupled cluster minimizing active coordinate span
/// so the resulting concise sub-tensor stays compact for CDCL.
fn select_coupled_window(
    terms: &[Term],
    k: usize,
    rng: &mut Rng,
    guide: Option<&crate::analysis::Guide>,
) -> Vec<usize> {
    let n = terms.len();
    if n <= k {
        return (0..n).collect();
    }
    let mut chosen = vec![false; n];
    let mut selected = guide
        .and_then(|g| g.window(terms, k, rng, true))
        .unwrap_or_else(|| Vec::with_capacity(k));
    if selected.is_empty() {
        // Prefer starting at a term that shares at least one factor with another term.
        let mut start = rng.below(n);
        for _ in 0..8 {
            let cand = rng.below(n);
            if (0..3).any(|a| {
                terms
                    .iter()
                    .enumerate()
                    .any(|(j, w)| j != cand && w[a] == terms[cand][a])
            }) {
                start = cand;
                break;
            }
        }
        selected.push(start);
    }
    let mut active = [0; 3];
    for &i in &selected {
        chosen[i] = true;
        for (x, y) in active.iter_mut().zip(terms[i]) {
            *x |= y;
        }
    }
    let sample_mode = rng.below(10);

    while selected.len() < k {
        let mut best_j = None;
        let mut best_key = (usize::MAX, usize::MAX, usize::MAX);
        // Randomly probe a subset on larger schemes so clusters stay diverse.
        let stride = if n > 48 { 2 } else { 1 };
        let offset = rng.below(n);
        for step in (0..n).step_by(stride) {
            let j = (offset + step) % n;
            if chosen[j] {
                continue;
            }
            let w = terms[j];
            let shared = (0..3)
                .filter(|&a| selected.iter().any(|&i| terms[i][a] == w[a]))
                .count();
            if sample_mode < 7 && shared == 0 && best_key.0 == 0 {
                continue;
            }
            let added_bits: usize = (0..3)
                .map(|a| (w[a] & !active[a]).count_ones() as usize)
                .sum();
            let tie = rng.below(1024);
            let key = if sample_mode < 5 {
                // Prioritize multi-factor closures, then fewest new coordinate bits.
                (3 - shared, added_bits, tie)
            } else {
                // Aggressively minimize concise coordinate span for fast CDCL solves.
                (added_bits, 3 - shared, tie)
            };
            if key < best_key {
                best_key = key;
                best_j = Some(j);
            }
        }
        let Some(j) = best_j else {
            break;
        };
        chosen[j] = true;
        selected.push(j);
        for a in 0..3 {
            active[a] |= terms[j][a];
        }
    }
    selected.sort_unstable();
    selected
}

struct CnfBuilder {
    nvars: i32,
    buf: String,
    nclauses: usize,
}

impl CnfBuilder {
    fn new() -> Self {
        Self {
            nvars: 0,
            buf: String::with_capacity(64 * 1024),
            nclauses: 0,
        }
    }

    fn next_var(&mut self) -> i32 {
        self.nvars = self.nvars.checked_add(1).expect("CNF variable overflow");
        self.nvars
    }

    fn clause(&mut self, lits: &[i32]) {
        for &l in lits {
            let _ = write!(self.buf, "{l} ");
        }
        self.buf.push_str("0\n");
        self.nclauses += 1;
    }

    fn and_gate(&mut self, a: i32, b: i32) -> i32 {
        let z = self.next_var();
        self.clause(&[-z, a]);
        self.clause(&[-z, b]);
        self.clause(&[-a, -b, z]);
        z
    }

    /// Emit exact parity clauses using 3-var (4-clause) XOR chains so `nodus`'s
    /// Gear-2 XOR extractor recovers Gauss-Jordan equations cleanly.
    fn xor_eq(&mut self, xs: &[i32], rhs: bool) {
        debug_assert!(!xs.is_empty());
        let mut cur = xs.to_vec();
        let mut scratch = [0i32; 4];
        while cur.len() > 4 {
            let a1 = cur[0];
            let a2 = cur[1];
            let z = self.next_var();
            let vs = [a1, a2, z];
            for mask in 0u8..8 {
                if mask.count_ones() & 1 != 0 {
                    for i in 0..3 {
                        scratch[i] = if (mask >> i) & 1 != 0 {
                            -vs[i]
                        } else {
                            vs[i]
                        };
                    }
                    self.clause(&scratch[..3]);
                }
            }
            cur.remove(0);
            cur[0] = z;
        }
        let k = cur.len();
        let want = u32::from(rhs);
        for mask in 0u8..(1u8 << k) {
            if mask.count_ones() & 1 != want {
                for i in 0..k {
                    scratch[i] = if (mask >> i) & 1 != 0 {
                        -cur[i]
                    } else {
                        cur[i]
                    };
                }
                self.clause(&scratch[..k]);
            }
        }
    }

    /// Enforce that at least `min_replaced` terms from `forbid` are absent
    /// from the solution (sound one-way implication: `match -> kept`,
    /// `sum(kept) <= forbid.len() - min_replaced`).
    fn forbid_overlap(&mut self, tvars: &[[Vec<i32>; 3]], forbid: &[Term], min_replaced: usize) {
        if forbid.is_empty() || min_replaced == 0 {
            return;
        }
        let min_rep = min_replaced.min(forbid.len());
        let max_kept = forbid.len() - min_rep;
        let mut kept = Vec::with_capacity(forbid.len());
        let mut eq_lits = Vec::new();
        let mut clause = Vec::new();
        for ft in forbid {
            let mut slot_eqs = Vec::with_capacity(tvars.len());
            for slot in tvars {
                eq_lits.clear();
                for (a, vars) in slot.iter().enumerate() {
                    for (bi, &v) in vars.iter().enumerate() {
                        eq_lits.push(if (ft[a] >> bi) & 1 != 0 { v } else { -v });
                    }
                }
                let s = self.next_var();
                // Sufficient direction: if slot == ft then s must be true.
                clause.clear();
                for &l in &eq_lits {
                    clause.push(-l);
                }
                clause.push(s);
                self.clause(&clause);
                slot_eqs.push(s);
            }
            let km = self.next_var();
            for &s in &slot_eqs {
                self.clause(&[-s, km]);
            }
            kept.push(km);
        }
        if max_kept == 0 {
            for &km in &kept {
                self.clause(&[-km]);
            }
            return;
        }
        let n = kept.len();
        let mut s = Vec::with_capacity(n);
        for _ in 0..n {
            let row: Vec<i32> = (0..max_kept).map(|_| self.next_var()).collect();
            s.push(row);
        }
        self.clause(&[-kept[0], s[0][0]]);
        for j in 1..max_kept {
            self.clause(&[-s[0][j]]);
        }
        for i in 1..n {
            self.clause(&[-kept[i], s[i][0]]);
            self.clause(&[-s[i - 1][0], s[i][0]]);
            for j in 1..max_kept {
                self.clause(&[-kept[i], -s[i - 1][j - 1], s[i][j]]);
                self.clause(&[-s[i - 1][j], s[i][j]]);
            }
            self.clause(&[-kept[i], -s[i - 1][max_kept - 1]]);
        }
    }

    fn finish_to_file(&self, path: &Path) -> std::io::Result<()> {
        let f = File::create(path)?;
        let mut w = BufWriter::new(f);
        writeln!(w, "p cnf {} {}", self.nvars, self.nclauses)?;
        w.write_all(self.buf.as_bytes())?;
        w.flush()
    }
}

fn encode_tensor_cnf(
    t: &TensorF2,
    r: usize,
    allow_zero: bool,
    forbid: &[Term],
    min_replaced: usize,
) -> (CnfBuilder, Vec<[Vec<i32>; 3]>) {
    let mut b = CnfBuilder::new();
    let tvars: Vec<[Vec<i32>; 3]> = (0..r)
        .map(|_| std::array::from_fn(|a| (0..t.dims[a]).map(|_| b.next_var()).collect()))
        .collect();
    if !allow_zero {
        for slot in &tvars {
            for vars in slot {
                b.clause(vars);
            }
        }
    }
    // Lexicographic ordering breaks the r! permutation symmetry soundly even
    // with the symmetric overlap-blocking constraint.
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for pair in tvars.windows(2) {
        xs.clear();
        ys.clear();
        for a in 0..3 {
            xs.extend_from_slice(&pair[0][a]);
            ys.extend_from_slice(&pair[1][a]);
        }
        let mut equal: Option<i32> = None;
        for (&x, &y) in xs.iter().zip(&ys) {
            if let Some(e) = equal {
                b.clause(&[-e, -x, y]);
            } else {
                b.clause(&[-x, y]);
            }
            let q = b.next_var();
            if let Some(e) = equal {
                b.clause(&[-e, x, y, q]);
                b.clause(&[-e, -x, -y, q]);
            } else {
                b.clause(&[x, y, q]);
                b.clause(&[-x, -y, q]);
            }
            equal = Some(q);
        }
    }
    let [da, db, dc] = t.dims;
    let mut pairs = Vec::with_capacity(r);
    let mut prods = Vec::with_capacity(r);
    for i in 0..da {
        for j in 0..db {
            pairs.clear();
            for slot in &tvars {
                pairs.push(b.and_gate(slot[0][i], slot[1][j]));
            }
            let entry = t.bits[i * db + j];
            for k in 0..dc {
                prods.clear();
                for (&p, slot) in pairs.iter().zip(&tvars) {
                    prods.push(b.and_gate(p, slot[2][k]));
                }
                b.xor_eq(&prods, (entry >> k) & 1 != 0);
            }
        }
    }
    b.forbid_overlap(&tvars, forbid, min_replaced);
    (b, tvars)
}

/// Peeling a rank-1 coordinate slice `e_i ⊗ y ⊗ z` reduces one mode dimension
/// by at least 1 and decreases the remaining term budget by 1. This is strictly
/// constructive (100% sound for SAT; never used to claim global UNSAT).
fn peel_rank1_slices(t: &TensorF2, cap: usize) -> (TensorF2, Vec<Term>, [Vec<u32>; 3]) {
    let mut cur = t.clone();
    let mut cur_lift: [Vec<u32>; 3] = std::array::from_fn(|a| (0..t.dims[a]).map(|i| 1 << i).collect());
    let mut peeled = Vec::new();
    let mut rem_cap = cap;

    'outer: while rem_cap > 0 {
        for axis in 0..3 {
            let order = [axis, (axis + 1) % 3, (axis + 2) % 3];
            let u = cur.permute(order);
            let [da, db, _] = u.dims;
            for i in 0..da {
                let slice = &u.bits[i * db..(i + 1) * db];
                let Some(&z) = slice.iter().find(|&&v| v != 0) else {
                    continue;
                };
                if slice.iter().any(|&v| v != 0 && v != z) {
                    continue;
                }
                let y = slice
                    .iter()
                    .enumerate()
                    .fold(0u32, |m, (j, &v)| m | (u32::from(v != 0) << j));
                let mut local = [0u32; 3];
                local[axis] = 1 << i;
                local[order[1]] = y;
                local[order[2]] = z;
                let mut next = cur.clone();
                next.add(local);
                if next.bits.iter().all(|&x| x == 0) {
                    let lifted: Term = std::array::from_fn(|a| apply_map(&cur_lift[a], local[a]));
                    peeled.push(lifted);
                    return (TensorF2::zero([1, 1, 1]), peeled, cur_lift);
                }
                let axes: [_; 3] = std::array::from_fn(|a| mode_basis(&next, a));
                let ndims = axes.each_ref().map(|(sel, _)| sel.len());
                if ndims[0].max(ndims[1]).max(ndims[2]) >= rem_cap {
                    continue;
                }
                let mut compact = TensorF2::zero(ndims);
                for (r0, &x0) in axes[0].0.iter().enumerate() {
                    let row = x0.trailing_zeros() as usize * next.dims[1];
                    for (r1, &x1) in axes[1].0.iter().enumerate() {
                        let v = next.bits[row + x1.trailing_zeros() as usize];
                        compact.bits[r0 * ndims[1] + r1] = apply_map(&axes[2].0, v);
                    }
                }
                let lifted_peel: Term = std::array::from_fn(|a| apply_map(&cur_lift[a], local[a]));
                peeled.push(lifted_peel);
                cur_lift = std::array::from_fn(|a| {
                    axes[a]
                        .1
                        .iter()
                        .map(|&row| apply_map(&cur_lift[a], row))
                        .collect()
                });
                cur = compact;
                rem_cap -= 1;
                continue 'outer;
            }
        }
        break;
    }
    (cur, peeled, cur_lift)
}

fn solve_reduced(
    bin: &Path,
    compact: &TensorF2,
    cap: usize,
    timeout_ms: u64,
    cancel: impl Fn() -> bool,
) -> (SolverOutcome, Option<Vec<Term>>) {
    let (res, peeled, lift) = peel_rank1_slices(compact, cap);
    if res.bits.iter().all(|&x| x == 0) && peeled.len() <= cap {
        return (SolverOutcome::Sat, Some(peeled));
    }
    let use_peel = !peeled.is_empty() && cap > peeled.len();
    let (target_t, target_cap) = if use_peel {
        (&res, cap - peeled.len())
    } else {
        (compact, cap)
    };
    let (st, model) = query_nodus(bin, target_t, target_cap, true, &[], 0, timeout_ms, cancel);
    if st == SolverOutcome::Sat
        && let Some(mut terms) = model
    {
        if use_peel {
            let mut full: Vec<Term> = terms
                .into_iter()
                .map(|ct| std::array::from_fn(|a| apply_map(&lift[a], ct[a])))
                .collect();
            full.extend(peeled);
            terms = full;
        }
        if terms.len() <= cap && compact.verified(&terms) {
            return (SolverOutcome::Sat, Some(terms));
        }
        return (SolverOutcome::Unknown, None);
    }
    // If peeling failed (could be a false UNSAT when a rank-1 slice wasn't a
    // direct summand), treat UNSAT conservatively as Unknown unless unpeeled.
    let conservative = if use_peel && st == SolverOutcome::Unsat {
        SolverOutcome::Unknown
    } else {
        st
    };
    (conservative, None)
}

struct TempFile(PathBuf);
impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

struct ChildGuard(Option<Child>);
impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn parse_model(text: &str, max_var: usize) -> Option<(SolverOutcome, Vec<bool>)> {
    let mut status = None;
    let mut vals = vec![false; max_var];
    let mut seen_v = false;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("s ") {
            let tok = rest.trim();
            status = match tok {
                "SATISFIABLE" => Some(SolverOutcome::Sat),
                "UNSATISFIABLE" => Some(SolverOutcome::Unsat),
                _ => Some(SolverOutcome::Unknown),
            };
        } else if let Some(rest) = line.strip_prefix("v ") {
            seen_v = true;
            for tok in rest.split_whitespace() {
                let Ok(lit) = tok.parse::<i32>() else {
                    continue;
                };
                if lit == 0 {
                    break;
                }
                let var = lit.unsigned_abs() as usize;
                if var >= 1 && var <= max_var {
                    vals[var - 1] = lit > 0;
                }
            }
        }
    }
    let st = status?;
    if st == SolverOutcome::Sat && !seen_v {
        return Some((SolverOutcome::Unknown, Vec::new()));
    }
    Some((st, vals))
}

fn decode_terms(tvars: &[[Vec<i32>; 3]], vals: &[bool]) -> Vec<Term> {
    let mut out = Vec::with_capacity(tvars.len());
    for slot in tvars {
        let t: Term = std::array::from_fn(|a| {
            slot[a]
                .iter()
                .enumerate()
                .fold(0u32, |acc, (bi, &v)| {
                    let is_true = vals.get((v - 1) as usize).copied().unwrap_or(false);
                    acc | (u32::from(is_true) << bi)
                })
        });
        if !t.contains(&0) {
            out.push(t);
        }
    }
    out
}

fn query_nodus(
    bin: &Path,
    t: &TensorF2,
    r: usize,
    allow_zero: bool,
    forbid: &[Term],
    min_replaced: usize,
    timeout_ms: u64,
    cancel: impl Fn() -> bool,
) -> (SolverOutcome, Option<Vec<Term>>) {
    if cancel() || r == 0 || timeout_ms == 0 {
        return (SolverOutcome::Cancelled, None);
    }
    let (cnf, tvars) = encode_tensor_cnf(t, r, allow_zero, forbid, min_replaced);
    let seq = TEMP_SEQ.fetch_add(1, Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir();
    let cnf_file = TempFile(dir.join(format!("sudriter-lns-{pid}-{seq}.cnf")));
    let out_file = TempFile(dir.join(format!("sudriter-lns-{pid}-{seq}.out")));
    if cnf.finish_to_file(&cnf_file.0).is_err() {
        return (SolverOutcome::Unknown, None);
    }
    let Ok(stdout_fh) = File::create(&out_file.0) else {
        return (SolverOutcome::Unknown, None);
    };
    let mut cmd = Command::new(bin);
    cmd.arg(&cnf_file.0)
        .args([
            "--timeout-ms",
            &timeout_ms.to_string(),
            "--print-model",
            "--threads",
            "1",
            "--no-telemetry",
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::from(stdout_fh))
        .stderr(Stdio::null());
    let Ok(child) = cmd.spawn() else {
        return (SolverOutcome::Unknown, None);
    };
    let mut guard = ChildGuard(Some(child));
    let hard_deadline =
        Instant::now() + Duration::from_millis(timeout_ms) + HARD_TIMEOUT_GRACE;
    let exit_status = loop {
        if cancel() {
            return (SolverOutcome::Cancelled, None);
        }
        match guard.0.as_mut().unwrap().try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if Instant::now() >= hard_deadline {
                    return (SolverOutcome::Timeout, None);
                }
                std::thread::sleep(POLL_INTERVAL);
            }
            Err(_) => return (SolverOutcome::Unknown, None),
        }
    };
    // Child already exited; disarm guard so we don't call kill() on it.
    guard.0 = None;
    let Ok(text) = fs::read_to_string(&out_file.0) else {
        return (SolverOutcome::Unknown, None);
    };
    match exit_status.code() {
        Some(10) => {
            let max_var = cnf.nvars as usize;
            let Some((SolverOutcome::Sat, vals)) = parse_model(&text, max_var) else {
                return (SolverOutcome::Unknown, None);
            };
            let terms = decode_terms(&tvars, &vals);
            if terms.len() <= r && t.verified(&terms) {
                (SolverOutcome::Sat, Some(terms))
            } else {
                (SolverOutcome::Unknown, None)
            }
        }
        Some(20) => (SolverOutcome::Unsat, None),
        Some(0) => (SolverOutcome::Timeout, None),
        _ => (SolverOutcome::Unknown, None),
    }
}

fn sub_hash(terms: &[Term], indices: &[usize]) -> u64 {
    let mut sub: Vec<Term> = indices.iter().map(|&i| terms[i]).collect();
    sub.sort_unstable();
    let mut h = DefaultHasher::new();
    sub.hash(&mut h);
    h.finish()
}

fn timeout_for_window(k: usize, is_reduce: bool) -> u64 {
    if is_reduce {
        if k <= 8 {
            90
        } else if k <= 10 {
            150
        } else {
            220
        }
    } else if k <= 8 {
        70
    } else {
        110
    }
}

/// Active background `nodus` SAT-LNS polisher scoped to a `Cuda::drive` call.
/// Exiting `with_polisher` sets `stop`, killing any running `nodus` child
/// process within `POLL_INTERVAL`, and joins all worker threads cleanly.
fn stats_logging_enabled() -> bool {
    std::env::var_os("SUDRITER_SAT_LNS_STATS")
        .is_some_and(|v| matches!(v.to_string_lossy().trim(), "1" | "true" | "yes"))
}

/// Run `f` alongside 1–2 lightweight SAT-LNS worker threads if `nodus` is
/// available and the remaining budget exceeds `MIN_REMAINING_BUDGET`.
#[cfg_attr(not(any(feature = "cuda", test)), allow(dead_code))]
pub(crate) fn with_polisher<R>(
    req: &Request<'_>,
    initial_len: usize,
    race_active: bool,
    f: impl FnOnce(Option<&ScopedPolisher<'_>>) -> R,
) -> R {
    let Some(bin) = discover_nodus_bin() else {
        return f(None);
    };
    let remaining = req.budget.until.saturating_duration_since(Instant::now());
    if remaining <= MIN_REMAINING_BUDGET {
        return f(None);
    }
    if !req.plateau.is_zero() && req.plateau <= MIN_REMAINING_BUDGET {
        return f(None);
    }
    if initial_len <= req.target || initial_len < 4 {
        return f(None);
    }
    let cores = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let n_threads = if !race_active && cores >= 6 { 2 } else { 1 };
    let stop = AtomicBool::new(false);
    let stats = Stats::default();
    let reductions = ArrayQueue::new(QUEUE_CAP);
    let jumps = ArrayQueue::new(QUEUE_CAP);
    let wide_input: wide::Tensor = req.input.clone().into();
    let base_salt = req.activity.walk_salt ^ 0x51a7_1a55_c0de_f00d;
    let log_stats = stats_logging_enabled();

    let polisher = ScopedPolisher {
        stop: &stop,
        stats: &stats,
        reductions: &reductions,
        jumps: &jumps,
    };

    let result = std::thread::scope(|scope| {
        for worker_id in 0..n_threads {
            let bin = &bin;
            let wide_input = &wide_input;
            let polisher = &polisher;
            let salt = base_salt ^ ((worker_id as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            scope.spawn(move || {
                scoped_worker_loop(
                    bin,
                    req.input,
                    wide_input,
                    req.target,
                    &req.budget,
                    req.activity,
                    polisher,
                    salt,
                    worker_id,
                );
            });
        }
        let guard = StopOnDrop(&stop);
        let out = f(Some(&polisher));
        drop(guard);
        out
    });

    if log_stats {
        let s = stats.snapshot();
        eprintln!("{}", format_stats(&s));
    }
    result
}

struct StopOnDrop<'a>(&'a AtomicBool);
impl Drop for StopOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Release);
    }
}

pub(crate) struct ScopedPolisher<'a> {
    stop: &'a AtomicBool,
    stats: &'a Stats,
    reductions: &'a ArrayQueue<Vec<Term>>,
    jumps: &'a ArrayQueue<Vec<Term>>,
}

impl ScopedPolisher<'_> {
    #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
    pub(crate) fn drain_reductions(&self) -> Vec<Vec<Term>> {
        let mut out = Vec::new();
        while let Some(v) = self.reductions.pop() {
            out.push(v);
        }
        out
    }

    #[cfg_attr(not(feature = "cuda"), allow(dead_code))]
    pub(crate) fn drain_jumps(&self) -> Vec<Vec<Term>> {
        let mut out = Vec::new();
        while let Some(v) = self.jumps.pop() {
            out.push(v);
        }
        out
    }
}

fn select_incumbent(activity: &Activity, rng: &mut Rng) -> Option<Vec<Term>> {
    let ties = activity.tie_models();
    if ties.is_empty() {
        return activity.best_model();
    }
    Some(ties[rng.below(ties.len())].clone())
}

#[allow(clippy::too_many_arguments)]
fn scoped_worker_loop(
    bin: &Path,
    input: &TensorF2,
    wide_input: &wide::Tensor,
    target: usize,
    budget: &sudriter_core::Budget,
    activity: &Activity,
    polisher: &ScopedPolisher<'_>,
    salt: u64,
    worker_id: usize,
) {
    let mut rng = Rng::new(salt.max(1));
    let mut seen = BoundedHashCache::new(MAX_SEEN_HASHES);
    let mut failed_cache = BoundedHashCache::new(MAX_FAILED_HASHES);
    let mut last_rank = usize::MAX;
    let mut iter = 0usize;
    let gate = WindowGate::default();

    let cancel = || {
        polisher.stop.load(Acquire)
            || budget.expired()
            || (activity.best.load(Acquire) as usize) <= target
    };

    while !cancel() {
        let Some(best) = select_incumbent(activity, &mut rng) else {
            std::thread::sleep(Duration::from_millis(5));
            continue;
        };
        if best.len() <= target || best.len() < 4 {
            break;
        }
        if best.len() < last_rank {
            seen.clear();
            failed_cache.clear();
            last_rank = best.len();
        }
        let max_k = best.len().min(MAX_WINDOW);
        let min_k = best.len().min(MIN_WINDOW);
        let k = if min_k >= max_k {
            max_k
        } else {
            // Bias toward k in 7..=9 (compact sub-tensors), with 20% k in 10..=12.
            let upper = if rng.below(5) == 0 {
                max_k
            } else {
                max_k.min(9)
            };
            min_k + rng.below(upper - min_k + 1)
        };

        let mut picked = None;
        for _ in 0..16 {
            let indices = select_coupled_window(&best, k, &mut rng, activity.analysis.as_ref());
            let h = sub_hash(&best, &indices);
            if seen.contains(h) {
                polisher.stats.reject_duplicate.fetch_add(1, Relaxed);
                continue;
            }
            if failed_cache.contains(h) {
                polisher.stats.reject_failed_cache.fetch_add(1, Relaxed);
                continue;
            }
            let sub = SubProblem::project(&best, &indices);
            match classify_window(&sub, indices.len(), gate) {
                WindowDecision::Accept => {
                    picked = Some((h, indices, sub));
                    break;
                }
                WindowDecision::Oversize => {
                    polisher.stats.reject_oversize.fetch_add(1, Relaxed);
                    failed_cache.insert(h);
                }
                WindowDecision::FailedPeel => {
                    polisher.stats.reject_failed_peel.fetch_add(1, Relaxed);
                    failed_cache.insert(h);
                }
                WindowDecision::LowGap => {
                    polisher.stats.reject_low_gap.fetch_add(1, Relaxed);
                    failed_cache.insert(h);
                }
            }
        }
        let Some((h, indices, sub)) = picked else {
            polisher.stats.skipped_window.fetch_add(1, Relaxed);
            std::thread::sleep(Duration::from_millis(2));
            continue;
        };
        seen.insert(h);
        polisher.stats.attempted.fetch_add(1, Relaxed);
        polisher
            .stats
            .vol_sum
            .fetch_add((sub.compact.dims[0] * sub.compact.dims[1] * sub.compact.dims[2]) as u64, Relaxed);
        iter += 1;

        let sub_k = indices.len();
        // Fast path: zero sub-tensor or exact factor compression on the window.
        if sub.is_zero() {
            let cand = sub.rest.clone();
            if cand.len() < best.len() && verify_full(input, wide_input, &cand) {
                activity.publish(&cand);
                let _ = polisher.reductions.push(cand);
                polisher.stats.reductions.fetch_add(1, Relaxed);
            }
            continue;
        }
        let orig_sub_terms: Vec<Term> = indices.iter().map(|&i| best[i]).collect();
        let compressed_sub = crate::seeds::compress(orig_sub_terms);
        if compressed_sub.len() < sub_k {
            let mut cand = sub.rest.clone();
            cand.extend(compressed_sub);
            let cand = crate::seeds::compress(cand);
            if cand.len() < best.len() && verify_full(input, wide_input, &cand) {
                activity.publish(&cand);
                let _ = polisher.reductions.push(cand);
                polisher.stats.reductions.fetch_add(1, Relaxed);
                continue;
            }
        }
        if sub.orig_compact.len() < sub_k && sub.compact.verified(&sub.orig_compact) {
            let cand = sub.lift_and_merge(&sub.orig_compact);
            if cand.len() < best.len() && verify_full(input, wide_input, &cand) {
                activity.publish(&cand);
                let _ = polisher.reductions.push(cand);
                polisher.stats.reductions.fetch_add(1, Relaxed);
                continue;
            }
        }

        let dims = sub.compact.dims;
        let can_reduce = gate.allows_reduce(dims, sub_k);
        let can_rewrite = gate.allows_rewrite(dims, sub_k);
        let mut try_rewrite = can_rewrite && (iter + worker_id).is_multiple_of(2);
        let mut saw_failure = false;

        if can_reduce {
            let ms = timeout_for_window(sub_k, true);
            let (st, model) = solve_reduced(bin, &sub.compact, sub_k - 1, ms, cancel);
            match st {
                SolverOutcome::Sat => {
                    polisher.stats.sat_reduce.fetch_add(1, Relaxed);
                    if let Some(compact_terms) = model {
                        let cand = sub.lift_and_merge(&compact_terms);
                        if cand.len() < best.len() {
                            if verify_full(input, wide_input, &cand) {
                                activity.publish(&cand);
                                let _ = polisher.reductions.push(cand);
                                polisher.stats.reductions.fetch_add(1, Relaxed);
                                continue;
                            }
                            polisher.stats.rejected_verify.fetch_add(1, Relaxed);
                        }
                    }
                }
                SolverOutcome::Unsat => {
                    polisher.stats.unsat_reduce.fetch_add(1, Relaxed);
                    if can_rewrite {
                        try_rewrite = true;
                    } else {
                        polisher.stats.reject_low_gap.fetch_add(1, Relaxed);
                        saw_failure = true;
                    }
                }
                SolverOutcome::Timeout => {
                    polisher.stats.timeout_reduce.fetch_add(1, Relaxed);
                    polisher.stats.solver_timeout.fetch_add(1, Relaxed);
                    saw_failure = true;
                }
                SolverOutcome::Cancelled => {
                    polisher.stats.solver_cancelled.fetch_add(1, Relaxed);
                    break;
                }
                SolverOutcome::Unknown => {
                    polisher.stats.solver_unknown.fetch_add(1, Relaxed);
                    saw_failure = true;
                }
            }
        }

        if cancel() || (activity.best.load(Acquire) as usize) < best.len() {
            continue;
        }
        if try_rewrite && !sub.orig_compact.is_empty() {
            // Require sym_diff >= 8 for full rank >= 8 so Anchors::insert accepts
            // the jump directly (escaping 1-flip neighborhoods).
            let want_rep = if best.len() >= 8 { 4 } else { 2 };
            let min_rep = want_rep.min(sub.orig_compact.len());
            let min_sym = 2 * min_rep;
            let ms = timeout_for_window(sub_k, false);
            let (st, model) = query_nodus(
                bin,
                &sub.compact,
                sub_k,
                false,
                &sub.orig_compact,
                min_rep,
                ms,
                cancel,
            );
            match st {
                SolverOutcome::Sat => {
                    polisher.stats.sat_rewrite.fetch_add(1, Relaxed);
                    if let Some(compact_terms) = model {
                        let cand = sub.lift_and_merge(&compact_terms);
                        if !verify_full(input, wide_input, &cand) {
                            polisher.stats.rejected_verify.fetch_add(1, Relaxed);
                            continue;
                        }
                        if cand.len() < best.len() {
                            activity.publish(&cand);
                            let _ = polisher.reductions.push(cand);
                            polisher.stats.reductions.fetch_add(1, Relaxed);
                        } else if cand.len() == best.len() {
                            let mut sorted_cand = cand.clone();
                            sorted_cand.sort_unstable();
                            if sym_diff_sorted(&sorted_cand, &sub.orig_full) >= min_sym {
                                activity.publish(&cand);
                                if polisher.jumps.push(cand).is_ok() {
                                    polisher.stats.jumps.fetch_add(1, Relaxed);
                                }
                            }
                        }
                    }
                }
                SolverOutcome::Unsat => {
                    polisher.stats.unsat_rewrite.fetch_add(1, Relaxed);
                    saw_failure = true;
                }
                SolverOutcome::Timeout => {
                    polisher.stats.timeout_rewrite.fetch_add(1, Relaxed);
                    polisher.stats.solver_timeout.fetch_add(1, Relaxed);
                    saw_failure = true;
                }
                SolverOutcome::Cancelled => {
                    polisher.stats.solver_cancelled.fetch_add(1, Relaxed);
                    break;
                }
                SolverOutcome::Unknown => {
                    polisher.stats.solver_unknown.fetch_add(1, Relaxed);
                    saw_failure = true;
                }
            }
        } else if !can_rewrite && dims[0] * dims[1] * dims[2] <= MAX_CONCISE_VOL {
            polisher.stats.reject_low_gap.fetch_add(1, Relaxed);
        }
        if saw_failure {
            failed_cache.insert(h);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sudriter_core::generate;

    fn strassen_terms() -> Vec<Term> {
        vec![
            [0b1001, 0b1001, 0b1001],
            [0b1100, 0b0001, 0b1100],
            [0b0001, 0b1010, 0b1010],
            [0b1000, 0b0101, 0b0101],
            [0b0011, 0b1000, 0b0011],
            [0b0101, 0b0011, 0b1000],
            [0b1010, 0b1100, 0b0001],
        ]
    }

    #[test]
    fn concise_projection_and_lift_roundtrip_preserves_exact_entries() {
        let mut rng = Rng::new(0x5a71_c0de);
        for t in [
            generate::mm(2, 2, 2).unwrap(),
            generate::mm(3, 3, 4).unwrap(),
            generate::ss(4).unwrap(),
        ] {
            let wide_t: wide::Tensor = t.clone().into();
            let base = t.terms();
            for k in [7usize, 9, 12] {
                if base.len() < k {
                    continue;
                }
                let indices = select_coupled_window(&base, k, &mut rng, None);
                assert_eq!(indices.len(), k);
                let sub = SubProblem::project(&base, &indices);
                assert!(sub.compact.verified(&sub.orig_compact));
                let [a, b, c] = sub.compact.dims;
                assert!(a <= k && b <= k && c <= k);
                let lifted = sub.lift_and_merge(&sub.orig_compact);
                assert!(verify_full(&t, &wide_t, &lifted));

                // Also test lifting a random linear combination inside the span
                // by verifying L(R(sub_tensor)) == sub_tensor directly.
                let mut raw = TensorF2::zero(t.dims);
                for &i in &indices {
                    raw.add(base[i]);
                }
                let mut rebuilt = TensorF2::zero(t.dims);
                for ct in sub.compact.terms() {
                    rebuilt.add(sub.lift_term(ct));
                }
                assert_eq!(rebuilt, raw);
            }
        }
    }

    #[test]
    fn reduces_redundant_mm222_and_ten_term_subscheme_via_nodus() {
        let Some(bin) = discover_nodus_bin() else {
            eprintln!("skipping nodus test: nodus binary not found");
            return;
        };
        // (1) Standard 8-term MM 2x2x2 -> 7 terms.
        let mm222 = generate::mm(2, 2, 2).unwrap();
        let wide_mm222: wide::Tensor = mm222.clone().into();
        let std8 = mm222.terms();
        assert_eq!(std8.len(), 8);
        let sub8 = SubProblem::project(&std8, &(0..8).collect::<Vec<_>>());
        let (st, model) = query_nodus(&bin, &sub8.compact, 7, true, &[], 0, 2000, || false);
        assert_eq!(st, SolverOutcome::Sat, "expected nodus to reduce 8 -> 7");
        let lifted = sub8.lift_and_merge(&model.unwrap());
        assert_eq!(lifted.len(), 7);
        assert!(verify_full(&mm222, &wide_mm222, &lifted));

        // (2) Overlapping 10-term sub-scheme in 4x4x4 (no peeling needed) -> <= 9 terms.
        let mut t10_ov = mm222.clone();
        let mut terms10_ov = std8.clone();
        terms10_ov.push([0b0011, 0b0101, 0b1001]);
        terms10_ov.push([0b1100, 0b1010, 0b0110]);
        t10_ov.add(terms10_ov[8]);
        t10_ov.add(terms10_ov[9]);
        let wide_t10_ov: wide::Tensor = t10_ov.clone().into();
        let sub10_ov = SubProblem::project(&terms10_ov, &(0..10).collect::<Vec<_>>());
        assert_eq!(sub10_ov.compact.dims, [4, 4, 4]);
        let (st_ov, m_ov) =
            solve_reduced(&bin, &sub10_ov.compact, 9, 2000, || false);
        assert_eq!(
            st_ov,
            SolverOutcome::Sat,
            "expected nodus to reduce overlapping 10 -> <=9"
        );
        let lifted_ov = sub10_ov.lift_and_merge(&m_ov.unwrap());
        assert!(lifted_ov.len() <= 9);
        assert!(verify_full(&t10_ov, &wide_t10_ov, &lifted_ov));

        // (3) Redundant 10-term sub-scheme in 6x6x6 (rank-1 slice peeling + nodus) -> <= 9 terms.
        let mut t10 = mm222.clone();
        t10.dims = [6, 6, 6];
        t10.bits = vec![0; 36];
        let mut terms10 = std8.clone();
        terms10.push([1 << 4, 1 << 4, 1 << 4]);
        terms10.push([1 << 5, 1 << 5, 1 << 5]);
        for &term in &terms10 {
            t10.add(term);
        }
        let wide_t10: wide::Tensor = t10.clone().into();
        let sub10 = SubProblem::project(&terms10, &(0..10).collect::<Vec<_>>());
        assert_eq!(sub10.compact.dims, [6, 6, 6]);
        let (st10, m10) = solve_reduced(&bin, &sub10.compact, 9, 2000, || false);
        assert_eq!(st10, SolverOutcome::Sat, "expected nodus to reduce 10 -> <=9");
        let lifted10 = sub10.lift_and_merge(&m10.unwrap());
        assert!(lifted10.len() <= 9);
        assert!(verify_full(&t10, &wide_t10, &lifted10));
    }

    #[test]
    fn cross_component_rewrite_produces_distinct_verified_decomposition() {
        let Some(bin) = discover_nodus_bin() else {
            eprintln!("skipping nodus rewrite test: nodus binary not found");
            return;
        };
        let mm222 = generate::mm(2, 2, 2).unwrap();
        let wide_mm222: wide::Tensor = mm222.clone().into();
        let strassen = strassen_terms();
        assert!(verify_full(&mm222, &wide_mm222, &strassen));

        let sub = SubProblem::project(&strassen, &(0..7).collect::<Vec<_>>());
        let (st, model) = query_nodus(
            &bin,
            &sub.compact,
            7,
            false,
            &sub.orig_compact,
            2,
            2000,
            || false,
        );
        assert_eq!(st, SolverOutcome::Sat, "expected distinct rank-7 rewrite");
        let mut alt = sub.lift_and_merge(&model.unwrap());
        assert_eq!(alt.len(), 7);
        assert!(verify_full(&mm222, &wide_mm222, &alt));
        alt.sort_unstable();
        let diff = sym_diff_sorted(&alt, &sub.orig_full);
        assert!(diff >= 4, "expected sym_diff >= 4, got {diff}");
    }

    #[test]
    fn bounded_failed_cache_evicts_fifo_and_resets() {
        let mut cache = BoundedHashCache::new(3);
        assert!(cache.insert(10));
        assert!(cache.insert(20));
        assert!(cache.insert(30));
        assert!(!cache.insert(20));
        assert_eq!(cache.len(), 3);
        assert!(cache.insert(40));
        assert_eq!(cache.len(), 3);
        assert!(!cache.contains(10));
        assert!(cache.contains(20) && cache.contains(30) && cache.contains(40));
        cache.clear();
        assert_eq!(cache.len(), 0);
        assert!(!cache.contains(40));
    }

    #[test]
    fn span_gap_gating_rejects_full_mode_and_oversize_windows() {
        let default_gate = WindowGate::default();
        // Full-mode k=7 window ([7, 5, 5]): gap_reduce=-1, gap_rewrite=0 -> blocked.
        assert!(!default_gate.allows_reduce([7, 5, 5], 7));
        assert!(!default_gate.allows_rewrite([7, 5, 5], 7));
        // 1-direction gap k=8 window ([7, 6, 5]): reduction allowed, rewrite blocked.
        assert!(default_gate.allows_reduce([7, 6, 5], 8));
        assert!(!default_gate.allows_rewrite([7, 6, 5], 8));
        // Strassen-like k=7 window ([4, 4, 4]): both allowed.
        assert!(default_gate.allows_reduce([4, 4, 4], 7));
        assert!(default_gate.allows_rewrite([4, 4, 4], 7));
        // Proved distance-2 obstruction gate (min_new_dirs=3) blocks gap=2 rewrites and gap=2 reductions.
        let rigid_gate = WindowGate { min_new_dirs: 3 };
        assert!(!rigid_gate.allows_rewrite([5, 5, 5], 7));
        assert!(rigid_gate.allows_rewrite([4, 4, 4], 7));
        assert!(!rigid_gate.allows_reduce([6, 6, 6], 9));
        assert!(rigid_gate.allows_reduce([5, 5, 5], 9));

        // Verify classify_window on a real SS4 full-mode k=7 window and an oversize window.
        let ss4_terms: Vec<Term> = include!("../../../tests/ss4-model.json").to_vec();
        let mut rng = Rng::new(0x51a7_1a55_c0def00d ^ 0x9e37_79b9_7f4a_7c15);
        let mut saw_low_gap = false;
        let mut saw_oversize = false;
        for _ in 0..64 {
            let w7 = select_coupled_window(&ss4_terms, 7, &mut rng, None);
            let sub7 = SubProblem::project(&ss4_terms, &w7);
            if classify_window(&sub7, 7, default_gate) == WindowDecision::LowGap {
                saw_low_gap = true;
            }
            let w12 = select_coupled_window(&ss4_terms, 12, &mut rng, None);
            let sub12 = SubProblem::project(&ss4_terms, &w12);
            if classify_window(&sub12, 12, default_gate) == WindowDecision::Oversize {
                saw_oversize = true;
            }
        }
        assert!(saw_low_gap, "expected low-gap rejection on SS4 k=7 windows");
        assert!(saw_oversize, "expected oversize rejection on SS4 k=12 windows");
    }

    #[test]
    fn select_incumbent_cycles_diverse_ties_and_stats_format_splits_counters() {
        let activity = Activity::default();
        let base: Vec<Term> = (0..10).map(|i| [1 << i, 1, i + 1]).collect();
        let mut alt = base.clone();
        for item in alt.iter_mut().take(4) {
            item[1] = 2;
        }
        activity.publish(&base);
        activity.publish(&alt);
        let mut rng = Rng::new(77);
        let mut saw_base = false;
        let mut saw_alt = false;
        for _ in 0..32 {
            let pick = select_incumbent(&activity, &mut rng).unwrap();
            if pick == base {
                saw_base = true;
            } else if pick == alt {
                saw_alt = true;
            }
        }
        assert!(saw_base && saw_alt);

        let snap = StatsSnapshot {
            attempted: 4,
            skipped_window: 2,
            reject_duplicate: 11,
            reject_failed_cache: 7,
            reject_oversize: 5,
            reject_failed_peel: 13,
            reject_low_gap: 17,
            rejected_verify: 1,
            solver_timeout: 3,
            solver_unknown: 1,
            solver_cancelled: 0,
            vol_sum: 600,
            ..StatsSnapshot::default()
        };
        let line = format_stats(&snap);
        for token in [
            "duplicate=11",
            "failed_cache=7",
            "oversize=5",
            "failed_peel=13",
            "low_gap=17",
            "solver(timeout=3,unknown=1,cancelled=0)",
            "avg_vol=150",
        ] {
            assert!(line.contains(token), "missing {token} in {line}");
        }
    }

    #[test]
    fn with_polisher_skips_short_budget() {
        let t = generate::mm(2, 2, 2).unwrap();
        let req = Request {
            input: &t,
            target: 6,
            seed: None,
            workers: 1,
            budget: sudriter_core::Budget::new(100, Duration::from_millis(500)),
            plateau: Duration::ZERO,
            activity: &Activity::default(),
        };
        let terms = t.terms();
        with_polisher(&req, terms.len(), true, |p| assert!(p.is_none()));
    }

    #[test]
    fn nodus_timeout_cancels_cleanly_without_hanging() {
        let Some(bin) = discover_nodus_bin() else {
            eprintln!("skipping nodus cancel test: nodus binary not found");
            return;
        };
        let mm222 = generate::mm(2, 2, 2).unwrap();
        let flag = AtomicBool::new(true);
        let t0 = Instant::now();
        let (st, model) = query_nodus(&bin, &mm222, 6, true, &[], 0, 5000, || flag.load(Acquire));
        assert_eq!(st, SolverOutcome::Cancelled);
        assert!(model.is_none());
        assert!(t0.elapsed() < Duration::from_millis(500));
    }

    #[test]
    #[cfg(feature = "cuda")]
    #[ignore = "requires a CUDA device and nodus binary"]
    fn rtx4090_sat_lns_sanity_ss4_mm335_mm444() -> anyhow::Result<()> {
        use crate::{ConstructiveBackend, Race, cuda::Cuda};
        let gpu = Cuda::open(0)?;
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build()?;
        let cases = [
            ("SS4", generate::ss(4)?),
            ("MM 3x3x5", generate::mm(3, 3, 5)?),
            ("MM 4x4x4", generate::mm(4, 4, 4)?),
        ];
        let mode = if discover_nodus_bin().is_some() {
            "ON"
        } else {
            "OFF"
        };
        for (name, t) in cases {
            let activity = Activity::default();
            let budget = sudriter_core::Budget::new(1024, Duration::from_secs(15));
            let race = Race {
                pool: &pool,
                backend: &gpu,
                workers: 1,
                budget,
                activity: &activity,
            };
            let t0 = Instant::now();
            let seed = t.terms();
            let initial_len = seed.len();
            let out = race.warmup(&t, Some(&seed), Duration::ZERO)?;
            let elapsed = t0.elapsed().as_secs_f64();
            assert!(check_entries(&t, &out));
            let flips = activity.gpu_flips.load(Relaxed);
            let mflips = (flips as f64 / 1e6) / elapsed.max(1e-6);
            eprintln!(
                "BENCH [{mode}] {name}: {initial_len} -> {} in {elapsed:.2}s | gpu_flips={flips} ({mflips:.2} Mflips/s) | device={}",
                out.len(),
                gpu.device().unwrap_or("?")
            );
        }
        Ok(())
    }
}
