# Phase 2A.3 Implementation Spec: Multi-Depth `OrbitCover` in Frontier DAG (SDT Opcode 34)

**Goal**: Move orbit-collapsed hyperplane covers from a shallow root-only rule (`b.frontier` skips it) into the multi-depth frontier DAG so any symmetric node (depth 0, 1, 2, …) solves each symmetry orbit **once**, propagates orbit-wide blockers instantly on SAT witnesses, and emits a valid **existing SDT v2 opcode 34 (`Step::OrbitTransport`)** certificate.

- **New SDT opcodes**: **0** (reuses opcode 34, already verified in `sudriter-cert/src/orbit_transport.rs` and proven sound in `lean/Sudriter/OrbitTransport.lean` + `OrbitTransportBridge.lean`).
- **Lean 4 changes**: **0**.
- **Existing v1–v5 checkpoints & `tests/contract.rs`**: **100% backward-compatible** (`version` stays `5` when no `OrbitCover` / `GenerateOrbit` node exists; bumps to `6` only when used).

---

## 1. Exact File-by-File Changes

### 1.1 `crates/sudriter-cert/src/orbit_transport.rs`
1. **Derive serde on `Action`**:
   - Add `#[derive(serde::Serialize, serde::Deserialize)]` to `pub struct Action` (`sudriter-cert` already depends on `serde`).
2. **Expose deterministic metadata size & closure verification helpers** (zero duplicated logic between verifier and frontier):
   - Add:
     ```rust
     pub fn meta_bytes(actions: &[Action], reps: &[(u8, u32)]) -> usize {
         // mask(4) + action_count(1) + sum(3 + sum(1 + 4*len)) + rep_count(2) + 5*reps.len()
         4 + 1
             + actions
                 .iter()
                 .map(|a| 3 + a.rows.iter().map(|r| 1 + 4 * r.len()).sum::<usize>())
                 .sum::<usize>()
             + 2
             + 5 * reps.len()
     }
     ```
   - Extract `pub fn verify_cover_closure(t: &TensorF2, axis: usize, mask: u32, actions: &[Action], reps: &[(u8, u32)]) -> Result<()>` from `verify(...)`:
     - Checks `axis < 3`, `(2..=MAX_AXIS_DIM).contains(&n)`, `valid(mask, n)`, `rank(t.contraction(axis, mask)) > 0`.
     - Checks `actions.len() <= MAX_ACTIONS`, `(1..=MAX_REPS).contains(&reps.len())`, `meta_bytes(actions, reps) <= MAX_BYTES`.
     - Calls `check_action(t, action)?` for each action.
     - Checks every `(ra, rx)` in `reps` is valid, matches dim `n`, and has no duplicates.
     - Runs the exact forward-closure BFS over `actions` and ensures every `x in directions(n, mask)` is reached on `axis`.
   - Call `verify_cover_closure` inside `orbit_transport::verify(...)` (before recursively verifying `rep.proof`), AND reuse it inside `frontier/graph.rs::Snapshot::validate(...)`.

---

### 1.2 `crates/sudriter-core/src/rules/orbit_transport.rs`
1. **Safely relax `OrbitTransport::probe` without breaking `tests/contract.rs:633`** (random `10×10×16 cap=32` asserts `called == ["Concision", "Capacity", "Packing"]`):
   - Replace `s.cap <= sorted[1] + sorted[2]` at line 554 with:
     ```rust
     (s.cap <= sorted[1] + sorted[2] || has_fast_symmetry(&s.tensor))
     ```
   - Implement `pub(crate) fn has_fast_symmetry(t: &TensorF2) -> bool` (~5–80 µs, deterministic, no `Budget` required):
     1. **Pure axis permutations**: test the 5 non-identity perms in `S_3` where `t.dims[perm[d]] == t.dims[d]`. If `t.permute(perm) == *t`, return `true`. (Handles `MM 3x3x3`, `MM 4x4x4`, `SS4`, `diag` in ~5 µs.)
     2. **One elementary composite-mode block shear**: for each mode `a` with `4 <= n <= MAX_AXIS_DIM` and each divisor `m` (`2 <= m <= n/2`, `n % m == 0`), test `col_major in [false, true]` with ONLY `(i=0, j=1)`: build `m_a`, compute `s = t.map(a, &m_a)`, and test `fit_mode(&s, t, partner)` + `check_action`. Return `true` on first hit. (Handles rectangular `MM 2x3x4`, `MM 2x3x5`, `MM 2x4x4`, `MM 2x2x5` in ~30 µs.)
     3. **First equal-rank unit transposition**: for each mode `a` with `2 <= n <= 10`, find the first pair `i < j` with equal contraction rank (cap to at most 4 pairs tested), check if a partner repair or simultaneous swap preserves `t`.
     - On random `10×10×16 cap=32`: all three checks fail in <100 µs -> `OrbitTransport` remains `Skipped` (`RootAction::Filtered`), keeping `tests/contract.rs:633` 100% green while unlocking `MM 3x3x3 cap>=19`, `MM 2x4x4 cap>=17`, `MM 4x4x4 cap>=33`.
   - Keep `probe_with_budget` returning `Skip` when `b.frontier` is `true` (so the shallow root rule doesn't duplicate the frontier DAG's native `OrbitCover`!).
2. **Expose symmetry & orbit helpers to `frontier/`**:
   - Make `discover_actions(t: &TensorF2, budget: &Budget) -> Vec<Action>` `pub(crate)` (and split into `discover_fast_actions` vs full `discover_actions` with contraction-incidence `frontier::orbit::symmetries` so deep frontier nodes only pay <1 ms!).
   - Make `OrbitInfo`, `decompose_orbits`, and `nullspace_basis` `pub(crate)`.
   - Add helper `pub(crate) fn orbit_span(dims: [usize; 3], actions: &[Action], start_axis: usize, start_x: u32) -> [Vec<u32>; 3]` that runs a fast BFS from `(start_axis, start_x)` under `actions` and returns a linearly independent spanning subset per axis (at most 32 vectors/axis, bounded BFS work) — used for instant orbit-blocker propagation!

---

### 1.3 `crates/sudriter-core/src/frontier/geometry.rs`
Add `OrbitPlan` and `CoverChoice`:
```rust
#[derive(Clone, Debug)]
pub(super) struct OrbitPlan {
    pub axis: usize,
    pub h: u32,
    pub actions: Vec<sudriter_cert::orbit_transport::Action>,
    pub reps: Vec<(u8, u32)>,
}

#[derive(Clone, Debug)]
pub(super) enum CoverChoice {
    Plain(usize, u32),
    Orbit(OrbitPlan),
}
```
Implement `pub(super) fn choose_cover_or_orbit(t: &TensorF2, cap: usize, depth: usize, excluded: &[Vec<u32>; 3], blocked: &[Vec<u32>; 3], b: &Budget) -> Option<CoverChoice>`:
1. First compute `plain = choose_cover(t, cap, excluded, blocked)`.
2. Decide whether to attempt orbit compression (guided by `#12` descendant profile):
   - If `plain.is_none()`, all 3 axes are already 1D-blocked, so no 1D `OrbitCover` can exist either -> early return `None` immediately.
   - Let `raw_width = 1usize << (t.dims[plain.0] - 1)`.
   - **Target threshold**: only run orbit discovery when `t.dims.iter().any(|&n| (4..=MAX_AXIS_DIM).contains(&n))` AND `raw_width >= 8` (deep leaf-closing nodes shrink to `min_dim = 2..3` where plain cover width is only `2..4` and symmetry is already broken).
   - **Cheap O(n) unit-contraction-rank pre-screen** (~20 µs): compute distinct unit-slice contraction rank counts per axis (for each axis `a`, `distinct_ranks(a) = |{ rank(t.contraction(a, 1 << i)) : i < dims[a] }|`). Shallow symmetric MM/SS descendants retain `1..=2` distinct unit ranks on 2+ axes (`MM 2x2x5 [4,9,10]`, `MM 2x3x5 [3,8,15]`, `MM 3x3x3 [7,9,9]`, `MM 4x4x4 [15,16,16]`).
     - Run `discover_fast_actions` (pure axis swaps + composite block shears + coordinate swaps, <0.1 ms) whenever `depth <= 4` OR `has_repeated_unit_ranks(t)` (at least one axis with `dims[a] >= 4` has `distinct_ranks(a) <= dims[a] / 2`).
     - Only escalate to full `discover_actions` (including contraction-incidence `orbit::symmetries`) if `discover_fast_actions` is empty AND (`depth <= 2` || (`raw_width >= 64` && `has_repeated_unit_ranks(t)`)), under a strict sub-budget `min(remaining, if depth == 0 { 20ms } else { 3ms })`.
3. If `actions` is non-empty:
   - For each axis `a` with `(3..=MAX_AXIS_DIM).contains(&t.dims[a])` and `!blocked_axis(a)`:
     - Decompose orbits for dim `n = t.dims[a]` (cached per distinct `n` in this call).
     - **Blocked-orbit filtering**: An orbit `oid` is blocked if ANY `(oa, ox)` in `oid` is in `blocked[oa]` (fast check: build a `blocked_orbit: Vec<bool>` during BFS or by checking `blocked[oa]` membership). Collect the spanning basis of all blocked orbits on axis `a` into `eff_blocked[a]`.
     - **Excluded-orbit credit**: An orbit `oid` is *already refuted* if ANY `(oa, ox)` in `oid` is in `excluded[oa]`! If so, choose that already-refuted `(oa, ox)` as the orbit's `rep` (0 new work!). Otherwise pick `(x.count_ones(), oa, ox)` minimum (preferring `oa == a` on ties).
     - **Candidate masks `h`**:
       - For `n <= 10`: scan nonzero `h` orthogonal to `eff_blocked[a]` (via nullspace basis of `eff_blocked[a]`; if nullspace dim `k <= 10`, enumerate all `1..(1<<k)` masks; else sample units + nullspace + pairwise sums, same as `rules/orbit_transport.rs::candidate_masks`).
       - Keep masks with `rank(t.contraction(a, h)) > 0` and `hit_orbits.len() <= MAX_REPS`.
       - Score `(shape_order, open_orbits, total_reps, Reverse(contraction_rank), a, h)`.
   - Filter `actions` down to `relevant_actions` (only actions acting non-trivially on dims matching `t.dims[best.axis]`).
   - Verify `orbit_transport::meta_bytes(&relevant_actions, &reps) <= orbit_transport::MAX_BYTES`.
   - **Compression acceptance threshold**:
     - Let `raw_open` be the open directions of `plain` (and `raw_width = 1 << (t.dims[plain.0] - 1)`).
     - Return `Some(CoverChoice::Orbit(plan))` if:
       - `raw_width > MAX_COVER_CHILDREN` (plain `Step::Cover` cannot serialize `n in 12..=16`, while `OrbitTransport` can!), OR
       - `best.total_reps < raw_width` AND (`best.open_orbits < raw_open`) AND (`best.total_reps * 4 <= raw_width * 3 || raw_width - best.total_reps >= 4`).
   - Otherwise return `plain.map(|(a, h)| CoverChoice::Plain(a, h))`.

---

### 1.4 `crates/sudriter-core/src/frontier/graph.rs`
1. **Extend `Recipe` and `Phase` (append at the end for serde/bincode stability)**:
   ```rust
   pub(super) enum Recipe {
       Local(#[serde(with = "certificate_bytes")] Vec<u8>),
       Cover(usize, u32),
       Decisions(compact::Decisions),
       Paged(compact::Reference),
       OrbitCover {
           axis: usize,
           h: u32,
           actions: Vec<sudriter_cert::orbit_transport::Action>,
           reps: Vec<(u8, u32)>,
       },
   }

   pub(super) enum Phase {
       Fresh,
       Revisit,
       Generate { axis: usize, h: u32, next: u64 },
       Waiting,
       Refuted(Recipe),
       Witness(Vec<Term>, Origin),
       GenerateOrbit {
           axis: usize,
           h: u32,
           actions: Vec<sudriter_cert::orbit_transport::Action>,
           reps: Vec<(u8, u32)>,
           next: usize,
       },
   }
   ```
2. **Exact memory accounting (`Node::bytes`, `Recipe::charge`)**:
   - Define `orbit_charge(actions, reps) -> usize`: `64 + orbit_transport::meta_bytes(actions, reps) + reps.len() * 8`.
   - `Recipe::OrbitCover { actions, reps, .. }.charge()` returns `orbit_charge(actions, reps)`.
   - In `Node::bytes()`: for `Phase::GenerateOrbit { actions, reps, .. }`, add `orbit_charge(actions, reps)` to `payload` (alongside `self.witness_reserve()`). For all v1–v5 phases, `Node::bytes()` is **byte-for-byte identical**.
3. **Refutation checks & SDT cost preflight (`Snapshot`)**:
   - `orbit_cover_refuted(id, reps) -> bool`: all `&(ra, rx)` in `reps` have an edge in `nodes[id]` with `nodes[e.to].refuted()`.
   - `measure_orbit_cover(id, axis, h, actions, reps, depth) -> Result<Cost>`:
     - `let meta = orbit_transport::meta_bytes(actions, reps);`
     - `ensure!(meta <= orbit_transport::MAX_BYTES, "orbit metadata limit");`
     - `let mut total = Cost::root(2 + varint(meta) + meta);`
     - For `&(ra, rx)` in `reps`: look up `e = node.edge(ra as usize, rx)?`, add `geometry::child(&node.tensor, ra as usize, rx).1.prefix_cost()` + `self.summary(e.to, depth + 1 + prefix.0)?.cost`.
   - `orbit_cover_fits(id, axis, h, actions, reps) -> bool`: calls `measure_orbit_cover(..., 0)` + near-limit `encode` check (identical pattern to `cover_fits`).
   - `summary(id, depth)`: add arm for `Phase::Refuted(Recipe::OrbitCover { axis, h, actions, reps })` returning `Summary { cost: self.measure_orbit_cover(...)?, projection: None }`.
   - `expand(id)`: add arm calling `expand_orbit_cover(id, axis, h, actions, reps)`, which builds `Step::OrbitTransport(*axis as u8, Box::new(Witness { mask: *h, actions: actions.clone(), reps: expanded_reps }))` where each `expanded_rep` wraps `self.expand(e.to)?` with `geometry::child(&node.tensor, ra as usize, rx).1.proof(...)`.
4. **Validation (`Snapshot::validate`)**:
   - Add arms for `Phase::GenerateOrbit` and `Phase::Refuted(Recipe::OrbitCover { .. })`:
     - Verify `node.cap > 0` and `orbit_transport::verify_cover_closure(&node.tensor, *axis, *h, actions, reps)?`.
     - For `GenerateOrbit`: `ensure!(*next <= reps.len())`; verify every `(ra, rx)` in `&reps[..*next]` exists in `node.edges`.
     - For `Refuted(OrbitCover)`: verify every `(ra, rx)` in `reps` exists in `node.edges` AND `self.nodes[e.to].refuted()`.
   - Add `pub(super) fn uses_v6(&self) -> bool` returning `true` iff any node is `Phase::GenerateOrbit` or `Phase::Refuted(Recipe::OrbitCover { .. })`.

---

### 1.5 `crates/sudriter-core/src/frontier/blocks.rs`
- In `Snapshot::pack`:
  ```rust
  self.version = if self.uses_v6() {
      6
  } else if self.compact_charges {
      5
  } else {
      4
  };
  ```
- In `Snapshot::unpack_with`:
  - Change `if !matches!(self.version, 3..=5)` -> `if !matches!(self.version, 3..=6)`.
  - Change all `self.version == 5` guards (rebase, `Kind::Proof`, leaves, `self.pages.load`) to `self.version >= 5`.
- **Result**: Existing v1–v5 checkpoints unpack identically; new checkpoints without `OrbitCover` still save `version == 5` (preserving `tests/contract.rs:593`); checkpoints with `OrbitCover` save `version == 6` and resume identically.

---

### 1.6 `crates/sudriter-core/src/frontier/scheduler.rs`, `seeding.rs`, `reclaim.rs`
1. **Update `Work::Explore` / `Update::Local` (`scheduler.rs`)**:
   - Pass `depth = self.graph.nodes[0].cap.saturating_sub(node.cap)` into `Work::Explore`.
   - Call `geometry::choose_cover_or_orbit(s.tensor(), s.cap(), depth, &excluded, &feasible, &b)`.
   - Change `Update::Local`'s cover field from `Option<(usize, u32)>` to `Option<geometry::CoverChoice>`.
   - Prefetch up to 4 `Proposal`s for `CoverChoice::Orbit(plan)` using `plan.reps.iter().take(4)` (note: `Proposal` now carries `axis: usize, x: u32, tensor: TensorF2, hash: u64` so cross-axis reps work seamlessly!).
2. **Stream reps in `Scheduler::generate_orbit` (`scheduler.rs`)**:
   - Mirror `generate()`: advance `next` over `reps[next..]`, skipping reps already in `node.edges`, calling `self.connect(id, ra as usize, rx)` for one missing rep per turn + `self.inspect_child(e, exchange)`.
   - When `next == reps.len()`:
     - If `self.graph.orbit_cover_refuted(id, &reps)`:
       - If `self.graph.orbit_cover_fits(id, axis, h, &actions, &reps)`:
         `self.settle(id, Phase::Refuted(Recipe::OrbitCover { axis, h, actions, reps }))`!
       - Else increment `proof_limits`, set `Phase::Waiting`.
     - Else set `Phase::Waiting`.
3. **Instant Orbit-Blocker Propagation & Cover Invalidation (`seeding.rs`)**:
   - Extend `invalidate_direction(parent, a, x)` to handle `Phase::GenerateOrbit { axis, h, actions, reps, .. }`:
     - Clone `actions` (tiny) and compute `span = rules::orbit_transport::orbit_span(dims, &actions, a, x)`.
     - For each `(oa, ox)` in `span`, call `self.record_blocker(parent, oa, ox)`.
     - If `(a as u8, x)` is in `reps` OR any `ox in span[axis]` has `parity(h, ox) != 0`:
       - Call `self.discard_open(parent, |e| reps.contains(&(e.axis as u8, e.x)))`.
       - Increment `invalidated_covers`, set `Phase::Revisit`, reschedule `parent`!
   - In `Scheduler::new()` (resume): mirror the existing `Phase::Generate` invalidation check for `Phase::GenerateOrbit` (if any rep edge is already `Witness`, invalidate and reschedule).
   - Also keep `Scheduling::cursor` clean (or store `orbit_plan_sig: Option<(usize, u32)>` / reset cleanly when invalidated).
4. **Orbit-Collapsed `scan_root` (`scheduler.rs:1461`)**:
   - Call `choose_cover_or_orbit(&root.tensor, root.cap, 0, &cuts, &models, b)`.
   - If `CoverChoice::Orbit(plan)`:
     - Scan ONLY `plan.reps` (in chunks of 32) instead of `2^(n-1)` raw directions!
     - If all reps become `Refuted` during `scan_root` and `orbit_cover_fits`, settle root immediately with `Recipe::OrbitCover`!
     - If any rep yields a `Witness`, `propagate()` immediately runs orbit-blocker propagation and stops wasting scans on symmetric siblings!
5. **Reclaim / GC (`reclaim.rs`)**:
   - `obsolete(node)`:
     ```rust
     Phase::Refuted(Recipe::OrbitCover { reps, .. }) => node.edges.len().saturating_sub(reps.len()),
     ```
   - `compact_graph`:
     ```rust
     Phase::Refuted(Recipe::OrbitCover { reps, .. }) => {
         n.edges.retain(|e| reps.contains(&(e.axis as u8, e.x)));
     }
     ```
6. **Pressure / Trial (`scheduler.rs`)**:
   - `Scheduler::trial()`: handle `Phase::GenerateOrbit` alongside `Phase::Generate` (collect open reps on the primary axis for trial models).
   - `Scheduler::queue_gap()`: treat `Phase::GenerateOrbit` identically to `Phase::Generate`.

---

## 2. Verification & Test Plan for Phase 2A.3

1. **Unit tests in `sudriter-cert`**:
   - `verify_cover_closure` matches `verify` on positive & negative cases (missing rep, invalid action, wrong axis dim, duplicate rep, zero mask).
   - `meta_bytes(actions, reps) == w.pack_meta().unwrap().len()` exact equality test.
2. **Frontier unit tests in `sudriter-core`**:
   - **Multi-depth nested `OrbitCover`**: construct a symmetric tensor (e.g. `MM 2x3x2 cap=9` or `diag(5) cap=4` or `SS4 cap=24`) with root leaf rules bypassed (`FrontierState::run` starting from `Phase::Revisit`), verify frontier settles root via `Recipe::OrbitCover`, emits valid `Step::OrbitTransport` (opcode 34) with `reps.len() << 2^(n-1)`, and passes `sudriter_cert::verify_bytes`!
   - **Multi-depth nesting (depth >= 2)**: `Step::OrbitTransport` containing child `Step::OrbitTransport` verified end-to-end through `encode` + `verify_bytes` + `Cost` preflight (`cost.bytes + HEADER == raw`).
   - **Instant orbit-blocker invalidation**: witness on one rep of `GenerateOrbit` blocks the entire orbit in `node.blockers`, cancels open sibling reps, and switches covers cleanly.
   - **Checkpoint v5 vs v6 round-trip**:
     - Asymmetric graph saves `version == 5`.
     - Graph with `GenerateOrbit` or `OrbitCover` saves `version == 6`, packs/unpacks through `blocks.rs`, passes `validate()`, compacts cleanly in `reclaim.rs`, and resumes to completion.
   - **Root `OrbitTransport::probe` regression**:
     - `has_fast_symmetry` returns `true` for `MM 3x3x3`, `MM 2x4x4`, `MM 4x4x4`, `SS4`, `MM 2x3x4`, `MM 2x3x5`.
     - `has_fast_symmetry` returns `false` for random `10×10×16` -> `tests/contract.rs::large_root_reports_real_skips_and_rechecks_packing_on_resume` passes unchanged!
3. **Full workspace verification**: `cargo test --workspace` (0 failures) + benchmark comparison via `scratch/bench/bench_harness.py` (expect dramatic speedup on `MM 2x3x4 cap=17`, `MM 2x4x4 cap=21`, and reduced node/memory growth on symmetric frontier probes like `MM 4x4x4 cap=34` and `SS4 cap=27`).

---

## 3. Ready Hook for Phase 2B (Generalized `BranchEdge` + `SplitPlan`)

Once `@math-researcher` posts the winning universal blocked-axes rule(s), Phase 2B snaps directly onto Phase 2A.3's exact pattern:
- Reuse `discover_actions`, `orbit_span`, `verify_cover_closure`, and `Snapshot::version = 6` (or `7`).
- Add `Node::branches: Vec<BranchEdge>` (`#[serde(default, skip_serializing_if = "Vec::is_empty")]`) with strictly decreasing `cap` (`delta >= 1`) + `Phase::GenerateSplit` / `Recipe::Split`.
- Plug in `@math-researcher`'s winning mathematical rule as SDT opcode `>= 35` + Lean 4 soundness bridge (`ProofTree.cases` + `OrbitTransport.lean::map3_fits`).
