# Sudriter Solver Architecture Audit & Upgrade Plan

**Scope**: Read-only audit of `sudriter-core`, `sudriter-cert`, `sudriter-cli`, `sudriter-search`, and `lean/Sudriter/` to address:
1. Blocked 1D hyperplane `Step::Cover` axes (MM 2x2x5 cap=17, MM 3x3x3 cap=22, SS4 cap=26),
2. Root-pass rule starvation (`MixedGrid` on MM 2x3x4 cap=19) and weak `rank`-mode lower-bound progression (`PROOF >= 17` vs `FactorRankCoverage >= 22` on MM 2x3x5),
3. Multi-depth Orbit-DAG symmetry integration (currently `OrbitTransport` opcode 34 is root-only shallow rule, skipped when `b.frontier == true`),
4. Minimal vs redesign architectural path, preserving 100% backward compatibility with SDT v2 opcodes 1–34, existing Lean 4 proofs, and existing v1–v5 checkpoints.

---

## 1. Root-Cause Audit of Current Architecture

### 1.1 Why `MixedGrid` Starved MM 2x3x4 (cap=19) and Why `ROOTS` Order Is Inverted
- **Exact bug in `crates/sudriter-core/src/rules/mixed_grid.rs`**:
  - `probe_with_budget` (lines 134–138):
    ```rust
    app(self.probe(s, e) == Applicability::Run
        && ((!b.frontier && a + d <= 16) || Self::within_slice(s, b.nodes)))
    ```
  - `apply` (lines 160–164):
    ```rust
    let per_cell = if b.frontier { b.nodes / (m * n) } else { b.nodes };
    ```
  - On MM 2x3x4 (`[6, 12, 8]` -> swapped to `[6, 8, 12]`, `cap = 19`): `a = 6, b = 8, c = 12`, `a + b = 14 <= 16`, `cap = c + 7 = 19`.
  - Because `!b.frontier && a + d <= 16`, `probe_with_budget` **completely bypasses `Self::within_slice(s, b.nodes)`** (which would have rejected it: `4096 * (3937 + 32) = 16.26M >> 500k`).
  - Then `apply()` runs `m * n = 32 * 128 = 4096` cells in parallel, each invoking `Labels2A` at `deficit = (19 - 2) - 12 = 5` (5-generator partition!) first with `limit = 4096` (up to 16.7M visits), then with `limit = per_cell = b.nodes = 500,000` (up to 2.05B visits), across up to **3 plans**, with **no per-rule wall-time slice**, and with the zero-exclusion early exit (`grid.cells.iter().all(Option::is_none)`) disabled for `!b.frontier` (line 213)!
- **Inverted `ROOTS` ordering (`crates/sudriter-core/src/rules.rs`, lines 76–106)**:
  - Expensive multi-child / exponential search rules (`Multiplicity` #4, `TightCover` #5, `MixedGrid` #6, `Q4` #8, `Labels2A` #9, `Quotient` #10, `RestrictedRQ` #11) execute **BEFORE** fast algebraic / coding / spectral / LP rules (`Packing` #12 through `IntegerCuts` #26, `SharedProducts` #27, `OrbitTransport` #28)!
  - Worse, `solve_after_scan` passes the **entire** remaining wall clock `b` directly to every rule with no per-rule slice cap. One bad rule (e.g., `MixedGrid`, `TightCover`, `Labels2A`, `SharedProducts`, `OrbitTransport`) consumes 100% of the budget, starving all subsequent root rules and preventing the frontier DAG from ever starting.
- **Duplicate `packing_done` boilerplate (`rules.rs` lines 173–221)**: 15 separate `if packing_done && rule.id() == ...` statements that drift easily when adding new rules.

### 1.2 Why `rank` Mode Reports Weak Lower Bounds (`>= 17` vs `>= 22` on MM 2x3x5)
- In `crates/sudriter-cli/src/main.rs::Problem::run` (line 532), `rank` mode targets `r = best.len() - 1` (e.g. 24 on MM 2x3x5).
- Only three mechanisms ever raise `live.lower` when `cap = r` remains `Open`:
  1. Flattening rank `t.ranks().max()` (`15`),
  2. `NodeState::checked_root_lower()` — ONLY checks `Capacity` (`17`) and `Packing` (`crates/sudriter-core/src/rules/packing.rs:220`),
  3. `Problem::shared_lower()` (`crates/sudriter-cli/src/shared_products.rs`) — a one-off special case for `SharedProducts` only, paired with a bespoke `shared_bound: Option<shared_products::Bound>` field in `Checkpoint` (`resume.rs:78`).
- All other fast certified lower-bound rules (`FactorRankCoverage`, `InverseTriple`, `KoszulPacking`, `DisjointSupport`, `WeightDistribution`, `IntegerCuts`, `PuncturedCode`, `MixedDistancePacking`, `BasisPricing`, `SubcodeSpectrum`, `HigherRankPricing`, `TriplePacking`, `MultiPuncture`, `SplitCompatibility`) are only called at `cap = r = 24`. Many (like `FactorRankCoverage`, which filters `r <= ceiling + 1`) skip `cap = 24` entirely, even though they certify `cap = 21` (`rank >= 22`) in 0.54s!

### 1.3 Structural Bottlenecks in the Multi-Depth Frontier DAG (`crates/sudriter-core/src/frontier/`)
1. **Hardcoded 1D cap-1 edge invariant**:
   - `graph.rs::Edge { axis: usize, x: u32, to: Id }`
   - `Snapshot::validate` enforces `node.cap.checked_sub(1) == Some(child.cap)` and `geometry::child(&node.tensor, e.axis, e.x).0 == self.nodes[e.to].tensor` on every edge.
   - `Phase::Generate { axis, h, next }` and `Recipe::Cover(axis, h)` only stream 1D hyperplane directions (`parity(x, h) == 1`) with `<= 1024` children (`n <= 11`).
   - **Consequence**: When all 3 axes are blocked for 1D `Step::Cover` (MM 2x2x5 cap=17, MM 3x3x3 cap=22, SS4 cap=26), the frontier has zero branching moves and terminates `ProofExhausted`. It cannot host multi-drop subspace quotients (`T/U` at `cap - delta`), pair quotients (`T/(x,y)` at `cap - 2`), rank-1 subtractions (`T + u⊗v⊗w`), or multi-depth premises for `Multiplicity` / `TightCover` / `Grid` / new universal split rules.
2. **Symmetry is disconnected from frontier refutation search**:
   - `Step::OrbitTransport` (SDT opcode 34) is already verified in `sudriter-cert/src/orbit_transport.rs` and proven sound in Lean 4 (`OrbitTransport.lean`, `OrbitTransportBridge.lean`), supporting `n <= 16` and cross-axis symmetry actions (`S_3 ⋉ (GL_a × GL_b × GL_c)`).
   - Yet `rules/orbit_transport.rs` skips `b.frontier == true` and runs only as a shallow 2-level root rule (250ms per rep, no DAG caching, no parallelism across frontier nodes, no constructive/lifting integration).
   - Meanwhile `frontier` only has `--orbit-propagate` (witness/blocker propagation, disabled by default), never refutation transport or orbit-collapsed cover generation.
   - `geometry::child` only canonicalizes concision + 6 axis permutations — NOT `GL(n, F2)` symmetries. Two orbit-equivalent quotients `T/x` and `T/g(x)` have different bit representations, miss `self.index`, and are solved redundantly 10–100×.
   - Additionally, `Step::Project(a, map, child)` enforces `map.len() < t.dims[a]` (`proof.rs:248`), so SDT v2 currently lacks a general invertible `Step::Transform` (basis change) wrapper for cross-node isomorphism sharing.

---

## 2. Architectural Upgrades: Honest Evaluation & Concrete Design

### 2.1 Honest Assessment: What Truly Moves the Needle vs Incremental Tuning
| Upgrade | Truly breaks blocked-axes wall? | Impact |
|---|---|---|
| **Fix `MixedGrid` root bug + `ROOTS` tiering + per-rule budgets** | No (unblocks MM 2x3x4 root pass, prevents starvation) | **Essential quick win**: stops 100% wall-time waste on MM 2x3x4 & large probes |
| **Generic `rank`-mode lower-bound ladder + `lower_cert` in Checkpoint** | No (doesn't close exact boundary) | **High UX/reporting win**: immediately lifts MM 2x3x5 `rank` bound from `>=17` to `>=22` in <1s |
| **B1: Multi-depth `OrbitCover` in Frontier DAG (reusing SDT opcode 34)** | **Alone: NO** on totally-blocked roots (MM 2x2x5/3x3x3). **With A: YES — critical multiplier!** | **10–100× speedup** on wide/symmetric unblocked nodes (MM 2x3x4 axis B, deep subtrees, and enables A's larger branching spaces) |
| **A: Generalized Frontier Branching (`BranchEdge` + `SplitPlan` + SDT opcode >=35)** | **YES — ONLY architectural change that breaks 1D blocked-axes wall!** | Enables multi-drop subspace/contraction-surplus/pair/multiplicity/substitution splits inside the multi-depth DAG |
| **B2: Cross-node global `GL`-isomorphism dedup (`Step::Transform`)** | No (optimizes cross-parent cache hits at depth >= 2) | **Defer to Phase 3**: TI-hard in general; B1 already captures ~90% of symmetry collapse at O(1) cost |

**Core architectural thesis**: Do **NOT** rewrite `sudriter-core` / `frontier` / `sudriter-cert` from scratch. The existing single-coordinator / lock-free Rayon worker / immutable-block-paged DAG / zero-trust SDT v2 design is exceptionally clean and battle-tested. Instead, apply **targeted, backward-compatible extensions** in two phases:
- **Phase A (Quick wins, ~1–2 days, zero new SDT opcodes)**: Fix root budgeting / `MixedGrid` / `ROOTS` tiering, generic `rank`-mode lower-bound ladder with `lower_cert`, and wire **B1 (`OrbitCover` using existing opcode 34)** directly into the multi-depth frontier DAG.
- **Phase B (Core breakthrough, coordinated with `@math-researcher`)**: Extend the frontier DAG with generalized `BranchEdge` + `SplitPlan` (strictly decreasing `cap`, `delta >= 1`) and add **SDT opcode >= 35** + Lean 4 soundness bridge for the winning universal blocked-axes split rule(s).

---

### 2.2 Upgrade (C): Root-Pass Tiering, Per-Rule Budgeting & Generic `rank`-Mode Lower Bounds

#### C1. Fix `MixedGrid` & Introduce Tiered Root Execution with Per-Rule Time Slices
1. **`crates/sudriter-core/src/rules/mixed_grid.rs`**:
   - Remove the `!b.frontier && a + d <= 16` bypass in `probe_with_budget` (or bound root `MixedGrid` explicitly via `within_slice(s, b.nodes.min(2_000_000))` AND cap `per_cell = (b.nodes / (m * n).max(1)).clamp(256, 8192)` on the first root pass).
   - Enable the zero-cell early exit (`if limit >= 4096 && cap > s.tensor.dims[2] && grid.cells.iter().all(Option::is_none) { return Open; }`) for **both** root and frontier passes! If 0 of 4096 cells close at `limit = 4096`, running `limit = 500,000` across 3 plans is guaranteed starvation.
   - Even faster pre-check: sample the first 32 cells (1 row) at `limit = 4096`; if `0/32` close when `cap > output`, bail out in <5ms instead of scanning 4096 cells.
2. **`crates/sudriter-core/src/rules.rs`**:
   - Reorder `ROOTS` into **3 explicit cost tiers** (keeping `RuleId` enum discriminants and `N` **unchanged** for checkpoint `rule_slots.rs` compatibility!):
     - **Tier 0 — Fast Leaf / Algebraic / Coding / LP (< 50 ms typical, no exponential search)**:
       `Concision`, `Contraction`, `Capacity`, `SpanCut`, `Weights1C`, `Packing`, `PuncturedCode`, `MixedDistancePacking`, `BasisPricing`, `SubcodeSpectrum`, `HigherRankPricing`, `TriplePacking`, `MultiPuncture`, `SplitCompatibility`, `InverseTriple`, `KoszulPacking`, `DisjointSupport`, `WeightDistribution`, `IntegerCuts`, `FactorRankCoverage`.
     - **Tier 1 — Bounded Combinatorial / Symmetry Reducers (per-rule wall cap: `min(remaining / 6, 500 ms)` on initial pass)**:
       `Multiplicity`, `TightCover`, `Q4`, `Labels2A`, `Quotient`, `RestrictedRQ`, `SharedProducts`, `OrbitTransport`.
     - **Tier 2 — Heavy Grid / Deep Root Retries (per-rule wall cap: `min(remaining / 6, 500 ms)` on initial pass)**:
       `MixedGrid`.
   - Replace the 15 `if packing_done && rule.id() == ...` lines with a `Rule::in_coding_scan(&self) -> bool` (or `const CODING_SCAN_RULES`) helper.
   - **Rule slicing**: In `solve_after_scan`, when `!b.frontier`, give Tier 1 & Tier 2 rules a sub-budget `slice = b.with_cap_duration(remaining / 6, Duration::from_millis(500))` (unless the user runs `bench` or passes a tiny `--time-limit`, in which case scale proportionally, e.g. `min(remaining / 4, 750ms)`). Record `RootAction::TimedOut` (optional, or keep `Entered` for strict enum compatibility!) and continue to downstream rules and the frontier!
   - If the frontier exhausts or is idle with budget remaining, optionally allow a second root retry with larger slice (or let `Work::Pressure` handle it).

#### C2. Generic `rank`-Mode Lower-Bound Progression + Universal Checkpoint Lower Certificate
1. **New `crates/sudriter-core/src/rules.rs::probe_root_lower(t, low, high, b) -> Option<(usize, Step)>`**:
   - Runs **ONLY Tier-0 fast leaf rules + `SharedProducts::partial`** (never exponential search or frontier).
   - First collects free numeric lower bounds from `Capacity`, `Packing`, `KoszulPacking`, `InverseTriple` (single pass, ~1ms).
   - Then binary-searches `mid in [best_lower .. high]` (at most `ceil(log2(high - best_lower))` probes, total budget capped at `min(remaining / 10, 2s)`):
     - Calls Tier-0 rules at `cap = mid`.
     - If `Excluded(step)` (and `sudriter_cert::verify(t, mid, &step).is_ok()`), raise `best_lower = mid + 1`, store `(best_lower, step)`, and search higher!
   - On MM 2x3x5 (`low = 17, high = 24`): probes `mid = 20` (UNSAT via `FactorRankCoverage` or `InverseTriple`), `mid = 22` (Open), `mid = 21` (UNSAT via `FactorRankCoverage` in 0.54s) -> certifies **`lower = 22`** with a real SDT v2 proof in <1s!
2. **Checkpoint compatibility (`crates/sudriter-cli/src/resume.rs`)**:
   - Add an optional field to `Checkpoint`:
     ```rust
     #[serde(default, skip_serializing_if = "Option::is_none")]
     lower_cert: Option<LowerCert>, // { lower: usize, sdt_zst_b64: String } or Vec<u8>
     ```
   - Keep `shared_bound: Option<shared_products::Bound>` intact for reading older checkpoints!
   - In `check_bounds()`: if `lower_cert` is present, verify `sudriter_cert::verify_input(t, lower - 1, &cert_bytes)` — zero-trust and works for **every** SDT v2 opcode (including future opcodes >= 35)!

---

### 2.3 Upgrade (B): Multi-Depth Orbit-DAG Integration (Reusing SDT Opcode 34)

#### B1. Node-Local `OrbitCover` Inside the Frontier Scheduler
**Goal**: Eliminate redundant solving of orbit-equivalent quotient children at **every** symmetric node in the DAG (root and deep descendants), producing valid `Step::OrbitTransport` (opcode 34) certificates with zero new opcodes and zero new Lean proofs.

**Data structures (`crates/sudriter-core/src/frontier/graph.rs`)**:
- Add to `Phase` (new enum variant at the end):
  ```rust
  GenerateOrbit {
      axis: usize,
      h: u32,
      actions: Vec<sudriter_cert::orbit_transport::Action>,
      reps: Vec<(u8, u32)>,
      next: usize,
  }
  ```
- Add to `Recipe` (new enum variant at the end):
  ```rust
  OrbitCover {
      axis: usize,
      h: u32,
      actions: Vec<sudriter_cert::orbit_transport::Action>,
      reps: Vec<(u8, u32)>,
  }
  ```
- **Note on `Action` serde**: Derive `Serialize, Deserialize` on `sudriter_cert::orbit_transport::Action` (behind `serde` feature or unconditionally, since `sudriter-cert` already depends on `serde`!).
- **Memory & Cost accounting**:
  - `Recipe::OrbitCover::charge(&self)` = serialized metadata size (`pack_meta().len()`).
  - `Snapshot::measure_orbit_cover`: computes exact SDT v2 cost: `2 + varint(meta.len()) + meta.len()` + sum over `(ra, rx)` in `reps` of `transport.prefix_cost() + summary(edge(ra, rx).to, depth + 1 + prefix.0)`.
  - `Snapshot::expand_orbit_cover`: expands each `rep` edge via `transport.proof(self.expand(e.to)?)` and returns `Step::OrbitTransport(axis as u8, Box::new(Witness { mask: h, actions, reps }))`.
  - `Snapshot::validate`: for `GenerateOrbit` / `OrbitCover`, validates `actions` via `check_action`, validates every admitted rep edge `reps[..next]` exists and (if refuted) is refuted, and (if refuted) verifies orbit closure covers `directions(n, h)` (or checks `orbit_transport::verify` metadata closure without expanding child proofs!).
  - `reclaim.rs`: `obsolete()` for `Recipe::OrbitCover` keeps only edges in `reps` (same O(edges) logic as `Recipe::Cover`); `compact_graph` retains only edges matching `reps`.

**Worker & Scheduler Flow (`scheduler.rs` + `geometry.rs`)**:
1. In `Work::Explore` (when `outcome` is `Open` and `s.cap() > 0`):
   - Call `geometry::choose_cover_or_orbit(s.tensor(), s.cap(), &excluded, &feasible, &b)`:
     - Only run fast symmetry discovery (`discover_actions`, bounded to <= 5ms / small node slice) when `s.tensor().dims.iter().any(|&n| (3..=16).contains(&n))` and either `depth <= 4` or the best raw cover has width `>= 16`.
     - Decompose orbits across axes matching `n`, filter out any orbit containing a known `feasible` direction (immediately recording the ENTIRE orbit as blocked for cover selection!), and pick `(axis, h)` with the fewest open **orbits** (preferring `open_orbits < open_raw_directions` and `open_orbits <= MAX_REPS`).
     - If orbit collapse compresses the cover (e.g., `reps.len() * 2 <= raw_width`, or `raw_width > MAX_COVER_CHILDREN` and `reps.len() <= MAX_REPS`), return `CoverChoice::Orbit { axis, h, actions, reps }`!
     - Otherwise fall back to existing `CoverChoice::Plain(axis, h)`.
2. In `Scheduler::generate_orbit`:
   - Streams `reps[next]` one at a time via `self.connect(id, ra as usize, rx)` (reusing the exact same `Edge` table, `self.index` dedup, memory admission, and `LiftJob` machinery!).
   - When `next == reps.len()` and all `reps` edges are `Refuted`:
     - Verify `orbit_cover_fits(id, ...)` (depth, bytes, objects <= SDT v2 limits), then `self.settle(id, Phase::Refuted(Recipe::OrbitCover { ... }))`!
3. **Instant Orbit-Blocker Propagation on Witness (`propagate` / `invalidate_orbit`)**:
   - If any rep `(ra, rx)` of a `GenerateOrbit` node settles as `Phase::Witness`:
     - Run a microsecond BFS from `(ra, rx)` using the ALREADY-VERIFIED `actions` stored on `GenerateOrbit` (no re-discovery!).
     - Record every reachable `(a', x')` into `node.blockers` (only basis vectors are stored, bounded to 32 per axis!).
     - Invalidate the `GenerateOrbit` cover (dropping open sibling reps) and schedule `Revisit`!
   - Also integrate into `scan_root`: when root picks an `OrbitCover`, `scan_root` scans ONLY the `reps` (e.g. 5 reps instead of 512 directions!) instead of wasting memory & CPU on 512 symmetric copies.

**Checkpoint backward compatibility**:
- Keep `Snapshot::version == 5` when no node uses `GenerateOrbit` / `OrbitCover` (or bump to `version = 6` only when new variants are present). Existing v1–v5 checkpoints deserialize identically because `Phase` and `Recipe` add new variants at the end without altering existing fields.
- `blocks.rs` (`bincode` + `zstd`) handles new enum variants cleanly; bump `version = 6` on save ONLY if any node uses a v6 variant (or accept `3..=6` in `unpack_with`).

---

### 2.4 Upgrade (A): Generalizing the Frontier DAG Beyond 1D Hyperplane `Step::Cover`

**Goal**: Allow the multi-depth frontier DAG to branch on **any sound case-split rule** whose children have strictly smaller cap (`child.cap = parent.cap - delta`, `delta >= 1`) — specifically supporting subspace quotients (`T/U` at `cap - delta`), contraction-surplus / multiplicity / pair splits, and orbit-collapsed subspace splits, AND allowing existing premise-consuming rules (`Multiplicity`, `TightCover`, `Grid`) to harvest deep DAG-proved premises.

#### Minimal, Clean DAG Extension (`crates/sudriter-core/src/frontier/graph.rs`)
Rather than rewriting `Edge` (which would break v1–v5 checkpoint layout and bloat 1D edges), keep `Edge` for the fast 1D cap-1 path and add a parallel **generalized branch table** on `Node`:

```rust
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub(super) enum BranchKey {
    /// Quotient `axis` by `span(basis)` (reduced row-echelon basis of dim k >= 1),
    /// with cap drop `delta >= k` (and `(k, delta) != (1, 1)` which uses `Edge`).
    Subspace { axis: u8, basis: Vec<u32>, delta: u8 },
    /// Simultaneous quotient on two distinct axes `a0 != a1` with cap drop `delta` (>= 2).
    PairQuotient { a0: u8, x0: u32, a1: u8, x1: u32, delta: u8 },
    /// Rank-1 term subtraction `T + term` with cap drop 1.
    Subtract(Term),
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct BranchEdge {
    pub key: BranchKey,
    pub to: Id,
}
```

On `Node`:
```rust
#[serde(default, skip_serializing_if = "Vec::is_empty")]
pub branches: Vec<BranchEdge>,
```
- **Zero overhead on 1D nodes**: `branches` is empty and omitted from JSON/bincode when unused.
- **Strictly decreasing cap invariant**: `Snapshot::validate` checks `key.delta() >= 1 && node.cap.checked_sub(key.delta()) == Some(child.cap)` and `geometry::branch_child(&node.tensor, &key).0 == self.nodes[branch.to].tensor`. Because `cap` strictly decreases along EVERY edge (`edges` and `branches`), the combined graph is **strictly acyclic**, guaranteeing termination of `attach`, `cancel`, `summary`, `expand`, and `compact_graph`!
- **Shared memoization (`self.index`)**: Generalized branch children are normalized by the exact same `geometry::normalize` (concision + canonical axis permutation) and inserted into the exact same `self.index` keyed by `(tensor, cap)`! So a `(T', cap - 2)` node created by a subspace split is **automatically shared** with any other parent reaching `(T', cap - 2)` via two 1D steps or another split!
- **Generalized `Phase` & `Recipe`**:
  ```rust
  // In Phase:
  GenerateSplit {
      plan: SplitPlan,
      next: usize,
  }
  // In Recipe:
  Split(SplitRecipe)
  ```
  where `SplitPlan` / `SplitRecipe` is an enum of sound split rules supported by SDT v2 opcodes >= 35 (plus optionally existing opcodes 11/14/15 lifted into the DAG!), e.g.:
  1. `SubspaceOrbitCover { axis, h, mult, actions, reps: Vec<BranchKey> }` -> emits **SDT Opcode 35 (`Step::SubspaceCover`)** (if `@math-researcher` validates contraction-rank / subspace / substitution-method branching!).
  2. `MultiplicityDAG { axis, units, conflicts, masks, price }` -> emits **existing SDT Opcode 14 (`Step::Multiplicity`)** using deep frontier-proved `Subspace { axis, basis: [x], delta: 2 }` and `Subspace { axis, basis: [x, y], delta: 2 }` children!
  3. `TightCoverDAG { ... }` -> emits **existing SDT Opcode 15 (`Step::TightCover`)** using deep frontier-proved 1D `Edge` bans!
  4. Any new universal split rule from `@math-researcher` (e.g., substitution-surplus split, rank-1/contraction-basis split, generalized multiplicity with orbit transport) plugs in as ONE new variant of `SplitPlan` / `SplitRecipe` + ONE new SDT opcode (`>= 35`)!

#### Lift / Witness Handling for Generalized Branches
- **Key simplification**: A `BranchEdge` child with `delta >= 2` (or `Subspace` / `Subtract`) does **NOT** need a `LiftJob` initially!
  - Why? Because in UNSAT/refutation search, a `Witness` on a branch child ONLY needs to:
    1. Immediately mark that branch `Feasible` (blocking any `SplitPlan` that requires refuting that branch!),
    2. Propagate its orbit under `plan.actions` to block all orbit-equivalent branches,
    3. Trigger `invalidate_split(parent)` to cancel open siblings and switch to another `SplitPlan`!
  - Lifting a `Subspace` witness back to a parent witness (optional enhancement later) is strictly a SAT optimization — skipping `LiftJob` for `BranchEdge` means zero extra lift memory reservations (`BranchEdge` costs only `EDGE_BYTES`, NOT `EDGE_BYTES + 2 * LiftJob`)!
  - Exception: for `BranchKey::Subtract(term)`, lifting is O(1) — just append `term` to the child's witness (`w.push(term)`) and verify `parent.tensor.verified(&w)`!

#### SDT v2 & Lean 4 Bridge Impact for Upgrade (A)
1. **Existing opcodes 1–34**: **100% untouched**. Zero changes to existing decoder/verifier semantics or existing Lean 4 files.
2. **New SDT Opcode 35 (`Step::SubspaceCover` or `@math-researcher`'s winning split opcode)**:
   - Wire format mirrors Opcode 34 (`OrbitTransport`):
     `[35, axis, meta_len, meta_bytes..., child_step_0, ..., child_step_{k-1}]`
     where `meta_bytes` encodes the split parameters (e.g. contraction mask `h`, drop/multiplicity params, verified `actions: Vec<Action>`, and representative descriptors `(rep_axis, basis_vec, delta)`).
   - Verifier (`crates/sudriter-cert/src/subspace_cover.rs`):
     - Reuses `orbit_transport::check_action(t, action)` for every symmetry generator.
     - Verifies each representative's `Step` recursively on `t.map(rep_axis, &subspace_quotient_map(n, &basis))` at `r - delta` (in parallel at `depth == 0` via Rayon).
     - Runs deterministic BFS closure over `actions` on the finite space of required subspaces/tuples and checks 100% coverage.
   - Lean 4 soundness proof (`lean/Sudriter/SubspaceCover.lean` + `SubspaceCoverBridge.lean`):
     - Reuses `Core.lean::ProofTree.cases`, `Rules/Quotient.lean::quotient_drop`, and `OrbitTransport.lean::map3_fits`!
     - Generalizes `OrbitTransport.lean::QuotientMap` from 1D vector `x` to a `k`-dimensional subspace `U` (`SubspaceQuotientMap U rows`).
     - Proves `transport_subspace_quotient_fits` (~40 lines, exact analog of `transport_quotient_fits`).
     - Proves the finite covering lemma for the specific split condition (`Fits T r -> exists U in Cover, Fits (T / U) (r - delta)`).
     - Exposes `SubspaceCoverLeaf` -> `ProofTree (Fits T r)` -> `Exclusion T r`, matching the exact bridge pattern of `OrbitTransportBridge.lean`!
3. **Optional SDT Opcode 36 (`Step::Transform` — only if Phase 3 adds cross-node isomorphism dedup)**:
   - `[36, perm[0..3], rows[0..3], child_step]`: applies `t.permute(perm).map(0, r0).map(1, r1).map(2, r2)` and verifies `child_step` at the same cap `r`.
   - Lean 4 proof: 5 lines directly calling `OrbitTransport.lean::map3_fits`!

---

## 3. File-by-File Implementation Plan & Phased Milestones

### Phase 2A — Immediate Wins & Orbit-DAG Foundation (Zero New SDT Opcodes, Zero Lean Changes)
| Step | Files | Concrete Change |
|---|---|---|
| **2A.1 Fix `MixedGrid` & Root Starvation** | `crates/sudriter-core/src/rules/mixed_grid.rs`, `crates/sudriter-core/src/rules.rs` | Remove `!b.frontier && a + d <= 16` bypass; cap root `per_cell` & enable 0-cell early exit; reorder `ROOTS` into Tier 0 (fast leaf/algebraic/coding/LP) -> Tier 1 (bounded combinatorial) -> Tier 2 (`MixedGrid`) with per-rule root wall-time slice; clean up `packing_done` list. |
| **2A.2 Generic `rank` Lower-Bound Ladder** | `crates/sudriter-core/src/rules.rs`, `crates/sudriter-cli/src/main.rs`, `crates/sudriter-cli/src/resume.rs`, `crates/sudriter-cli/src/live.rs` | Add `probe_root_lower(t, low, high, b)` using Tier-0 rules + binary search; add optional `lower_cert` (generic SDT v2 bytes) to `Checkpoint` while keeping `shared_bound` backward-compatible. |
| **2A.3 Multi-Depth `OrbitCover` in Frontier DAG** | `crates/sudriter-cert/src/orbit_transport.rs` (`serde` on `Action`), `crates/sudriter-core/src/rules/orbit_transport.rs` (expose `discover_actions` / `decompose_orbits`), `crates/sudriter-core/src/frontier/{graph.rs, geometry.rs, scheduler.rs, scheduler/seeding.rs, scheduler/reclaim.rs, blocks.rs}` | Add `Phase::GenerateOrbit` + `Recipe::OrbitCover` -> emits existing **SDT opcode 34 (`Step::OrbitTransport`)**; instant orbit-span blocker propagation on SAT reps; orbit-collapsed `scan_root`; full `Cost`/`Summary`/`validate`/`compact_graph` support; checkpoint v5/v6 backward compatibility. |

### Phase 2B — Generalized Branching DAG & Blocked-Axes Breakthrough (Coordinated with `@math-researcher`)
| Step | Files | Concrete Change |
|---|---|---|
| **2B.1 Generalized `BranchEdge` & `SplitPlan` in Frontier** | `crates/sudriter-core/src/frontier/{graph.rs, geometry.rs, scheduler.rs, scheduler/seeding.rs, scheduler/reclaim.rs, blocks.rs}` | Add `BranchKey`, `BranchEdge`, `Node::branches` (`#[serde(default)]`), `Phase::GenerateSplit`, `Recipe::Split`; integrate with `self.index` sharing, `Cost`/`Summary`, `validate`, `reclaim`; allow `Multiplicity` / `TightCover` / new split rules to consume deep DAG-proved premises. |
| **2B.2 New Universal Split Opcode(s) (`>= 35`) + Lean 4 Proof** | `crates/sudriter-cert/src/{proof.rs, codec.rs, <new_rule>.rs}`, `crates/sudriter-core/src/{f2.rs, rules.rs, rules/<new_rule>.rs, frontier/rule_slots.rs}`, `lean/Sudriter/{<NewRule>.lean, <NewRule>Bridge.lean}` | Implement `@math-researcher`'s winning universal blocked-axes rule(s) both as a frontier `SplitPlan` (for multi-depth DAG execution) and as a zero-trust SDT v2 opcode (`>= 35`) with Lean 4 soundness proof. |

### Phase 3 — Optional Follow-Ups (Only If Profiling Justifies)
- Cross-node `GL`-isomorphism bucketing + `Step::Transform` (opcode 36, 5-line Lean proof via `map3_fits`) if deep DAGs show high cross-parent duplicate rates.
- Parallel / GPU constructive search over generalized `BranchEdge` children (extending `Exchange` / `Bridge` beyond 1D `Quotient`).
- Adaptive rule ordering / bandit telemetry inside `Work::Explore` if descendant rule distributions shift heavily on larger tensors (`MM 3x3x3`, `MM 2x4x4`, `SS4`).

---

## 4. Checkpoint & Compatibility Guarantees

1. **SDT v2 Opcodes 1–34**: Completely unchanged in wire encoding, verifier semantics, and Lean 4 soundness proofs.
2. **Existing Checkpoints (v1–v5 `.json` + `.sdb`)**:
   - `RuleId` enum order for slots `0..34` is strictly preserved (any new rule appends at index `34+`, which `rule_slots.rs` already supports by extending `(20..N)`!).
   - `Checkpoint::lower_cert` and `Node::branches` use `#[serde(default, skip_serializing_if = "...")]`.
   - `Phase` and `Recipe` append new variants at the end; `Snapshot::version` stays `5` when no v6 variant is used, or bumps to `6` with `unpack_with` accepting `3..=6`.
   - `Checkpoint::shared_bound` remains readable and verifiable for legacy checkpoints.
3. **Zero-Trust Invariant**: No heuristic, symmetry discovery, or frontier cache is ever trusted without deterministic replay in `sudriter-cert::verify_bytes` / `verify_input`.
