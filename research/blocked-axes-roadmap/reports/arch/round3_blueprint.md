# Round 3 Architectural Blueprint: Lower-Bound Descendant Acceleration & Upper-Bound Search Upgrades

**Baseline inspected**: `sudriter` HEAD `6b99e5f` (SDT v2 Opcodes `1..=40`, `N = 40`) + sibling `../nodus` (`CDCL + AVX-512 XOR + LRAT`) + `scratch/astra_mm333/ASTRA_MM333_REPORT.md` + `#85` benchmark diagnostics.  
**Scope**: 100% universal, tensor-independent scalability levers for medium/large binary tensors (`MM 3x3x3`, `MM 3x3x4`, `MM 4x4x4`, `SS4`, arbitrary dense/structured tensors). Read-only on repo.

---

## Part 1: Lower-Bound DAG & Descendant Acceleration

### 1.1 Exact Audit of Current `ROOTS` vs `DESCENDANTS` (`rules.rs` & `scheduler.rs` at `6b99e5f`)
1. **Unbounded descendant `PencilDual` burn (`gap <= 4`, `#85`)**:
   - `pencil_dual.rs:621` skips `b.frontier && gap >= 5`, which cut `MM 4x4x4 cap=35` 28× and `SS4 cap=27` 38×, **but left `gap <= 4` uncapped** (`MM 2x3x4 cap=19` still burned **26.4 s** CPU on `0/814` calls = **32.4 ms/call**!).
   - Root cause: at `a = 6` (`n_vars = 63`), `collect_candidates` builds up to `651` 2-slice pencils (`~1,953` Gaussian anchor inversions + 5 ranks each) and `solve_dual_lp` runs up to `MAX_SIMPLEX_ITERS = 2000` dense pivots on a `64 × ~600` `f64` tableau.
   - Compounding flaw in `DescendantGate` (`scheduler.rs:275-330`): it buckets ONLY by `gap <= 4` vs `gap >= 5` — so a single `PencilDual` win on a cheap `a = 3..4` descendant resets `backoff = 0` for expensive `a = 6` calls in the same bucket!
2. **Op 37 (`SimultaneousLifts`), Op 39 (`OutputTransfer`), and Op 40 (`SkewAugmentation`) are 100% disabled on frontier descendants**:
   - All three return `Applicability::Skip` whenever `b.frontier == true`.
   - Also minor inconsistency in `rules.rs:161`: `rule_tier(SkewAugmentation)` returns `RuleTier::Zero` with a special-case 500 ms slice, yet `SkewAugmentation` is placed in Tier 1 of `ROOTS` (not `TIER0_ROOTS`) and omitted from `skip_when_packing_done`.

---

### 1.2 Lever 1A — Descendant `PencilDual` Cap + `SimultaneousLifts` / `SkewAugmentation` Fast Descendant Gating

| Rule (Opcode) | Current on `b.frontier` | Proposed Exact Descendant Gate & Budget | Zero-Yield Cost | Expected Impact |
|---|---|---|---|---|
| **`PencilDual` (Op 35)** | Runs for `a <= 6`, `gap <= 4`, **no wall cap**, `2000` simplex iters | 1. Per-call wall cap **`2 ms`** (`b.frontier`) + `MAX_SIMPLEX_ITERS = 250`.<br>2. For `b.frontier && a == 6`: skip 2-slice pencil scan (run contractions + block/Koszul only, `< 0.2 ms`) OR restrict full pencil LP to `a <= 5` (`<= 155` pencils, `< 0.5 ms`).<br>3. Add `min_dim` sub-bucket or cap `a == 6` directly so `a <= 4` wins never reset `a == 6` backoff. | `< 0.2–0.5 ms` (down from `32.4 ms`) | **Immediate 50–100× reduction** in wasted `PencilDual` CPU (`26.4 s -> < 0.3 s` on `MM 2x3x4 cap=19`) while preserving 100% of `a <= 5` prunes (`MM 3x3x3`, `SS4`). |
| **`SkewAugmentation` (Op 40)** | Always `Skip` | 1. **O(1) syntactic filter (~50 ns)**: `t.dims` must have a composite axis **`a ∈ {6, 8, 9, 10}`** (a kernel/image grid with `cols >= 3, rows >= 2` is mathematically impossible on prime `a ∈ {3, 5, 7}` or `a = 4`!), and other modes fit `b <= 14, c <= 32`. Do **NOT** cap at `gap <= 4` (`SkewAugmentation` fires up to `gap ~ 12`, e.g. `MM 2x3x6`).<br>2. **Grid pre-check (`< 5 µs`)**: `grid(&r)` with `cols >= 3` already runs BEFORE `FastField` / nullspace allocation; abort early if slice ranks violate uniform-row grid structure.<br>3. **Wall cap `2 ms`** + `DescendantGate`. | **`< 50 ns`** on non-`{6,8,9,10}` shapes; **`< 5 µs`** on failed grid | **HIGH ROI (~25 LoC)**: Closes structured `MM 3x3x4`, `MM 4x4x4`, `MM 2x4x4`, `MM 3x3x3` quotient descendants that retain `2×3`/`2×4`/`3×3` slice grids in `~200 µs` with Op 40 certs! |
| **`SimultaneousLifts` (Op 37)** | Always `Skip` | 1. **O(1) syntactic filter (~50 ns)**: axis **`a ∈ {4, 6, 8, 9, 10}`** (`grid` needs composite `a >= 4`; `arcs` needs triangular `a ∈ {6, 10}` with `low.len() ∈ {3, 4}`).<br>2. **On `b.frontier`**: run ONLY `grid` (`rows >= 2, cols >= 2`) and `arcs` — **disable generic coordinate fallback**!<br>3. **Wall cap `1 ms`** + `DescendantGate`. | **`< 50 ns`** on prime `a`; **`< 5 µs`** on failed grid/arc | **MEDIUM-HIGH ROI (~30 LoC)**: Catches `2×2` grid (`a = 4`) and symmetric chord (`arcs` on `a ∈ {6, 10}`, e.g. `SS4` descendants) where `SkewAugmentation` cannot fire (`cols < 3`). |
| **`OutputTransfer` (Op 39)** | Always `Skip` | **Keep root-only for now** (heavier incidence/transfer search; revisit only if `Skew`+`Lifts` leave grid descendants open). | — | Low marginal ROI on descendants vs `Skew`+`Lifts`. |

**Go/No-Go for Lever 1A**: **STRONG GO (Phase 3A — ~80 LoC total, 0 new opcodes, 0 Lean changes, 0 checkpoint changes).**

---

### 1.3 Lever 1B — G7 Flattening Propagation & `../nodus` (CDCL + AVX-512 XOR + LRAT) in Lower Bounds

#### A. G7 Flattening Propagation (`ASTRA_MM333_REPORT.md §2`, `rigidity.py`)
- **What it is**: Given a pinned/bounded first-factor multiset (profile) `V`, for every subspace `S <= A` with `U = T|_S` and third-mode flattening image `H = im(flat_3(U))`:
  - `slack = |active(S)| - dim(H) == 0` forces `x_i|_S ⊗ b_i ∈ H` (linear domain restriction on `b_i`, exact analog of `TightCover.lean::tightProjection`).
  - `slack == 1` forces all nonzero cosets `(x_i|_S ⊗ b_i) mod H` to take a single common value over `F2` (fixed-point bitset propagation, ~40 LoC Lean proof identical to Theorem F).
- **Architectural fit**: G7 is a **profile refuter**, NOT a standalone tensor-level leaf. It cannot fire on an unconstrained frontier node `(T, cap)` without a profile `V` (or tight subspace activity bounds).
- **Where it fits cleanly**: As a **leaf refuter inside `HyperedgeConflict` (Op 38) / `SubspaceConflict` (Op 36) B&B leaves** (when `lo`/`hi` bounds pin a surviving profile or leave `slack ∈ {0, 1}` on subspaces `S` with `b, c <= 12`).
- **SDT v2 & Lean 4 path**: Clean (~150 LoC Lean 4 reusing `TightCover.lean::tightProjection` + `slack=1` 1D-kernel lemma); SDT witness records the list of tight/surplus-1 subspace bases `S` and lets the verifier replay the deterministic `4096`-bit (`64 × u64`) fixed-point intersection in `< 50 µs`.
- **Verdict**: **CONDITIONAL GO (Phase 3C — only alongside profile-level `HyperedgeConflict` / `MM 3x3x3 cap=21+` work; NO-GO as a generic `ROOTS`/`DESCENDANTS` rule).**

#### B. `../nodus` (In-Process CDCL + AVX-512 XOR + LRAT) for Lower Bounds
Must split cleanly into **two completely different encodings**:

1. **Direct Tensor-Rank UNSAT CNF** (`∃ x,y,z` of length `r` summing to `T`):
   - **Verdict: NO-GO.** On small leaves (`r <= 8`), `1C` / `Q4` / `Labels2A` already refute in `< 0.1 ms` with compact SDT traces. On `r >= 12`, direct CNF UNSAT suffers catastrophic `S_r × GL` symmetry blowup.
2. **Structured Multiplicity / Hyperedge Conflict CNF + LRAT Finisher (SDT Opcode 41 `ConflictLrat`)**:
   - **What it encodes**: Variables are unary multiplicity indicators `m(x) >= k` (`50–1,000` vars, `500–10,000` clauses) encoding ONLY already-certified facts: `Block.lower` (`sum (cost-1) m(x) >= F - r`), certified subspace hyperedge caps (`sum_{x in S} m(x) <= r - L_S`), and certified `PencilDual` / G7 forbidden conjunctions.
   - **Why it moves the needle**: `ASTRA_MM333_REPORT.md §5` already proved `nodus` solves `927–3,187`-var conflict CNFs **with full LRAT proofs in 1–10 ms** (`2–60 KB` LRAT) — cases where greedy `HighCostTree` / `HyperedgeConflict` B&B explodes!
   - **Zero-trust SDT v2 & Lean 4 path**:
     - **Never trust raw DIMACS!** SDT Opcode 41 carries `(certified subspace reps + block/pencil cuts + compact binary LRAT bytes)`. The verifier **deterministically regenerates** the exact CNF from the verified bounds, then replays the LRAT proof using a tiny in-crate RUP/RAT checker (~180 LoC Rust, linear time, zero deps).
     - **Lean 4 path**: Formalize ONLY the deterministic cardinality-clause semantic bridge (`m(x) >= k` -> valid CNF assignment) + standard RUP/RAT checker (~250 LoC Lean, or reuse Lean 4's `Std.Tactic.BVDecide.LRAT` kernel lemmas!). **Zero need to formalize `nodus`'s CDCL engine.**
   - **Verdict**: **GO (Phase 3B — High ROI for `MM 3x3x3 cap=21, 22`, `MM 2x4x4 cap=25`, and dense overlapping hyperedges where B&B stalls).** Keep `nodus` as an optional workspace/path dependency behind a Cargo feature (`--features nodus`, enabled by default in `sudriter-cli`), keeping `sudriter-cert` **100% dependency-free** (only the tiny LRAT verifier lives in `sudriter-cert`).

---

## Part 2: Upper-Bound GPU / Flip-Graph Architecture Audit

### 2.1 Current Constructive Move Set & Exact Structural Bottlenecks
Audit of `crates/sudriter-search/{device/walk.rs, src/cuda.rs, src/cuda/large.rs, src/walk.rs, src/lib.rs, src/seeds.rs}`:

| Engine | Current Moves | Critical Bottlenecks Found |
|---|---|---|
| **GPU NVPTX** (`device/walk.rs`, `cuda.rs`) | 4096 warps (`walk32/64/128`, `S ∈ {1,2,4}` slots/lane):<br>• 2-term `flip` (`match.any.sync` within 1 slot)<br>• 2-term `settle` reduction<br>• 3–5 term F2 `group_reduce`<br>• 4-policy `plus` (+ 1–4 burst, `slack 2..5`)<br>• equal-rank Hamming `drift`<br>• 28-term `local_population` (`29 <= r <= 56`) | **1. CRITICAL BUG in `device/walk.rs:212` (`reshuffle`)**: `reshuffle` only swaps lanes *inside a single slot `i == slot`* — **terms NEVER cross between slot 0, slot 1, slot 2, slot 3!** Since `flip()` runs `peers(v)` (`match.any.sync`) within ONE slot only, **50% of all flip edges in `walk64` (`SS4` rank 31, `MM 3x3x5`, `MM 3x4x4`, `MM 4x4x4` rank 47!) and 75% in `walk128` are permanently invisible** for the entire walk!<br>**2. Uncoupled random `local_population` (`cuda.rs:682`)**: picks `LOCAL_TERMS = 28` terms **uniformly at random** instead of a factor-coupled connected cluster (unlike `cuda/large.rs::Window::select`), shattering shared factors.<br>**3. Stale/weak elite diversity & ineffective refreshes**: `Anchors` deduplicates only exact sorted equality (`ELITES = 24` fills with 1-flip neighbors in one basin), while `seeds::portfolio` refreshes start at rank 40–64 (too high to survive migration against `best = 31` or `47`).<br>**4. No algebraic barrier escape**: stuck in closed flip-graph components when `r -> r - 1` requires a coupled 4–12 term rewrite. |
| **CPU Walker** (`walk.rs`, `lib.rs`) | 2-term `flip`, `drain_reductions`, `plus`; `lns`/`lahc`/`tabu` **implemented in `walk.rs` but disabled (`false`) in `lib.rs:342`**! | Unused `lns`/`lahc`/`tabu`, no `group_reduce`, no `seeds::portfolio`, no SAT polishing. |

---

### 2.2 Three High-Leverage Universal Upper-Bound Upgrades (Ranked by ROI)

#### Upgrade 2A — Fix `device/walk.rs` Cross-Slot `reshuffle` + Factor-Coupled `local_population` + Elite Distance Diversity (**IMMEDIATE QUICK WIN**)
1. **Fix `Walk::reshuffle` (`device/walk.rs:212`, ~12 LoC)**:
   - When `S > 1`, pick two **distinct** slots `s0 != s1` (e.g., `s0 = random & (S-1)`, `s1 = (s0 + 1 + ((random >> 2) & (S-2))) & (S-1)` — or for `S = 2`, simply `0` and `1`), pick a random predicate mask per lane `swap_mask = draw(lane_rng) & 1`, and **swap `terms[s0]` ↔ `terms[s1]` on half the lanes** (plus lane XOR-permute `s0`!).
   - Also trigger cross-slot swap every **128–256 steps** (not 1024!) — cost is ~6 register instructions per 256 steps (< 0.1% runtime overhead) and restores **100% flip-graph connectivity** in `walk64` and `walk128`!
2. **Factor-Coupled Sub-Window Selection in `cuda.rs:682` (~30 LoC)**:
   - Replace uniform random `sample.swap(i, j)` in `local_population` with the exact factor-sharing BFS neighborhood already proven in `cuda/large.rs::Window::select` / `walk.rs::select_lns_subset` (50% BFS-coupled, 30% single-contraction-slice neighborhood, 20% random for diversity).
3. **Diverse Elite Pool + `Aut(T)`-Conjugated Restarts (`cuda.rs::Anchors`, ~40 LoC)**:
   - Enforce a minimum symmetric term-set difference (`>= 4` terms) when admitting equal-rank schemes into `Anchors` (preventing 24 near-clones of one basin).
   - Precompute `Aut(T)` generators once via `rules::orbit_transport::discover_fast_actions(req.input)` and apply random `Aut(T)` conjugations + short 2–3 `plus` perturbations to `best` during cohort refresh (instead of dropping cohorts back to rank 60!).
- **Estimated ROI**: **VERY HIGH** (fixes a real 50–75% edge-loss bug in `walk64`/`walk128` + dramatically improves `local_population` hit rate on `SS4`, `MM 3x3x5`, `MM 3x4x4`, `MM 4x4x4`). Effort: **~0.5 day, ~100 LoC, 0 cert/Lean changes**.

#### Upgrade 2B — Asynchronous `../nodus` SAT-LNS Sub-Scheme Polisher (Escaping Closed Flip Components!)
- **Architecture**:
  - Add an optional async CPU sidecar worker (`NodusPolisher`, 1–4 CCD0 cores when `--gpu on/auto` or `--threads >= 4`, zero stall on the GPU driver!) running continuously alongside `Cuda::drive` / `Cpu::search`:
  - **Loop**:
    1. Snapshot current `best` (rank `r`) from `Activity::best_model()`.
    2. Extract a **factor-coupled sub-scheme `K` of `k ∈ 7..=12` terms** (growing BFS via shared factors, or picking a dense 2-mode cluster; respects Agarwal's rank-radius barrier!).
    3. Compute the exact sub-tensor `sub_T = sum_{t in K} t` and project it to its **concise local coordinates** (`a' × b' × c'`, guaranteed `a', b', c' <= k <= 12` — tiny!).
    4. Call **`nodus::tensor_f2::TensorF2::complete(k - 1, 50..200 ms, 1)`** (native CDCL + AVX-512 XOR Gauss-Jordan, zero fork/DIMACS overhead!).
    5. **If `Answer::Verified(reduced)`** (`len <= k - 1`): lift `reduced` back to full coordinates, replace `K` in `best`, run `seeds::compress` + `check_entries(req.input, &candidate)`, and immediately **publish `r - 1` to `Activity` + `bridge.submit(TaskKind::Root, ...)`**!
    6. **Bonus (Plateau Diversification)**: Even at `cap = k` with one blocking clause forbidding the exact input `K`, `nodus` finds a **structurally distinct rank-`k` algebraic rewrite** of `sub_T` in `< 20 ms` (jumping into a **brand-new flip-graph component** at the SAME rank `r`!) and feeds it into `Cuda`'s `Anchors` pool!
- **Why this is a game-changer**:
  - **100% zero proof/Lean overhead** (pure constructive search — every model is checked entrywise by `check_entries`).
  - **Directly solves the exact failure mode of flip graphs**: disconnected components and high-barrier 4–10 term algebraic rewrites (like the famous `SS4` 31 -> 30 and `MM 4x4x4` 47 -> 46 jumps!).
  - Uses idle CCD0 3D V-Cache cores while the GPU runs at 100% flip rate!
- **Estimated ROI**: **VERY HIGH** (breakthrough lever for open upper records). Effort: **~1 day, ~200 LoC** (clean Cargo optional dep on `../nodus`).

#### Upgrade 2C — GPU Coupled 3-Term Meta-Flips (2-Hop Chain Flip) + Enabling CPU `lns`/`lahc` + `group_reduce`
1. **GPU 2-Hop Coupled Flip / 3-Term Rewrite (`device/walk.rs`)**:
   - Currently `flip` only touches 2 terms `(x, y)` sharing mode `d`. Add a lightweight `policy`-gated **coupled 2-step move** (triggered on stagnation before `plus`, or 1-in-16 steps): after flipping `(x, y)` on mode `d` (which modifies `x[e]` and `y[f]`), immediately check `peers(x[e])` and `peers(y[f])` — if a 3rd term `z` matches the NEW `x[e]` or `y[f]`, execute a directed follow-up flip `(x, z)` or `(y, z)` (and check `group_reduce`) atomically before deciding whether to keep or revert!
   - Also keep `group_reduce` scanning up to **6** members (`all_slots = true` on `S > 1` periodically, not only on stall) once cross-slot `reshuffle` is fixed.
2. **CPU Walker Upgrade (`crates/sudriter-search/src/lib.rs`, `walk.rs`)**:
   - Enable `lns: true` + `lahc: true` on 50% of CPU worker threads (`k % 2 == 1`) in `Cpu::search` (already written and tested in `walk.rs`!), and port `group_reduce` to CPU `Walker`.
- **Estimated ROI**: **MEDIUM** (solid complement to 2A + 2B; 2A + 2B deliver far larger gains per line of code).

---

## Part 3: Summary Go / No-Go Priority Table for Round 3

| Priority | Lever | Decision | Est. Effort | Cert / Lean Impact | Expected ROI |
|---:|---|---|---|---|---|
| **#1** | **2A: Fix GPU `reshuffle` cross-slot bug (`device/walk.rs:212`) + coupled `local_population` + elite diversity / `Aut(T)` restarts** | **GO NOW** | ~100 LoC (0.5d) | None | **Very High** — fixes 50–75% missing flip edges in `walk64`/`walk128` immediately |
| **#2** | **1A: Descendant `PencilDual` 2ms cap (`a<=5` full) + tightly-gated descendant `SkewAugmentation` (Op 40) & `SimultaneousLifts` (Op 37)** | **GO NOW** | ~80 LoC (0.5d) | None (reuses Op 35/37/40) | **High** — eliminates `26.4s` `PencilDual` burn (`#85`) + closes structured descendants in `~200 µs` |
| **#3** | **2B: Async `../nodus` SAT-LNS Sub-Scheme Polisher (`k = 7..12` coupled sub-tensors -> `k-1` & cross-component `k`-rewrites)** | **GO NEXT** | ~200 LoC (1d) | None (checked by `check_entries`) | **Very High** — escapes closed flip components on `SS4`, `MM 3x3x5`, `MM 3x4x4`, `MM 4x4x4` |
| **#4** | **1B-ii: `../nodus` Structured Conflict/Hyperedge CNF + LRAT Finisher (SDT Opcode 41 `ConflictLrat`)** | **GO (Phase 3B)** | ~450 LoC Rust + ~250 LoC Lean | New Op 41 + LRAT checker | **High for `MM 3x3x3 cap=21+` / dense hyperedges** where greedy B&B stalls |
| **#5** | **2C: GPU 2-hop coupled meta-flips + enabling CPU `walk.rs` `lns`/`lahc` + `group_reduce`** | **GO (Phase 3B)** | ~150 LoC | None | **Medium** — incremental lift on top of 2A + 2B |
| **#6** | **1B-i: G7 Flattening Propagation (`slack ∈ {0, 1}` coset propagation)** | **CONDITIONAL (Phase 3C)** | ~300 LoC Rust + ~150 LoC Lean | New leaf inside Op 38/41 | **Medium-High ONLY for profile-refutation (`MM 3x3x3 cap=21,22`)**; No-Go as generic root rule |
| **—** | **Direct Tensor-Rank UNSAT via `../nodus` CNF** | **NO-GO** | — | — | Slower than `1C`/`Labels2A` for `r <= 8`; exponential symmetry blowup for `r >= 12` |
