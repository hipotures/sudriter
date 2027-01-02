# Phase 2B.2 Implementation Spec: `SubspaceConflict` (SDT Opcode 36) + `BranchKey::Subspace` Frontier DAG

**Goal**: Implement Candidate 2 (`SubspaceConflict`, SDT v2 Opcode 36) with full zero-trust verification, Lean 4 soundness proof, fast root/node producer, AND multi-depth `BranchKey::Subspace` Frontier DAG integration — immediately closing **`MM 2x3x4 (cap=18)`** (~105 ms) and **`MM 2x3x5 (cap=22)`** (~456 ms), lifting `MM 2x4x4 F16` (`>= 18`), and enabling multi-depth subspace attacks on `MM 2x3x4 (cap=19)`, `MM 2x3x5 (cap=23)`, and `MM 3x3x3 (cap=20+)`.

- **Depends on**: Phase 2B.1 (`PencilDual`, SDT Opcode 35, `RuleId` slot 34, `N = 35`) for shared `pencil_dual::Cut` reuse (or clean module import).
- **Zero-trust & Backward Compatibility**:
  - SDT opcodes `1..35` and existing Lean proofs remain **100% untouched**.
  - `RuleId::SubspaceConflict` appends at slot `35` (`N = 36`); `rule_slots.rs` automatically accepts legacy 18-slot and `20..N`-slot manifests.
  - Existing v1–v6 checkpoints remain 100% readable; `Node::branches` is `#[serde(default, skip_serializing_if = "Vec::is_empty")]` (zero overhead on 1D nodes), and `Snapshot::version` stays `5`/`6` unless `branches` / `Split` is actually used (bumping to `7` only then).

---

## 1. Zero-Trust SDT v2 Opcode 36 Wire Format & Verifier (`crates/sudriter-cert/src/subspace_conflict.rs`)

### 1.1 Data Structures & Constants
```rust
pub const MAX_BYTES: usize = 65_536;
pub const MAX_AXIS_DIM: usize = 12;
pub const MAX_ACTIONS: usize = 64; // matches orbit_transport::MAX_ACTIONS
pub const MAX_REPS: usize = 256;
pub const MAX_SUBSPACES: usize = 4096;
pub const MAX_CUTS: usize = 512;
pub const MAX_TREE_NODES: usize = 16_384;
pub const MAX_CLIQUES: usize = 256;

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct RepMeta {
    pub rep_axis: u8,       // 0..3, with t.dims[rep_axis] == t.dims[axis]
    pub basis: Vec<u32>,    // 1 <= k < n linearly independent vectors in RREF (dim k)
    pub cap: u16,           // proven Exclusion(T / span(basis), cap) => L_S = cap + 1
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rep {
    pub meta: RepMeta,
    pub proof: Step,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DualCut {
    /// Reuses exact Opcode 35 cut kinds (Contraction, Pencil, Block, optional Inverse).
    Pencil(crate::pencil_dual::WeightedCut),
    /// Lower bound sum_{x not in S_idx} m(x) >= L_{S_idx} from transported subspace table.
    Subspace { weight: u32, subspace_idx: u16 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundedDual {
    pub price: u64,          // threshold P >= 0 (including P == 0!)
    pub cuts: Vec<DualCut>,  // 1..=MAX_CUTS
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlockMap {
    pub p: u8,               // 1..=16
    pub q: u8,               // 1..=16
    pub phi: Vec<u32>,       // len == p * q, each entry in 0..(1 << d_a)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TreeNode {
    /// Binary branch on v in H_phi: preorder is [Branch(v), with_v_subtree..., without_v_subtree...]
    Branch { v: u32 },
    /// Partition all remaining active (lo==0, hi>0) vertices of H_phi into u<=1 cliques.
    CliqueCover { cliques: Vec<Vec<u32>> },
    /// Close branch using Mode A BoundedDual under current (lo, hi) box bounds.
    SubDual(BoundedDual),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Conclusion {
    BoundedDual(BoundedDual),
    HighCostTree {
        phi: BlockMap,
        nodes: Vec<TreeNode>, // preorder traversal; 1..=MAX_TREE_NODES
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub actions: Vec<crate::orbit_transport::Action>,
    pub reps: Vec<Rep>,
    pub conclusion: Conclusion,
}
```

### 1.2 Exact Wire Format (Opcode 36)
In `crates/sudriter-cert/src/codec.rs`:
```
[36, axis: u8, meta_len: varint, meta_bytes..., rep_proof_0, ..., rep_proof_{k-1}]
```
Where `meta_bytes` (capped at `MAX_BYTES = 65_536`) encodes:
1. `action_count: u8` (`0..=64`), followed by `action_count` actions in the **exact** `orbit_transport::Action` byte format (`perm: [u8; 3]`, then for each mode: `len: u8`, `rows: [u32_le; len]`).
2. `rep_count: u16_le` (`1..=MAX_REPS`), followed by `rep_count` `RepMeta` entries:
   - `rep_axis: u8`, `k: u8` (`1..n`), `basis: [u32_le; k]`, `cap: u16_le`.
3. `conclusion_tag: u8`:
   - `0 => BoundedDual`: `price: u64_le`, `cut_count: u16_le`, then each `DualCut`:
     - `tag = 0`: Opcode 35 `WeightedCut` bytes (shared `pencil_dual::pack_cut` / `unpack_cut`!).
     - `tag = 1`: `weight: u32_le`, `subspace_idx: u16_le`.
   - `1 => HighCostTree`:
     - `p: u8`, `q: u8`, `phi: [u32_le; p*q]`,
     - `node_count: u32_le` (`1..=MAX_TREE_NODES`),
     - `node_count` preorder `TreeNode`s:
       - `0 => Branch { v: u32_le }`
       - `1 => CliqueCover { clique_count: u16_le, for each: len: u16_le, verts: [u32_le; len] }`
       - `2 => SubDual { BoundedDual bytes }`
4. After `meta_bytes`, `rep_count` recursive `Step`s encoded via `self.node(&rep.proof, d + 1)` (charging `Objects` & `MAX_DEPTH` identically to Opcode 34).

### 1.3 Canonical Subspace Quotient & Deterministic Orbit Closure
1. **Canonical RREF basis (`rref_basis(n, vecs)`)**:
   - Reduces any non-empty basis into unique canonical RREF sorted by pivot bit (`trailing_zeros` ascending, with higher pivots eliminated from lower rows) so two bases of the same subspace have **identical `Vec<u32>` keys** for `BTreeSet` / `HashMap` dedup!
2. **Subspace quotient map (`subspace_quotient_map(n, basis)`)**:
   - Given canonical RREF `basis` of dimension `k` (`1 <= k < n`), compute a deterministic basis of the annihilator `basis^\perp` (dimension `n - k`): for each free column `i` (non-pivot bit), construct `row = (1 << i) | sum_{pivot j} ((basis_j >> i) & 1) << pivot_j`.
   - Note: for `k = 1`, `subspace_quotient_map(n, &[x])` is **identical** to `quotient_map(n, x)`!
   - `t.map(rep_axis, &subspace_quotient_map(n, &basis))` produces the exact quotient tensor `T / S` (dims[rep_axis] = `n - k`).
3. **Deterministic BFS Orbit Closure (`close_subspaces(t, axis, actions, reps)`)**:
   - Validate every `action` in `actions` via `orbit_transport::check_action(t, action)?`.
   - Validate every `rep`: `ra < 3`, `t.dims[ra] == n`, `1 <= basis.len() < n`, `rank(basis) == basis.len()`, `all valid(v, n)`.
   - Verify all `rep.proof` recursively at `(&t.map(ra, &subspace_quotient_map(n, &basis)), rep.meta.cap as usize, depth + 1)` using Rayon `par_iter` when `depth == 0 && reps.len() > 1` (exact pattern of `orbit_transport::verify`).
   - Run **deterministic** BFS (order = `reps` index order, then `actions` index order) tracking `(cur_axis, rref_basis) -> max_lower_bound` (where `L_S = cap + 1`).
   - Under `action`, `(src_axis, basis)` maps to `(dst_axis, rref_basis(n, basis.map(|v| image(&action.rows[dst], v))))`.
   - Cap distinct `(axis, subspace)` states at `MAX_SUBSPACES = 4096` (error if exceeded).
   - Collect the **deterministic ordered list** `subspaces_on_axis: Vec<(Vec<u32>, usize)>` of all reached `(rref_basis, best_L)` on `axis` (ordered by first discovery in BFS so `subspace_idx: u16` in `DualCut::Subspace` is 100% deterministic!).
4. **Derive per-vector caps & conflict graph on `axis`** (`d_a <= 12`, `V = 1 << d_a`):
   - Initialize `u[x] = r` for all `x in 1..V`, and `cliques_u1: Vec<Vec<u32>>` (or bitmask adjacency `adj` when `d_a <= 7`, hash/sorted edges for `d_a <= 12`).
   - For each `(S_basis, L_S)` in `subspaces_on_axis`:
     - `cap_S = r.saturating_sub(L_S)` (if `L_S > r`, immediate `Ok(())` — contradiction!).
     - Enumerate all nonzero `x in span(S_basis)` (`(1 << k) - 1` vectors): set `u[x] = u[x].min(cap_S)`.
     - If `cap_S == 1`: record `S_basis` as a `u = 1` conflict clique (for every pair `x, y in span(S_basis) \ {0}`, including `x == y`, `m(x) + m(y) <= 1` when `x != y` and `m(x) <= 1`).
5. **Verify `Conclusion`**:
   - **Helper `verify_bounded_dual(t, axis, r, lo, hi, subspaces, dual)`**:
     - Overflow-safe `u128` arithmetic throughout!
     - `let lo_sum: u128 = lo[1..].iter().map(|&v| v as u128).sum();`
     - If `lo_sum > r as u128` -> branch already infeasible (`Ok(())` — though normally caught earlier).
     - Accumulate `demand: u128 = sum w_j * D_j` and per-vector `W[x]: u128 = sum w_j * load_j(x)`:
       - For `DualCut::Pencil(wc)`: reuse `pencil_dual::eval_cut(t, axis, wc)?`!
       - For `DualCut::Subspace { weight, subspace_idx }`: `ensure!(weight > 0)`; look up `(S_basis, L_S) = subspaces.get(subspace_idx)?`; `demand += weight * L_S`; add `weight` to `W[x]` for every nonzero `x not in span(S_basis)`.
     - Compute `rhs`:
       ```rust
       let p = dual.price as u128;
       let mut rhs = (r as u128 - lo_sum).checked_mul(p).context("overflow")?;
       for x in 1..V {
           let lx = lo[x] as u128;
           let hx = hi[x] as u128;
           ensure!(lx <= hx, "inconsistent box");
           rhs = rhs.checked_add(lx * W[x])?.checked_add((hx - lx) * W[x].saturating_sub(p))?;
       }
       ensure!(demand > rhs, "bounded dual has no gap");
       ```
   - **Mode A (`Conclusion::BoundedDual(dual)`)**: call `verify_bounded_dual` with `lo = [0; V]`, `hi = u`.
   - **Mode B (`Conclusion::HighCostTree { phi, nodes }`)**:
     - Validate `phi` (`1 <= p, q <= 16`, `p * b <= 512`, `q * c <= 512`, all entries `< 1 << d_a`), compute `F = block_flat_rank(t, axis, phi)?`, `ensure!(F > r, "weak block rank")`, `let deficit = F - r;`.
     - Compute `exc[x] = block_cost(phi, x).saturating_sub(1)` for `x in 1..V`; `H_phi = { x : exc[x] >= 1 }`.
     - Precompute for every `x in H_phi` the list/bitset of `u = 1` clique neighbors `conflict_nbrs[x]` (including `x` itself if `u[x] <= 1`).
     - Run a **non-recursive explicit stack** preorder walk over `nodes` (avoiding Rust stack overflow on deep trees up to `MAX_TREE_NODES`):
       - Stack entry stores `(lo, hi)` (or undo log for O(1) push/pop!).
       - On `TreeNode::Branch { v }`:
         - `ensure!(valid(v, d_a) && exc[v] > 0 && hi[v] >= 1 && lo[v] == 0)`.
         - Push `without_v` (`hi'[v] = 0`) and `with_v` (`lo'[v] = 1`; if `v` belongs to any `u = 1` clique, set `hi'[v] = 1` and `hi'[y] = 0` for all `y in conflict_nbrs[v] \ {v}`).
       - On `TreeNode::CliqueCover { cliques }`:
         - Verify every `C in cliques` is nonempty, `C subset H_phi`, every `x in C` has `u[x] <= 1` (or `hi[x] <= 1`), and every distinct pair `x, y in C` is in `conflict_nbrs` (`x` conflicts with `y`).
         - Verify every `x in H_phi` with `lo[x] == 0 && hi[x] > 0` appears in at least one `C in cliques`.
         - Compute `ub = sum_{x in H_phi, lo[x] > 0} hi[x] * exc[x] + sum_{C in cliques} max_{x in C} exc[x]`.
         - `ensure!(ub < deficit, "clique cover does not beat deficit")`.
       - On `TreeNode::SubDual(dual)`:
         - Call `verify_bounded_dual(t, axis, r, &lo, &hi, &subspaces, dual)?`.
     - After preorder walk: `ensure!(stack.is_empty() && cursor == nodes.len(), "incomplete or trailing tree")`.

### 1.4 Cost & Metadata Helpers for Frontier Integration
- Expose `meta_bytes` (or compute from `pack_meta()?.len()`) and `verify_subspace_closure` (checking `actions` + `reps` metadata + BFS closure without recursing into `rep.proof`) so `Snapshot::validate` can validate `SplitRecipe::SubspaceConflict` in O(1) without expanding proofs, mirroring `orbit_transport::verify_cover_closure`!
- In `proof.rs`:
  - `Step::SubspaceConflict(u8, Box<crate::subspace_conflict::Witness>)`
  - `Step::cells()`: `w.reps.iter().map(|r| 1 + r.proof.cells()).sum()`
  - `Step::name()`: `"SubspaceConflict"`
- In `frontier/graph.rs::Cost::local`: recurse over `&w.reps` (same as `Step::OrbitTransport`).

---

## 2. Clean Separation: Fast Root/Node Reducer vs Multi-Depth Frontier DAG

### 2.1 Part A — Root/Node Reducer (`crates/sudriter-core/src/rules/subspace_conflict.rs`)
- **Slot & Registry**:
  - Append `RuleId::SubspaceConflict` at index `35` (`N = 36`, `NAMES[35] = "SubspaceConflict"`).
  - Add to `ROOTS` in **Tier 1** (right after `SharedProducts`, before `OrbitTransport` — or after `OrbitTransport` with a generous `root_slice`, e.g., `(remaining / 2).min(Duration::from_secs(3))`, similar to `SharedProducts`!).
  - `skip_when_packing_done`: return `true` for `RuleId::SubspaceConflict` (and `probe_with_budget` skips when `b.frontier` — deep nodes use the DAG `SplitPlan` instead, or allow shallow Mode-A only when `dims[a] <= 4`!).
  - **Wait — IMPORTANT**: `MM 2x3x5 (cap=22)` needs **2-level nesting**: outer `MM 2x3x5 [6,15,10] cap=22` uses 1 `d=4` rep `orb=168 [4,15,10] cap=20`, which ITSELF closes via **Mode A (`BoundedDual`)** of `SubspaceConflict` using 3 1D-quotient reps!
    - Therefore, inside `rules/subspace_conflict.rs`, allow `depth <= 1` recursion (or allow Mode A on `dims[a] <= 5` even when called as a rep solver inside `subspace_conflict.rs`!).
- **Universal Producer Algorithm (ZERO MM hardcoding!)**:
  1. **Eligibility (`probe`)**:
     - `e.has(EventMask::ROOT)`, `r >= 2`, `r < t.bits.len()`, and at least one axis `a` has `3 <= d_a <= 10` (for Mode A: `3 <= d_a <= 6`; for Mode B: `4 <= d_a <= 9` and a candidate block map `phi` with `F > r`).
     - Keep random `10×10×16 cap=32` **Skipped** (`tests/contract.rs:633` green!) by checking `(3..=6).contains(&d_a)` OR `(d_a <= 9 && has_fast_symmetry(t))`!
  2. **Symmetry discovery**:
     - Reuse `rules::orbit_transport::discover_actions(t, &sym_budget)` (already discovers `GL_2 x GL_3`, `GL_2 x GL_4`, `S_3`, shears, swaps — 100% universal!).
  3. **Mode A Fast Path (`3 <= d_a <= 6`)**:
     - Decompose 1D directions (and optionally 2D subspaces if `d_a >= 5`) into orbits under `actions`.
     - For each orbit rep `x`, find the highest fast lower bound `L_x` on `T / x` (trying `cap_try = r - 1`, then `r - 2`, ..., down to `max(r - 4, flat_lb)` using fast leaves + `PencilDual` + `OrbitTransport` under a bounded per-rep slice; cache `(oid -> (L_x, proof))`).
     - Build Opcode 35 cuts on `axis` (contractions + 2-slice pencils + Koszul `k=4` / block flattenings) + derived `u[x] = max(0, r - L_x)` upper bounds.
     - Solve the small LP (`<= 63` variables, simplex over `f64` -> scale to exact `u32` weights + test `P in {0, 1, ..., max_W}` in exact `u128`, verified by `verify_bounded_dual`).
     - **Immediate wins**: closes `MM 2x3x5 d=4 orb=168 cap=20`, `MM 2x3x4 d=4 orb=168 cap=17`, `MM 2x4x4 F16 cap=17`, and `MM 2x2x3..4`!
  4. **Mode B Path (`HighCostTree` over candidate `BlockMap` `phi`)**:
     - Universally generate candidate block maps `phi` on `axis`:
       - All rectangular factorizations `p * q == d_a` (`2 <= p, q`, both row-major and column-major — e.g. `2x3` / `3x2` on `d_a = 6`, `2x4` / `4x2` on `d_a = 8`, `3x3` on `d_a = 9`) where `F = block_flat_rank(t, axis, phi) > r`.
       - Also Koszul maps `Lambda^1 -> Lambda^2` for `d_a in 4..=6` if `F > r`.
     - Identify `H_phi = { x : cost_phi(x) >= 2 }` and `deficit = F - r`.
     - Enumerate candidate conflict subspaces `S` of dimension `k` (`k = 1` if `|H_phi|` small, and `k = 2` on `d_a = 6` -> quotient dim `d_a - k = 4`!) whose nonzero vectors hit `H_phi`.
     - Decompose candidate subspaces into orbits under `actions` (on `MM 2x3x4` / `MM 2x3x5`, 651 2D subspaces collapse to **only 5 orbits**!).
     - Order orbits by `(hit_rate_on_H_phi * orbit_size)` descending (most conflict edges per rep solved!), test each orbit rep at `cap_S = r - 2` (`L_S >= r - 1` -> `u(S) = 1` clique!):
       - Call `solve_subspace_rep(&q, r - 2, depth + 1, &rep_slice)` (runs `TIER0_ROOTS` including `PencilDual` + `OrbitTransport` + Mode A `SubspaceConflict` + `Multiplicity`/`Labels2A`).
       - Whenever an orbit rep is refuted, transport its clique to `adj` and immediately attempt `prove_high_cost_tree(H_phi, exc, adj, deficit, max_nodes = 4096)` (greedy clique-cover upper bound + branch on max-degree vertex in `H_phi`!).
       - Stop as soon as `prove_high_cost_tree` succeeds! Verify the complete `Step::SubspaceConflict` via `sudriter_cert::verify` before returning.
     - **Immediate wins**:
       - `MM 2x3x4 (cap=18)`: refutes 3 `d=4` reps at `cap=16` (~105 ms), 39-node clique-B&B -> **UNSAT**!
       - `MM 2x3x5 (cap=22)`: refutes 1 `d=4` rep (`orb=168`) at `cap=20` via nested Mode A (~450 ms, even faster in Rust with `PencilDual`!), 17-node clique-B&B -> **UNSAT**!
       - `MM 2x3x3 (cap=14)`: 1 1D rep bans all `rk2` -> **UNSAT**!
  5. **Wire into `probe_root_lower`**:
     - Optionally allow fast Mode A (when `d_a <= 4`) or bounded `SubspaceConflict` inside `probe_root_lower` so `rank` on `MM 2x3x4` lifts to `>= 19` and `MM 2x3x5` lifts to `>= 23` automatically!

---

### 2.2 Part B — Multi-Depth Frontier DAG Integration (`BranchKey::Subspace` + `SplitPlan` / `SplitRecipe`)

**Why Part B matters**: In Part A (root rule), each subspace rep only gets a shallow local slice (e.g., 250ms). On **`MM 2x3x4 (cap=19)`**, `orb=63` (`[4,12,8], cap=17`) and on **`MM 2x3x5 (cap=23)`**, `[3,15,10], cap=19` need **full multi-depth Frontier DAG search** (with `OrbitCover`, `PencilDual`, parallel Rayon workers, and checkpoint/resume!). Part B lets the Frontier DAG itself spawn and cache subspace children cleanly when all 1D axes are blocked!

#### Exact Minimal Frontier Changes
1. **`crates/sudriter-core/src/frontier/graph.rs`**:
   - Define generalized branch types (zero overhead on 1D nodes!):
     ```rust
     #[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
     pub(super) enum BranchKey {
         /// Quotient `axis` by `span(basis)` (canonical RREF, dim k >= 1), cap drop `delta >= 1`.
         Subspace { axis: u8, basis: Vec<u32>, delta: u8 },
     }

     #[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
     pub(super) struct BranchEdge {
         pub key: BranchKey,
         pub to: Id,
     }

     #[derive(Clone, Debug, Serialize, Deserialize)]
     pub(super) struct SubspaceSplitState {
         pub axis: u8,
         pub actions: Vec<sudriter_cert::orbit_transport::Action>,
         pub phi: Option<sudriter_cert::subspace_conflict::BlockMap>, // None = Mode A, Some = Mode B
         pub candidates: Vec<BranchKey>, // orbit reps to evaluate (e.g. cap_S = r - 2)
         pub next: usize,
     }

     #[derive(Clone, Debug, Serialize, Deserialize)]
     pub(super) struct SubspaceConflictRecipe {
         pub axis: u8,
         pub actions: Vec<sudriter_cert::orbit_transport::Action>,
         pub reps: Vec<BranchKey>, // exact subset of refuted BranchKeys used in witness
         pub conclusion_bytes: Vec<u8>, // serialized Conclusion (compact, zero duplication)
     }
     ```
   - On `Node`:
     ```rust
     #[serde(default, skip_serializing_if = "Vec::is_empty")]
     pub branches: Vec<BranchEdge>,
     ```
     - **Important layout note**: `size_of::<Node>()` grows by 24 bytes (or **0 bytes** if wrapped in `Option<Box<Vec<BranchEdge>>>` — **recommend `Option<Box<Vec<BranchEdge>>>` (`#[serde(default, skip_serializing_if = "Option::is_none")]`)** so `size_of::<Node>()` only grows by 8 bytes and `retained_layout_fits_frontier_charges` stays trivially green!).
   - Append to `Phase` and `Recipe` (boxed, zero enum size growth!):
     - `Phase::GenerateSplit(Box<SubspaceSplitState>)`
     - `Recipe::Split(Box<SubspaceConflictRecipe>)`
   - **Memory accounting**:
     - Each `BranchEdge` has **NO `LiftJob` reservation** (pure refutation branch!) -> costs only `BRANCH_EDGE_BYTES = 96 + key_bytes` (much cheaper than 1D `Edge`!).
     - `Node::bytes()` adds `branches` charge + `split_charge` for `GenerateSplit` / `Recipe::Split`. Byte-for-byte identical when `branches` is `None` and phase is v1–v6.
   - **Strictly acyclic & zero-trust `Snapshot::validate`**:
     - For every `b` in `node.branches`:
       - `key.delta >= 1 && node.cap.checked_sub(key.delta as usize) == Some(child.cap)` (strictly decreasing `cap` -> guaranteed DAG acyclicity!).
       - `geometry::branch_child(&node.tensor, &b.key).0 == self.nodes[b.to].tensor` (checked in `par_iter`).
       - `incoming[b.to] = true`.
     - For `Phase::GenerateSplit(s)`: check `actions` via `check_action`, `s.next <= s.candidates.len()`, and `s.candidates[..s.next]` exist in `node.branches`.
     - For `Phase::Refuted(Recipe::Split(r))`: verify `subspace_conflict::verify_meta(&node.tensor, r.axis, node.cap, &r.actions, &r.reps, &r.conclusion_bytes)` and check every `BranchKey` in `r.reps` exists in `node.branches` and is `refuted()`.
   - **`Summary` / `Cost` / `expand`**:
     - `measure_split` charges `2 + varint(meta) + meta` + sum over `r.reps` of `branch_transport.prefix_cost() + summary(e.to, depth + 1 + prefix.0)`.
     - `expand_split` builds `Step::SubspaceConflict(r.axis, Box::new(Witness { actions, reps, conclusion }))`, wrapping each child `expand(e.to)` with `branch_transport.proof(...)`.

2. **`crates/sudriter-core/src/frontier/geometry.rs`**:
   - Extract `normalize(q: TensorF2) -> (TensorF2, Transport)` from existing `child(t, axis, x)` so BOTH 1D `child` and `branch_child(t, key)` share identical concision + 6-perm canonicalization and identical `self.index` memoization!
   - Implement `pub(super) fn branch_child(t: &TensorF2, key: &BranchKey) -> (TensorF2, Transport)`:
     - Applies `t.map(axis, &subspace_quotient_map(t.dims[axis], &basis))`, then calls `normalize(q)`.
   - Implement `choose_subspace_split(t, cap, depth, blocked_branches, b) -> Option<SubspaceSplitState>`:
     - **Trigger condition**: called ONLY when `choose_cover_or_orbit(...)` returns **`None`** (all 3 axes are 1D-blocked!) OR when `plain` width is huge (`>= 128`) and a small subspace split (`<= 8` orbit reps) exists!
     - Discovers `actions`, picks best `BlockMap` `phi` (Mode B) or `Mode A`, computes orbit reps of candidate `k`-dim subspaces (`k = 1` or `2`, `delta = 2`), filters out any rep already marked `Feasible` in `node.branches`, and returns `SubspaceSplitState`.

3. **`crates/sudriter-core/src/frontier/{scheduler.rs, scheduler/seeding.rs, scheduler/reclaim.rs, blocks.rs}`**:
   - **`connect_branch(parent, key)`**: mirrors `connect()`, looks up/inserts `(tensor, cap - delta)` in the **same `self.index`**, inserts into `node.branches`, pushes to `links[to].branch_parents` (separate lightweight `Vec<(Id, BranchKey)>` or tagged parent enum `ParentLink::Edge(Id, Edge) | ParentLink::Branch(Id, BranchKey)`), calls `attach(to)`.
   - **On branch child `Refuted`**: wakes parent (`Phase::Revisit`), checks if the currently refuted subset of `node.branches` ALREADY suffices to close Mode A (`BoundedDual`) or Mode B (`HighCostTree`)!
     - **Key win**: We don't even have to wait for ALL candidate reps to refute — as soon as the refuted subset closes `prove_high_cost_tree` (e.g., 1 of 5 orbits on `MM 2x3x5 cap=22`, or 3 of 5 orbits on `MM 2x3x4 cap=18`), parent settles **immediately** with `Recipe::Split` and cancels all remaining open reps!
   - **On branch child `Witness`**: no `LiftJob` created; marks that rep `Feasible` (skipping it in future `SplitPlan`s); if remaining open + refuted reps can no longer possibly close `HighCostTree`, invalidate and switch plan!
   - **`blocks.rs`**: bump `Snapshot::version` to `7` ONLY when `uses_v7()` (`branches.is_some()` or `GenerateSplit` / `Recipe::Split` present); `unpack_with` accepts `3..=7` with `>= 5` guards; keep `leaves` check requiring `node.edges.is_empty() && node.branches.is_none()`.
   - **`reclaim.rs`**: `attach`, `cancel`, `obsolete`, `compact_graph` traverse both `node.edges` and `node.branches` (for `Recipe::Split(r)`, retain only `branches` matching `r.reps`).

---

## 3. Lean 4 Soundness Proof Layout

Mirroring `OrbitTransport.lean` / `OrbitTransportBridge.lean` and `SharedProducts.lean` / `BlockRank.lean` (zero edits to existing Lean files; `lakefile.toml` glob `Sudriter.+` automatically picks up new modules):

1. **`lean/Sudriter/SubspaceConflict.lean`** (~160 LoC):
   - `SubspaceQuotientMap (S : Submodule K (Vec A)) (rows : D → A → K) : Prop` (`kill : ∀ x ∈ S, ∀ d, dot (rows d) x = 0` and `complete : ∀ w, (∀ x ∈ S, dot w x = 0) → ∃ c, ∀ a, w a = ∑ d, c d * rows d a`).
   - `transport_subspace_quotient_fits`: verbatim generalization of `OrbitTransport.transport_quotient_fits` using `OrbitTransport.map3_fits`.
   - `SubspaceSymStep` & `SubspaceReachable` (symmetric closure over `S₃ ⋉ (GL_a × GL_b × GL_c)` acting on `(Axis, Submodule)`).
   - `subspace_count_ub`: from `Exclusion (Substitution T rows) c`, `Quotient.quotient_drop` proves `(s.filter fun i => (p i).x ∈ S).card + (c + 1) ≤ r`.
     - Corollaries: `subspace_ban` (`c + 1 ≥ r → ∀ x ∈ S, counts s p x = 0`), `subspace_clique` (`c + 2 = r → ∀ x y ∈ S, x ≠ 0 → y ≠ 0 → ...`), `subspace_lower` (`c + 1 ≤ ∑ x ∉ S, counts s p x`).
   - `boundedDual_sound`: directly applies `Shared.regroup`, `Shared.boxBound` (`SharedProducts.lean`), `PencilDual` cut soundness, and `subspace_lower`.
   - `HighCostTree` inductive type (`branch`, `cliqueCover`, `subDual`) + `highCostTree_sound` by structural induction using `Block.lower` (`BlockRank.lean`), `subspace_clique`, and `boundedDual_sound`.
   - `Evidence T r` structure + `theorem sound : Evidence T r → Exclusion T r`.
2. **`lean/Sudriter/Rules/SubspaceConflict.lean`** (~10 LoC):
   - `theorem subspaceConflict {T : TensorF2 A B C} {r : ℕ} (e : SubspaceConflict.Evidence T r) : Exclusion T r := SubspaceConflict.sound e`.
3. **`lean/Sudriter/SubspaceConflictBridge.lean`** (~25 LoC):
   - `inductive SubspaceConflictLeaf (T : TensorF2 A B C) (r : ℕ) : ℕ → ℕ → Prop` for opcode `36` across axes `0, 1, 2`.
   - `theorem subspaceConflictTree : SubspaceConflictLeaf T r op axis → ProofTree (Fits T r)`.
   - `theorem subspaceConflictRefutation : SubspaceConflictLeaf T r op axis → Exclusion T r`.
4. **Axiom & Build Hygiene**:
   - `cd lean && lake build`: 0 errors, 0 warnings, 0 `sorry`.
   - `#print axioms` on `Sudriter.subspaceConflict`, `subspaceConflictTree`, `subspaceConflictRefutation` must show ONLY `[propext, Classical.choice, Quot.sound]`.

---

## 4. Recommended Implementation Split for Phase 2B.2

To keep PRs/commits clean, parallelizable, and easy to verify (same winning pattern as Phase 2A and 2B.1):
1. **Worker 1 (`rust-subspace-cert-rule`)**: Implement `crates/sudriter-cert/src/subspace_conflict.rs` (Opcode 36 codec + zero-trust verifier + negative tamper tests) + `crates/sudriter-core/src/rules/subspace_conflict.rs` (`RuleId::SubspaceConflict`, slot 35, `N = 36`, Mode A + Mode B producer, `probe_root_lower` hook, integration tests closing **`MM 2x3x4 cap=18`** and **`MM 2x3x5 cap=22`** + SAT sanity on `cap=20`/`cap=25`).
2. **Worker 2 (`lean-subspace-conflict`)** *(in parallel!)*: Implement `lean/Sudriter/{SubspaceConflict.lean, Rules/SubspaceConflict.lean, SubspaceConflictBridge.lean}` once `PencilDual.lean` lands on `main`, verify `lake build` + `#print axioms`.
3. **Worker 3 (`rust-subspace-dag`)** *(right after Worker 1 lands or on top of Worker 1)*: Wire `Node::branches` (`Option<Box<Vec<BranchEdge>>>`), `BranchKey::Subspace`, `Phase::GenerateSplit`, `Recipe::Split`, `Snapshot` v7 pack/unpack/validate/reclaim, and multi-depth DAG trigger on blocked 1D axes (unleashing full parallel multi-depth search on **`MM 2x3x4 cap=19`**, **`MM 2x3x5 cap=23`**, and **`MM 3x3x3 cap=20+`**!).
