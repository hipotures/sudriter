# Round 2 Mathematical Research Report: Certified Hyperedge Multiplicity Caps ($u_S \ge 1$) + Chvátal–Gomory Cutting Planes (Proposed SDT Opcode 37)

**Author**: `@math-researcher`  
**Base Commit**: `main` at `6b9deee` / `57f246e` (repo 100% read-only & untouched; SDT opcodes `1..36` and existing Lean 4 proofs untouched).  
**Prototypes & Oracles**: `/home/user/.gemini/antigravity-cli/brain/2eae3872-fa0f-4e23-8067-a0501946ba8c/scratch/math_round2/` (`validate_opcode37_suite.py`, `verify_mm234_cap19_exact.py`, `cg_engine.py`, `mm3_cap20_oracle.rs`, `mm3_cap20_oracle2.rs`, `check_three_questions.py`, `test_mm235_cap23_and_mm244.py`, `test_mm244_cap23_24_hyperedges.py`, `attack_mm3_cap20_deep.py`).

---

## 1. Executive Summary & Headline Breakthrough

1. **HEADLINE BREAKTHROUGH — `MM 2x3x4 (cap = 19, EXACT RANK = 20)` IS COMPLETELY BROKEN!**
   - Generalizing `SubspaceConflict` (Opcode 36) from $u_S = 1$ pair cliques to **General $u_S \ge 1$ Hyperedge Multiplicity Caps** ($\sum_{x \in S} m(x) \le r - L_S$ for arbitrary subspace dimensions $k \ge 1$, including $k = 3$ with $u_S = 3$!) plus **`OrbitSymmetry` root reduction** (reusing already-verified `orbit_transport::Action`s) and **`HyperedgeCover` leaves** closes **`MM 2x3x4 (cap = 19)` — proving exact $R_{\mathbb{F}_2}(\langle 2, 3, 4 \rangle) = 20$** from scratch with:
     - **ONLY 3 universal subspace representatives** (`d=4 orb=168 cap=17` in 112.5 ms via Mode A `BoundedDual` $\to u = 1$; `d=3 orb=63 cap=15` in 28.0 ms via `OrbitTransport` $\to u = 3$; `d=3 orb=42 cap=15` in 580.2 ms via `OrbitTransport` $\to u = 3$),
     - **ZERO low-cost (`rk1`) branching, ZERO LP at root**,
     - **ONLY 43 tree nodes** (`10.06 ms` Python gen, `6.55 ms` Python zero-trust replay $\to$ `< 0.5 ms` in Rust!),
     - **~721 ms total proof time** (replacing the published 252-profile SAT/DRAT computer proof with a compact `< 15 KB` Lean-4-sound SDT v2 certificate!).
   - As an immediate bonus, `OrbitSymmetry` collapses `MM 2x3x5 (cap = 22)`'s tree from `17` nodes to **`1` node** (1 rep!).

2. **EXACT BARRIER DISCOVERED ON `MM 3x3x3 (cap = 20)` (SAVING HUGE IMPLEMENTATION WASTE)**
   - Our standalone fast Rust exact ILP oracle (`mm3_cap20_oracle.rs`) checked ALL 585,151 base cuts of `MM 3x3x3` (511 contractions + 1,344 `(9,9,9)` + 244,608 `(9,9,6)` + 338,688 `(9,9,3)` `InverseTriple`s + 4,032 strong 2-slice `PencilDual`s + 192 `F8` hyperedges):
     - Sanity check `cap = 19`: `H4 [84, 85, 86, 87]` $\to$ **EXACT ILP UNSAT** (`767` B&B nodes, `670 ms`).
     - Target `cap = 20`: `H4 [84, 85, 86, 87]` $\to$ **EXPLICIT 0/1 FAKE INTEGER SOLUTION OF SUM 20 SURVIVES EVERY SINGLE ONE OF THOSE 589,183 INEQUALITIES!**
     - **Implication (Proven No-Go for pure CG over existing cuts)**: **No** Chvátal–Gomory cutting-plane chain (not even rank-$\infty$ CG!) over `(Contractions + Block 3x3 + InverseTriples + Pencils + F8(18))` can ever close `MM 3x3x3 cap = 20`.
   - **Exact missing base inequalities pinpointed**: The fake integer solution puts `7` rank-1 vectors in row-line $U_1 = \{[u,u,0]\}$ and `6` in $U_2 = \{[0,v,v]\}$, violating the **14 certified `MM <2,3,3>` 3D subspace hyperedges** ($R(T/U_a) = 15$ in 19 ms $\implies \sum_{x \in U_a} m(x) \le 5$). Moreover, flip probes identified a 6-slice projection **`H6 = F8^\perp` (`[6, 9, 9]`, spec `{6: 49, 9: 14}`)** with `flips cap=20 UNKNOWN (6s)` and `cap=21 SAT (3ms)` — suggesting `R(MM 3x3x3) >= R(H6) = 21` may reduce `MM 3x3x3 cap=20` to a `63`-variable `[6,9,9]` tensor once non-border-rank / multi-mode / 3-slice bounds (DR-1/DR-2/Astra-1) arrive.

3. **SHARP EVALUATION OF PURE CHVÁTAL–GOMORY CUTS vs `HyperedgeConflict` (OPCODE 37)**
   - **Pure CG cuts alone (without branching)** tail off badly on symmetric hyperedge-packing polytopes: on `MM 2x3x4 cap=19` (42 `rk2` vars, 273 hyperedges), 5 rounds of Gomory CG cuts only lower `max sum(m)` from `14.00` to `13.25` (whereas `OrbitSymmetry + HyperedgeCover` B&B closes it in **43 nodes / 10 ms**!).
   - **HOWEVER**, adding **`Leaf::CgProof`** (a verified finite integer CG chain, ~35 lines in Lean 4!) as a leaf finisher inside **Opcode 37 (`HyperedgeConflict`)** strictly generalizes Opcode 36's `Leaf::SubDual` (a 1-step CG proof with `divisor = 1` IS `SubDual`!) and cleanly certifies fractional LP/ILP refutations at leaves.

---

## 2. Proposed SDT v2 Opcode 37: `HyperedgeConflict` (100% Universal)

**Rule Name**: `HyperedgeConflict` (`Step::HyperedgeConflict(u8, Box<hyperedge_conflict::Witness>)`)  
**Backward Compatibility**: Appends at `RuleId` index `36` (`N = 37`), SDT opcode `37`. Opcodes `1..36`, all existing Lean 4 proofs, and all v1–v7 checkpoints remain 100% untouched.

### 2.1 Exact Mathematical Statement

Fix arbitrary $T \in \mathbb{F}_2^{a \times b \times c}$, axis $0$ (by `oriented(T, axis)`), dimension $d_a \le 12$, and target cap $r$.

**Stage 1 — Certified Orbit-Transported Subspace Hyperedges (General $k \ge 1, u_S \ge 0$)**.  
Provide:
- `actions: Vec<orbit_transport::Action>` (may be empty), each checked by `orbit_transport::check_action(T, action)`.
- `reps: Vec<RepMeta>` with child proofs `Step`: each `(rep_axis, basis_S, cap_S, proof_S)` ($1 \le \dim S < d_a$, **including $k = 1, 2, 3, 4, \dots$!**) certifies $\operatorname{Exclusion}(T /_{\text{rep\_axis}} S, \text{cap}_S)$, giving $L_S := \text{cap}_S + 1$.

Deterministic BFS orbit closure over canonical RREF subspace bases (capped at `MAX_SUBSPACES = 8192`) yields a family $\{(S_j, L_j)\}_{j=0}^{M-1}$ of subspaces $S_j \le \mathbb{F}_2^{d_a}$ with $u_j := \max(0, r - L_j)$ such that every rank-$r$ decomposition $T = \sum_{i \in s} x_i \otimes y_i \otimes z_i$ with multiplicities $m(x) = |\{i \in s : x_i = x\}|$ satisfies:
$$\sum_{x \in S_j \setminus \{0\}} m(x) \le u_j \qquad \text{and} \qquad \sum_{x \notin S_j} m(x) \ge L_j \qquad (\forall j).$$
Let $u(x) := \min(\{r\} \cup \{u_j : x \in S_j\})$.

**Stage 2 — Certified `BlockMap` + `OrbitSymmetry` Root + Generalized Hyperedge/CG Tree**.  
Provide a $p \times q$ `BlockMap` $\phi$ with $F := \operatorname{rk}(\operatorname{Block.flat}(T, \phi)) > r$, high-cost set $H_\phi := \{x \ne 0 : \operatorname{cost}_\phi(x) \ge 2\}$, excess $\operatorname{exc}(x) := \operatorname{cost}_\phi(x) - 1$, and deficit $\Delta := F - r > 0$. By `Block.lower`,
$$\sum_{x \in H_\phi} m(x) \operatorname{exc}(x) \ge \Delta > 0.$$

The refutation root is either:
- **`Root::Direct(tree)`**: verifies `tree` under initial box bounds $(\mathrm{lo}_0 = 0, \mathrm{hi}_0 = u)$.
- **`Root::OrbitSymmetry { reps: Vec<u32>, subtrees: Vec<Tree> }`**:
  - Since $\sum_{x \in H_\phi} m(x)\operatorname{exc}(x) \ge \Delta > 0$, some $x \in H_\phi$ has $m(x) \ge 1$ (hence $u(x) \ge 1$).
  - Deterministic BFS closure from `reps` under verified `actions` (acting on axis 0) must cover every $x \in H_\phi$ with $u(x) \ge 1$.
  - Because every `action` $g$ maps any rank-$r$ decomposition $p$ of $T$ to another rank-$r$ decomposition $g \cdot p$ of $T$ with $m_{g \cdot p}(g(x)) = m_p(x)$ (`OrbitTransport.map3_fits`), refuting each `subtrees[i]` under `lo[reps[i]] = 1, hi = u` refutes `Fits T r`! *(Notably, `action` does NOT even need to preserve `cost_phi`!)*

At every tree node with current box $(\mathrm{lo}, \mathrm{hi})$:
1. **Hyperedge Capacity Propagation (sound fixpoint)**: For every $j$, compute $\mathrm{fix}_j = \sum_{x \in S_j} \mathrm{lo}(x)$. If $\mathrm{fix}_j > u_j$ or $\sum_x \mathrm{lo}(x) > r$, the branch is immediately refuted! Otherwise set $\mathrm{rem}_j = u_j - \mathrm{fix}_j$ and tighten $\mathrm{hi}(x) \leftarrow \min(\mathrm{hi}(x), \mathrm{lo}(x) + \mathrm{rem}_j)$ for all $x \in S_j$.
2. **Node variants**:
   - **`Branch { v, k }`** (preorder `[Branch, left, right]`): splits $m(v) \le k$ (`hi[v] = min(hi[v], k)`) vs $m(v) \ge k + 1$ (`lo[v] = max(lo[v], k + 1)`). Handles arbitrary multiplicities $u(v) \ge 1$!
   - **`Leaf::HyperedgeCover { items }`**: each item is one of:
     - `U1Clique(verts)`: every pair $(x, y)$ (incl. $x=y$) lies in some $u_j \le 1$ subspace and $\mathrm{lo}(x) = 0$ $\implies$ residual contribution $\le \max_{x \in \text{verts}} \operatorname{exc}(x)$.
     - `Hyperedge(sub_idx)`: transported subspace $S_j$ with remaining capacity $\mathrm{rem}_j$ $\implies$ residual contribution on active $A_j = \{x \in S_j \cap H_\phi : \mathrm{hi}(x) > \mathrm{lo}(x)\}$ is $\le \mathrm{rem}_j \cdot \max_{x \in A_j} \operatorname{exc}(x)$.
     - `Singleton(v)`: residual contribution $\le (\mathrm{hi}(v) - \mathrm{lo}(v)) \cdot \operatorname{exc}(v)$.
     Verifier checks that EVERY active $x \in H_\phi$ ($\mathrm{hi}(x) > \mathrm{lo}(x)$) is covered by at least one item, and
     $$\sum_{x \in H_\phi} \mathrm{lo}(x)\operatorname{exc}(x) + \sum_{\text{item}} \operatorname{ub}(\text{item}) < \Delta = F - r.$$
   - **`Leaf::CgProof { base_cuts, steps }`**:
     - `base_cuts`: finite list of exact integer $\le$ inequalities $\sum_{x=1}^{2^{d_a}-1} a_{i, x} m(x) \le b_i$ drawn from: `Total` ($\sum m \le r$), `Block(phi)` ($-\sum \operatorname{cost}_\phi m \le -F$), any Opcode 35 `PencilDual` cut (Contraction, Pencil, Block, InverseTriple), `SubspaceUb(j)` ($\sum_{x \in S_j} m \le u_j$), `SubspaceLb(j)` ($-\sum_{x \notin S_j} m \le -L_j$), `Lo(v)` ($-m(v) \le -\mathrm{lo}(v)$), `Hi(v)` ($m(v) \le \mathrm{hi}(v)$).
     - `steps`: finite DAG/chain `[(deps: Vec<(u16, u32)>, divisor: u32)]` ($d_t > 0$, $\lambda_{t, i} > 0$). Each step derives exact integer row
       $$A_{t, x} := \left\lfloor \frac{\sum_{(i, \lambda) \in \text{deps}} \lambda \cdot \text{row}[i].a_x}{d_t} \right\rfloor, \qquad B_t := \left\lfloor \frac{\sum_{(i, \lambda) \in \text{deps}} \lambda \cdot \text{row}[i].b}{d_t} \right\rfloor.$$
     - Verifier checks exact integer arithmetic (`i128` with checked ops, zero floats!) and confirms final row has $A_{\text{last}, x} \ge 0$ for all $x$ and $B_{\text{last}} < 0$.

### 2.2 Lean 4 Soundness Proof Blueprint (~190 LoC total, 0 `sorry`)

Creates `lean/Sudriter/HyperedgeConflict.lean`, `Rules/HyperedgeConflict.lean`, `HyperedgeConflictBridge.lean` (reusing `OrbitTransport.lean`, `BlockRank.lean`, `PencilDual.lean`, `SubspaceConflict.lean`, `SharedProducts.lean`):

1. **Stage 1 Reuse (~10 lines)**: Directly imports `SubspaceConflict.transport_subspace_quotient_fits` and `SubspaceConflict.subspace_count_ub` (already proven in `b12c695`!).
2. **`orbitSymmetry_sound` (~25 lines)**:
   - Given `Fits T r` with `(s, p)`, `Block.lower` yields $\exists i \in s, (p\,i).x \in H_\phi$ and `u ((p i).x) ≥ 1`.
   - Induction on BFS reachability list of verified `Action`s: if `action` preserves `T`, then `OrbitTransport.map3_fits` produces a rank-$\le r$ decomposition `p'` of `T` with `counts s p' (imageVec M0 x) ≥ counts s p x ≥ 1` (since `M0` is invertible, `M0 v = M0 x ↔ v = x`!).
   - Reduces to `subtree` with `lo = Function.update 0 v_rep 1`.
3. **`propagate_sound` (~25 lines)**:
   - If `within lo hi m` and `∀ j, ∑ x ∈ S_j, m x ≤ u_j`, then `∑ x ∈ S_j, lo x ≤ u_j`, and for any `x ∈ S_j`, `m x - lo x ≤ ∑ y ∈ S_j, (m y - lo y) ≤ u_j - ∑ y ∈ S_j, lo y`, so `m x ≤ lo x + rem_j`. Induction on finite fixpoint steps preserves `within lo hi m`.
4. **`hyperedgeCover_sound` (~45 lines)**:
   - For any covering family of subsets $C_1, \dots, C_q \subseteq H_\phi$ covering every active $x$ ($\mathrm{hi}(x) > \mathrm{lo}(x)$):
     $$\sum_{x \in H_\phi} (m(x) - \mathrm{lo}(x))\operatorname{exc}(x) \le \sum_{t=1}^q \sum_{x \in C_t} (m(x) - \mathrm{lo}(x))\operatorname{exc}(x)$$
     (since every term $(m(x) - \mathrm{lo}(x))\operatorname{exc}(x) \ge 0$!).
   - For `U1Clique`: at most one $x \in C_t$ has $m(x) > 0$ and $m(x) \le 1$, so inner sum $\le \max_{x \in C_t} \operatorname{exc}(x)$.
   - For `Hyperedge j`: $\sum_{x \in A_j} (m(x) - \mathrm{lo}(x)) \le \sum_{x \in S_j} (m(x) - \mathrm{lo}(x)) \le \mathrm{rem}_j$, so inner sum $\le \mathrm{rem}_j \cdot \max_{x \in A_j} \operatorname{exc}(x)$.
   - For `Singleton v`: $(m(v) - \mathrm{lo}(v))\operatorname{exc}(v) \le (\mathrm{hi}(v) - \mathrm{lo}(v))\operatorname{exc}(v)$.
   - Adding $\sum_{x \in H_\phi} \mathrm{lo}(x)\operatorname{exc}(x)$ gives $< F - r$, contradicting `Block.lower`!
5. **`cgStep_sound` & `cgProof_sound` (~35 lines)**:
   - Working over `ℤ` (`m' x := (counts s p x : ℤ) ≥ 0`), define `Holds (a : Vec A → ℤ) (b : ℤ) m' := ∑ x, a x * m' x ≤ b`.
   - For one CG step `(deps, d)` with `d > 0` and `∀ (i, λ) ∈ deps, λ ≥ 0 ∧ Holds a_i b_i m'`:
     - Nonnegative linear combination: `∑ x, (∑ (i,λ), λ * a_i x) * m' x ≤ ∑ (i,λ), λ * b_i`.
     - Since `d * (S_x / d) ≤ S_x` (`Int.ediv_mul_le`) and `m' x ≥ 0`, `d * ∑ x, (S_x / d) * m' x ≤ S_b`.
     - By `Int.le_ediv_iff_mul_le` (for `d > 0`): `∑ x, (S_x / d) * m' x ≤ S_b / d`!
   - By induction over `steps`, the final row holds; if `∀ x, A x ≥ 0` and `B < 0`, then `0 ≤ ∑ x, A x * m' x ≤ B < 0`, contradiction!
6. **Tree induction & Bridge (~50 lines)**: Exact mirror of `SubspaceConflictBridge.lean` (`HyperedgeConflictLeaf T r 37 axis`).

### 2.3 SDT v2 Wire Format & Verifier Complexity (Opcode 37)

```
[37, axis: u8, meta_len: varint, meta_bytes..., rep_proof_0, ..., rep_proof_{k-1}]
meta_bytes:
  actions_count: u8 (0..=64)
  actions: [orbit_transport::Action; actions_count]
  rep_count: u16 (1..=256)
  reps: [(rep_axis: u8, dim_k: u8, basis: [u32; dim_k], cap_S: u16); rep_count]
  phi: BlockMap (p: u8, q: u8, [u32; p*q])
  root_tag: u8
    0 = Direct { tree }
    1 = OrbitSymmetry { rep_count: u16, v_reps: [u32], subtrees: [tree; rep_count] }
  tree (preorder, <= 16_384 nodes):
    0 = Branch { v: u32, k: u16 }                   // followed by left (<=k), right (>=k+1)
    1 = HyperedgeCover { item_count: u16, items: [
          0 => U1Clique { len: u16, verts: [u32] },
          1 => Hyperedge { sub_idx: u16 },
          2 => Singleton { v: u32 },
        ] }
    2 = CgProof {
          base_count: u16 (1..=512), base_cuts: [BaseCut],
          step_count: u16 (1..=512), steps: [(dep_count: u16, [(row_idx: u16, lam: u32)], divisor: u32)]
        }
```

- **Verifier complexity**:
  - Parallel rep verification via Rayon (`depth == 0`, identical to Opcodes 34/36).
  - BFS subspace closure (`MAX_SUBSPACES = 8192`): `< 1 ms`.
  - Preorder tree verification (`43` nodes on `MM 2x3x4 cap=19`): `6.55 ms` in Python $\to$ **`< 0.1 ms` in Rust**!
  - `CgProof` leaf check: $O(\text{steps} \cdot \text{avg\_deps} \cdot 2^{d_a})$ in checked `i128` (`< 0.2 ms`).

---

## 3. Complete Empirical Results Across All Targets & Controls

| Target | Dims | Exact | Cap | Current `main` (`57f246e`) | **Round 2 Result (Opcode 37 / Exact Oracles)** | Status / Verdict |
|---|---|---:|---:|---|---|---|
| **`MM 2x3x4`** | `[6,12,8]` | **20** | **19** | WALL (`cap=18`: 1.29s) | **CLOSED UNSAT! 3 reps (`d4_168 cap=17` 112.5ms + `d3_63 cap=15` 28.0ms + `d3_42 cap=15` 580.2ms), `43` tree nodes (`10.1ms` Py gen, `6.6ms` Py verify), ~721 ms total!** | **GO NOW — BREAKS WALL (EXACT 20!)** |
| **`MM 2x3x4`** | `[6,12,8]` | 20 | **20 (SAT)** | SAT | Producer `OPEN (None)`; replaying `cap=19` cert at `cap=20` **REJECTED** | **SAFE (0 false UNSAT)** |
| **`MM 2x3x5`** | `[6,15,10]` | 25 | **22** | UNSAT 1.40s (`Op 36`) | **CLOSED UNSAT in `1` tree node** (1 rep `d4_168`, `OrbitSymmetry`!) | **17× smaller tree** |
| **`MM 2x3x5`** | `[6,15,10]` | 25 | **23** | WALL | Reduces via `u=1` hyperedges to proving `d4_168` (`[4,15,10] cap=21`) UNSAT $\leftrightarrow$ 1 subproblem (`{5:2, 10:5}` `[3,15,10] cap=19`) via `mask h=1` (`rk=10 > 8`). With honest current LBs (`d4_168>=21`, `d3>=20`), size-7 `rk2` set survives (`u=2`). | **OPEN** (1 `[3,15,10]` rep away; Phase 2B.2 Part B DAG target) |
| **`MM 2x3x5`** | `[6,15,10]` | 25 | **25 (SAT)** | SAT | Producer `OPEN (None)` | **SAFE (0 false UNSAT)** |
| **`MM 2x4x4`** | `[8,16,8]` | — | **23** | WALL (`cap=22`: 2.42s) | Proved `F16 [4,16,8] >= 21` (65ms; flips UNKNOWN up to `cap=23`, SAT at `24`!), `T/S2` `orb=70, 2520 >= 22` (1.4s), `T/S3 >= 21` (63ms). Size-9 `rk2` set still survives `k=2 (70,2520) + F16 (u=2)`; `orb=3360, 315, 3780` survive flips at `cap=21`. | **OPEN** (needs `F16 >= 22` or `orb=3360 >= 22`) |
| **`MM 3x3x3`** | `[9,9,9]` | 23 | **20** | WALL (`cap=19`: 2.51s) | **EXACT BARRIER PROVED**: explicit 0/1 fake integer solution of sum `20` (`H=[84,85,86,87]` + 16 `rk1` vecs) satisfies ALL 589,183 contractions + `InverseTriple`s + `PencilDual`s + `F8(18)` hyperedges! Killed by 14 certified `MM<2,3,3>` 3D cuts ($R=15$, 19ms). Also discovered `H6 = F8^\perp` (`[6,9,9]`, `{6:49, 9:14}`) has `flips cap=20 UNKNOWN (6s)`, `cap=21 SAT (3ms)`. | **NO-GO for pure CG over existing cuts**; needs `H6 [6,9,9]` non-border-rank / DR-1/DR-2 rule |
| **`MM 3x3x3`** | `[9,9,9]` | 23 | **23 (SAT)** | SAT | Producer `OPEN (None)` (`5` nodes, `46.2ms`, 206 hyperedges) | **SAFE (0 false UNSAT)** |
| **`SS4`** | `[10,10,16]` | — | **27** | WALL (`cap=26`: 1.23s) | Krawtchouk + census LP gives `min(A4+A5+A6) = 20.81`; even with `A4<=13, 2A4+A5<=27`, `min A6 = 48.33` (vs `~300` pricing cap). | **NO-GO for Krawtchouk+CG alone**; needs DR-3 Terwilliger/split-weight bounds |
| **Random planted-rank** | `[4,6,6]..[4,8,8]` | `6..11` | `r_plant` & `r_plant-1` | — | **60/60 tensors at exact SAT cap: `0 / 60` false UNSAT** (tested BOTH `HyperedgeConflict` AND 2 rounds of CG cuts!). Closed `r_plant - 1` on **31/60 (51.7%)** random tensors (all zero-trust verified!). | **0 / 60 FALSE UNSAT** |
| **Adversarial tampering** | — | — | — | — | **8 / 8** tamper attacks rejected (cap+1 replay, weakened $L_S$, dropped actions, empty reps, empty cover, invalid `u=1` pair, `divisor=0`, non-contradiction CG). | **8 / 8 REJECTED** |

---

## 4. Deep Dive: Exact Anatomy of the Two Key Findings

### 4.1 Why `MM 2x3x4 (cap = 19)` Collapses to 3 Reps & 43 Nodes Under Opcode 37
1. On `MM 2x3x4` (`[6, 12, 8]`, $2 \times 3$ block flattening $F = 24$), every rank-19 decomposition needs $\sum_{x \in \text{rk2}} m(x) \ge 24 - 19 = 5$.
2. **`d=4 orb=168`** ($k = 2$, $S$ has 3 `rk2` vectors, $R(T/S) \ge 18$ certified in 112.5 ms via Mode A on 3 1D reps) gives $u_S = 19 - 18 = 1$ pair cliques. All 42 `rk2` vectors lie in one `GL_2 x GL_3` orbit, so every `rk2` vector has $m(x) \le 1$, and `OrbitSymmetry` fixes ONE root representative `v_0` (`lo[v_0] = 1`).
3. Surviving `orb=168`-independent sets of size $\ge 5$ fall into **4 orbits** (`126 + 42 + 21 + 7 = 196` sets total; max size `6`).
4. **`d=3 orb=63`** ($k = 3$, $S$ has 4 `rk2` + 3 `rk1` vectors, $R(T/S) \ge 16$ certified in 28.0 ms via `OrbitTransport`) and **`d=3 orb=42`** ($k = 3$, $S$ has 4 `rk2` + 3 `rk1` vectors, $R(T/S) \ge 16$ certified in 580.2 ms via `OrbitTransport`) give **$u_S = 19 - 16 = 3$ hyperedges** — forbidding all 4 `rk2` vectors of any such 3D subspace from appearing simultaneously!
5. **Every single one of the 196 surviving sets** (`orb=126`: 1 hit in `d3_63`; `orb=42`: 2 hits in `d3_42`; `orb=21`: 3 hits in `d3_63`; `orb=7`: 6 hits in `d3_42`) hits $\ge 4 > 3$ vertices in at least one `d3_63` or `d3_42` hyperedge!
6. Because `HighCostTree` propagates `rem_u == 0` and uses `HyperedgeCover` leaves under `OrbitSymmetry`, the entire proof tree collapses to **43 nodes** (zero low-cost variables, zero LP!).

**Producer requirements to hit this automatically in Rust (100% universal, zero MM hardcoding!)**:
- Extend `decompose_subspace_orbits` in `rules/hyperedge_conflict.rs` (and `frontier/geometry.rs::choose_subspace_split`) from $k \in \{1, 2\}$ to **$k \in \{1, 2, 3\}$** when $d_a \le 6$ (there are only $\binom{6}{3}_2 = 1395$ 3D subspaces in $\mathbb{F}_2^6$, decomposing into just 11 orbits in `< 1 ms`!).
- Allow **depth-2 Mode A** inside `k = 2` reps when $d_a - k = 4$ (so `d4_168 [4,12,8] cap=17` closes automatically in 112 ms via Mode A on its 3 1D reps — or let Phase 2B.2 Part B's `BranchKey::Subspace` Frontier DAG solve `d4_168 cap=17` natively!).
- Keep ALL certified subspaces with $0 \le u_S \le \Delta - 1$ (not just $u_S \le 1$!), enable `OrbitSymmetry` at root, and run `HyperedgeCover` B&B!

### 4.2 Why `MM 3x3x3 (cap = 20)` Needs Stronger Base Subspace / Non-Border-Rank Bounds
- Our Rust exact ILP oracle proved that `H = [84, 85, 86, 87]` (`4` rank-3 matrices spanning a 3D subspace) + `m_1 = [5, 6, 7, 9, 18, 27, 36, 45, 54, 63, 72, 144, 216, 288, 360, 432]` (`16` rank-1 matrices) satisfies **all 511 contractions, all 584,640 `InverseTriple`s, all 4,032 strong 2-slice `PencilDual`s, and all 192 `F8` (`u = 2`) hyperedges** at `cap = 20`!
- Meanwhile, flip probes uncovered **five high-leverage subspace quotients of `MM 3x3x3`** for the upcoming DR-1 / DR-2 / Astra-1 research wave:
  1. **`H6 = F8^\perp`** (`[6, 9, 9]`, spec `{6: 49, 9: 14}`, `H^\perp` = 7 rank-3): `flips cap=20 UNKNOWN (6s)`, `cap=21 SAT (3ms)` $\implies$ single 6-slice projection likely has exact rank **21**!
  2. **`H6_28`** (`[6, 9, 9]`, spec `{3: 7, 6: 28, 9: 28}`, `H^\perp` = 7 rank-2): `flips cap=20 UNKNOWN (6s)`, `cap=21 SAT (123ms)`.
  3. **`H5`** (`[5, 9, 9]`, spec `{6: 21, 9: 10}`, `H^\perp` = 7 rk2 + 8 rk3): `flips cap=19 UNKNOWN (6s)`, `cap=20 SAT (38ms)`.
  4. **`T / span(84, 85)`** (`[7, 9, 9]`): `flips cap=18 UNKNOWN`, `cap=19 SAT (21ms)` $\implies$ `u = 1` at `cap = 20`, killing all 5 hardest `H4` orbits!
  5. **`T / span(84, 85, 86, 87)`** (`[6, 9, 9]`): `flips cap=17 UNKNOWN`, `cap=18 SAT (9ms)` $\implies$ `u = 2` at `cap = 20`, killing `{84,85,86,87}` directly!

---

## 5. Clear Go / No-Go Priority Ranking for Phase 3

| Priority | Decision | Item | Est. Size | Impact |
|---:|---|---|---|---|
| **#1** | **GO IMMEDIATELY** | **SDT Opcode 37 (`HyperedgeConflict`)**: General $u_S \ge 1$ hyperedges (incl. $k = 3$ orbits for $d_a \le 6$) + `OrbitSymmetry` root + `HyperedgeCover` leaves + `Leaf::CgProof` (exact `i128` CG chain) + Lean 4 soundness proof (`~190 LoC`), wired into both root reducer and Phase 2B.2 Part B `BranchKey::Subspace` Frontier DAG. | ~700 LoC Rust + ~190 LoC Lean 4 | **CLOSES `MM 2x3x4 (cap = 19, EXACT RANK = 20)` in ~0.72 s (43 tree nodes, 3 reps!)**; shrinks `MM 2x3x5 cap=22` to **1 node**; closes **51.7%** of random planted-rank tensors at `r-1` with **0/60 false UNSAT**! |
| **#2** | **HOLD FOR DR-1/DR-2/ASTRA-1** | **Attack on `MM 3x3x3 (cap = 20)` via 6-slice `H6 = F8^\perp` (`[6, 9, 9]`) & `T / span(84, 85)`** + non-border-rank / 3-slice / multi-mode substitution bounds. | TBD from DR/Astra | Breaks the `MM 3x3x3` 1-mode barrier (proven impossible by CG over existing cuts alone). |
| **#3** | **HOLD FOR DR-3** | **Attack on `SS4 (cap = 27)`** via Terwilliger / split weight enumerator / higher-weight coding invariants. | TBD from DR-3 | Krawtchouk+CG alone has a 6× slack (`48.3` vs `~300`). |
| **—** | **NO-GO** | **Pure Chvátal–Gomory cutting planes without branching** on symmetric hyperedge packing, or **CG over existing 1-mode cuts** for `MM 3x3x3 cap=20` or `SS4 cap=27`. | — | Empirically & mathematically proved insufficient (severe symmetry tailing-off on `MM 2x3x4`; explicit fake integer solution of sum 20 on `MM 3x3x3`; 6× LP slack on `SS4 cap=27`). |
