# Pure Mathematical Research Track: Dual Geometry of ker(mu) and Common Zeros on the Segre Variety over F_2

## Hard Operational & Epistemic Rules

1. **Workspace & Repo Isolation (STRICT):**
   - Put ALL experimental code, Cargo project, data, CSV/JSON artifacts, and reports STRICTLY inside `/home/user/.gemini/antigravity-cli/brain/2eae3872-fa0f-4e23-8067-a0501946ba8c/scratch/astra_segre_dual/`.
   - Do **NOT** create, modify, or delete ANY file inside `/home/user/DEV/sudriter` (keep the git working tree 100% clean — our swarm is actively landing commits on `main`).
   - Do **NOT** inspect sibling scratch directories (`scratch/astra_*`, `scratch/math_*`) or anything inside `/home/user/DEV/sudriter`.
2. **Deliberate Isolation from Solver Concepts (CRITICAL):**
   - Do **NOT** read `crates/sudriter-core`, `crates/sudriter-cert`, `crates/sudriter-search`, `crates/sudriter-cli`, `lean/`, checkpoints, or previous solver logs.
   - Do **NOT** frame this investigation in terms of solver opcodes, SDT trees, quotient branching heuristics, or flip graphs.
   - Treat this strictly as a pure computational-algebra and extremal-combinatorics investigation starting from the primary mathematical definitions of the tensors below.
3. **Language & Tooling:**
   - Write **all created files** (Rust source code, comments, CSV/JSON artifacts, Markdown reports) **exclusively in English**.
   - Implement all tensor constructions, exact F_2 linear algebra, q-Krawtchouk transforms, syzygy enumerations, and verifiers in **Rust** (standalone Cargo crate inside `scratch/astra_segre_dual/`).
   - **Python** is permitted *only* as an optional secondary tool (e.g., for solving LPs/SDPs via scipy/highs/cvxpy and extracting exact rational dual certificates, which MUST then be independently verified in Rust using exact integer/rational arithmetic — zero floating-point trust).
   - Deliver your final summary message to the user in **Polish** (and write the full English report to `scratch/astra_segre_dual/report.md`).
4. **Rigor & Honesty:**
   - Construct every benchmark tensor directly from its mathematical definition over F_2.
   - Test every candidate lower-bound inequality or dual relaxation against **exact BFS ranks** on small tensors (zero false cuts).
   - Separate **proved bounds / exact rational duals** from **provable relaxation barriers (NO-GO)** and **open conjectures**. If a dual relaxation provably plateaus below the target rank, prove *why* (exhibit an explicit feasible primal vector or barrier) and state **NO-GO** bluntly.

---

## Mathematical Setup (Primary Objects)

Let F_2 be the binary field. For a 3-tensor T in A (x) B (x) C with dim A = a, dim B = b, dim C = c:
- Let V = A (x) B ~= M_{a x b}(F_2) (dim V = ab), let W = T(C^*) <= V be the slice space, and let Sigma = {x (x) y : x in A \ {0}, y in B \ {0}} subset V be the set of rank-1 matrices (|Sigma| = (2^a - 1)(2^b - 1)).
- Dually, T defines the bilinear multiplication map mu: A^* (x) B^* -> C, and the annihilator of the slice space is the **syzygy kernel**:
  W^perp = ker(mu) <= V^* = A^* (x) B^*,   dim ker(mu) = ab - dim W.
- **Exact Dual Characterization of Tensor Rank:**
  R_{F_2}(T) <= r  <=>  exists subspace K <= ker(mu) with dim K = ab - r such that Z(K)^perp = K,
  where Z(K) := {p in Sigma : phi(p) = 0 for all phi in K} = K^perp cap Sigma is the set of **common zeros of K on the Segre variety** Sigma (equivalently, dim <Z(K)> = r and W <= U := K^perp).

### Target Benchmark Tensors (All Constructed from First Principles over F_2)
1. **SS4**: Multiplication of two 4 x 4 symmetric matrices over F_2 (a = 10, b = 10, c = 16, dim ker(mu) = 84). Known interval: 27 <= R(SS4) <= 32. **Target question:** can dual methods on ker(mu) and Z(K) subset Sigma prove R(SS4) >= 28 (or higher), or where do they plateau?
2. **MM(3,3,3)**: Standard 3 x 3 matrix multiplication over F_2 (a = 9, b = 9, c = 9, dim ker(mu) = 72). Known interval: 21 <= R(<3,3,3>) <= 23. **Target question:** can dual methods reach >= 21 or break >= 22, or where do they plateau?
3. **SS3**: Multiplication of two 3 x 3 symmetric matrices over F_2 (a = 6, b = 6, c = 9, dim ker(mu) = 27). Fast calibration benchmark.
4. **Small Exact-BFS Control Suite**: All 2x2x2 (256), 2x2x3 (4,096), and sampled 3x3x2 tensors with exact BFS ranks (mandatory 0-false-cut soundness verification).

---

## Research Tracks

Focus the bulk of your depth on **Tracks 1 & 2** (which are genuinely new directions in rank-metric Delsarte & Segre-variety dual geometry), and keep **Track 3** as a fast calibration check (~10% of effort). Whenever a relaxation is too weak, exhibit an explicit feasible primal solution showing *what structural information the relaxation missed*.

### Track 1: Exact Anatomy of ker(mu) & Delsarte Bilinear Forms Scheme H_2(a, b) LP

For any linear subspace U <= M_{a x b}(F_2) and its orthogonal complement K = U^perp <= M_{a x b}(F_2), let A_i(U) = #{M in U : rank(M) = i} and A_j(K) = #{N in K : rank(N) = j} (0 <= i, j <= m := min(a, b)). They are linked by Delsarte's exact MacWilliams identity for the **bilinear forms association scheme** H_2(a, b):
  A_j(K) = (1 / |U|) * sum_{i=0}^m A_i(U) * P_j(i),
where P_j(i) are the 2-Krawtchouk eigenvalues of H_2(a, b).

**Tasks:**
1. **First-Principles Verification of P_j(i):**
   - Implement exact arbitrary-precision / BigInt computation of P_j(i) for H_2(a, b) in Rust.
   - Verify sum_{k=0}^m P_j(k) P_k(i) = 2^{ab} delta_{ij} AND exhaustively cross-check the MacWilliams identity on random subspaces of M_{3x3}(F_2) and M_{4x4}(F_2) by direct enumeration.
2. **Exact Rank Distribution of ker(mu):**
   - Compute A_i(W) directly for SS4, MM(3,3,3), and SS3 (all 2^c elements of W).
   - Transform A_i(W) via P_j(i) to obtain the **exact** rank distribution A_j(ker(mu)) of the entire 84-dimensional kernel of SS4 (and 72-dim kernel of MM(3,3,3)).
   - Independently enumerate **all rank-1 syzygies** in ker(mu) directly (pairs of nonzero vectors with (x (x) y) in W^perp: 1023^2 pairs for SS4, 511^2 for MM(3,3,3)) and verify exact agreement with A_1(ker(mu)) from the q-Krawtchouk transform! Compute the linear span and symmetry orbits of rank-1 syzygies inside ker(mu).
3. **Rank-Metric Delsarte LP for W <= U, K <= ker(mu):**
   - Formulate the exact LP over variables A_0(U), ..., A_m(U) at candidate rank r:
     - A_0(U) = 1, sum_{i=0}^m A_i(U) = 2^r,
     - A_i(U) >= A_i(W) for all i (from W <= U),
     - 0 <= (1 / 2^r) sum_{i=0}^m A_i(U) P_j(i) <= A_j(ker(mu)) for all j = 0, ..., m (from K <= ker(mu)!),
     - **Rank-1 basis constraint:** sum_{i=1}^k A_i(U) >= sum_{s=1}^k C(r, s) for every k = 1, ..., m (and when k < d_min(W), disjoint from W; also test valid W-coset separation bounds when d_min(W) >= 3, 4).
   - Solve across candidate ranks r for SS4, MM(3,3,3), and SS3.
   - **Strengthening test:** Tighten the LP via coset splits, exact relations between A_1(U) and A_2(U) (pair sums vs collisions), or rank-1 syzygy incidence caps.
   - Whenever infeasible, extract an **exact rational dual vector** and verify it independently in Rust (+ 0-false-cut check on BFS suite). Whenever feasible at a target r (e.g. r=27 for SS4 or r=21 for MM(3,3,3)), inspect the feasible A_i(U), A_j(K) to diagnose *exactly* what geometric constraint is missing.

### Track 2: Segre-Variety Common-Zero Geometry Z(K) subset Sigma Beyond Rank Histograms

Verify and exploit the exact character-sum identity for any K <= ker(mu) of dimension d = ab - r:
  |Z(K)| + (2^a + 2^b - 1) = 2^{r - ab + a + b} * sum_{t=0}^m A_t(K) * 2^{-t}.

**Tasks:**
1. **Quantify the Low-Rank Syzygy Bias:**
   - Using A_t(ker(mu)) from Track 1, determine the **minimum forced bias** in the rank distribution of K needed just to achieve |Z(K)| >= r.
   - Construct standard explicit witnesses from first principles (e.g., Laderman rank-23 for MM(3,3,3) and a standard rank-32 symmetric-matrix witness for SS4) and compare their actual A_t(U_sigma^perp) against both random codimension-(r-c) subspaces of ker(mu) and the LP's feasible primal solutions.
2. **Segre-Specific Obstructions Beyond Single-Matrix Rank:**
   Investigate all three genuinely geometric dual mechanisms on Z(K) subset Sigma:
   - **(2a) Rank-1 Syzygy Hyperplane Splitting:** Every rank-1 syzygy x^* (x) y^* in K forces Z(K) into {a : x^*(a)=0} x B union A x {b : y^*(b)=0}. Analyze the bipartite incidence structure of rank-1 syzygies in ker(mu) for SS4 and MM(3,3,3): how many linearly independent rank-1 syzygies can simultaneously vanish on a spanning set of r points in Sigma, and how does this cap A_1(K) <= M_1(r) inside Track 1's LP?
   - **(2b) Degree-2 / Quadratic Ideal Lift in F_2[Sigma]:** Since Z(K) is the zero locus of K, I(Z(K)) contains all pointwise products phi * psi (phi in K, psi in V^*) in the binary coordinate ring of Sigma. On small tensors and SS3 first, then scaling analysis for SS4 / MM(3,3,3), test whether degree-(2,2) vanishing ideals or rank-2 syzygy / Terwilliger-style coupling inside ker(mu) strictly beats the linear Delsarte LP.
   - **(2c) Coupled Three-Axis Dual Kernels:** Every rank-r decomposition simultaneously defines K_{AB} <= ker(mu_{AB}), K_{AC} <= ker(mu_{AC}), K_{BC} <= ker(mu_{BC}) of codimensions (r-c, r-b, r-a) whose common zero sets are the three projections of the SAME r points (a_i, b_i, c_i). Compute exact rank spectra of all three kernels for SS4 and MM(3,3,3) and test whether coupling the three Delsarte LPs strictly beats every single-axis dual bound.

### Track 3: Fast Calibration of Koszul/Young Algebraic Flattenings over F_2

Keep this concise (~10% of effort):
1. Compute exact theoretical upper ceilings of standard and subspace-restricted Koszul/Young flattenings for 10x10x16 (SS4), 9x9x9 (MM(3,3,3)), and 6x6x9 (SS3).
2. Compute exact F_2 ranks and lower bounds in Rust (including Strassen / Landsberg-Ottaviani equations over F_2) and confirm the sharp linear-flattening NO-GO ceiling relative to SS4 >= 27 and MM(3,3,3) >= 21.

### Track 4: Synthesis, Soundness Gate & Concrete Verdict

1. **Zero-False-Cut Verification:** Every positive lower-bound method from Tracks 1-3 MUST be tested in Rust against exact BFS ranks on the small control suite (2x2x2, 2x2x3, sampled 3x3x2) with **0 false cuts**.
2. **Cross-Tensor Comparison Table:** Report the exact proved lower bound (and best feasible relaxation bound) of every tested dual mechanism across SS3, MM(3,3,3), and SS4.
3. **Artifacts in `/home/user/.gemini/antigravity-cli/brain/2eae3872-fa0f-4e23-8067-a0501946ba8c/scratch/astra_segre_dual/`:**
   - Complete English report: `report.md`
   - Standalone Rust crate + exact rational dual verifier(s) + reproduction script `reproduce.sh`
   - Data tables (`ker_spectra.csv`, `lp_bounds.csv`, `flattenings.csv`, `bfs_soundness.csv`)

## Final Summary to the User (in Polish)

Present a blunt, structured summary **in Polish** covering:
1. **Main Table:** `Mechanizm dualny | SS3 (zakres) | MM(3,3,3) | SS4 | 0 fałszywych cięć BFS? | Werdykt (GO / NO-GO)`
2. **Key Structural Discoveries on ker(mu):** Exact rank distribution A_j(ker(mu)) for SS4 and MM(3,3,3), rank-1 syzygy anatomy, and how real witnesses (r=32 for SS4, r=23 for MM(3,3,3)) sit inside ker(mu) compared to the relaxation's feasible primal solutions.
3. **Exact Diagnosis of the Gap:** If a method beats current bounds (SS4 >= 28 or MM(3,3,3) >= 22), state the exact certificate and Lean 4 formalization complexity. If all tested relaxations plateau below target, state **precisely** what structural invariant separates the fake primal solution from a genuine Segre-closed K — and recommend the sharpest next mathematical angle.
