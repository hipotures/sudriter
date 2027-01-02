# ASTRA MM333 | Binary tensor rank over \(\mathbb F_2\)

**No-go for an independent proof of MM333 rank 23. Go for the rectangular certificates and the reusable proof rules.** The cube verifier proves \(21\le R\le23\). Neither unrestricted cap 21 nor unrestricted cap 22 was refuted. Two *conditional* LRAT proofs at each of these caps exclude every one- and two-label edit of a specified profile. The missing step is a cover of all other profiles.

| Input | Requested caps | Result of this replay | Upper witness |
|---|---|---|---|
| MM333, \(9\times9\times9\) | 21, 22, 23 | **21 open, 22 open, 23 SAT**. Cap 20 excluded independently by DP + LRAT and by Astra C | 23 terms supplied |
| MM244, \(8\times16\times8\) | 23 and higher | **23, 24 excluded**. 25 open here, 26 SAT | 26 terms checked |
| MM236, \(6\times18\times12\) | 29 | **29 excluded, 30 SAT. Exact rank 30** | 30 terms checked |

**Assurance level.** The lower bounds are mathematical arguments with executable finite checks. The main replay takes **18.591 s** on one local run, uses Python's standard library and independently checks solver verdicts, generated bounds and group actions. Python and the implementation of the lemmas remain in the trusted base. Lean 4 checked all three packed upper witnesses, the counting step and two conditional dimension inequalities. A complete Lean verifier for the lower bounds remains to be written.

Here “open” describes this implementation. [Tomar, section 9](https://arxiv.org/pdf/2610.11823) reports the binary cube result with about 530,000 vCPU-hours of builds. [Rudich and Rousseau, Table 1](https://arxiv.org/pdf/2610.01639) give a useful intermediate target with two 8-dimensional classes at 21. [Jeserigk’s registry entry](https://data.palomar-registry.org/entries/PALOMAR-2026-11-26-000064-v1.json) reports 26 for MM244. No external lower-bound table or theorem supplies a premise here.

**Checks at a glance.** Zero false exclusions on 72 random planted tensors and 8 additional controls. All 256 binary 2×2×2 tensors matched exact BFS. All 83 tampering attempts were rejected. The cube search covered 27,471,360 and 30,218,496 two-replacement choices at the two caps, counting repeated outcomes. Only the cap-20 split has an exhaustive root cover.

## What to replay

Unpack `ASTRA-MM333-evidence-v1.zip` in its own directory. Run without `-O`. A failed assertion, malformed proof, resource limit or incomplete branch gives no exclusion. Only a successful complete check for the stated scope counts.

```bash
export VISUALIS_SPOOL=/tmp/astra_mm333_vis
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
sha256sum --check --quiet SHA256SUMS
python3 -B verify.py
lean Kernel.lean
```

`verified.json` records the clean replay from an extraction containing no native binaries. The proof checker does not use this log as input. For the optional upper-layer enumeration and fresh searches, build the local helpers with `bash make.sh`. Then use `python3 -B verify.py --extended`, `python3 -B stress.py exact plants attacks` or `python3 -B universal.py input-MM333.json 22`. The last command is a quick arbitrary-input driver. It takes an F₂ JSON and a cap, chooses coordinates by rank and runs the fast leaves. The full proof API is in `certificate.py`, `two.py` and `cuts.py`.

To reproduce the heavier searches on a working copy, run the following in order. These commands overwrite generated evidence locally. The saved upper lists need no network access.

```bash
python3 -B setup_cases.py
python3 -B explore.py MM333 MM244 MM236
python3 -B sweep.py MM333 52000 14000 6
python3 -B local.py 42 17 22 21
python3 -B raised.py
python3 -B bench.py pack algebra abc dp rigidity proofs
python3 -B radius.py
python3 -B two.py 21 22
python3 -B cuts.py
python3 -B cut_orbits.py
python3 -B global_caps.py
python3 -B tightened.py
```

The project tree and Nodus tree were read-only throughout. Sudriter generated the tensors and an independent formula checked their entries. The cube also matched the supplied JSON. `controls.json` came from Astra 1. `rect.json` contains integer coefficient tables reduced modulo two and permuted into the supplied format, checked entry by entry. Sources are Jeserigk’s [4×2×4 coefficients](https://github.com/Justus42/matmul-rank-n2m/blob/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/YangBounds/Upper4x2x4.lean) and [3×2×6 coefficients](https://github.com/Justus42/matmul-rank-n2m/blob/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/YangBounds/Upper3x2x6.lean). Benchmark names, the matrix multiplication formula and reference answers occur only in fixture selection, checks and experiments. The mathematical rules operate on entries, dimensions, proposed subspaces and maps.

**Implementation limits.** The rules are tensor-independent. Search is incomplete. The packed input uses up to 32 entries per axis, the lattice driver handles a selected mode of dimension at most 9, and the graph budget is below 15,000 nodes. The small multiset pass is limited to dimension 6, the residual pass to 12 bits per remaining factor and cap 39, and the native subset traversal to 63 live labels. Failure to find a grid, automorphisms, lifts or a completed search gives no negative decision.

## 1. Restriction table and capacity theorem

Write \(T:A\times B\to C\) as \(\sum_{i=1}^{s} x_i\otimes b_i\otimes c_i\), with nonzero binary factors and \(s\le r\). A profile is the **multiset** of first labels. For \(S\le A\) store \(L(S)\le R(T|_S)\). For \(E\le S^*\) the terms whose local first labels lie in \(E\) vanish on \(E^\perp\) inside \(S\). Thus

\[
 \#\{i:x_i\in E\}+L(E^\perp)\le s\le r.
\]

Repeated hyperplane restriction gives the same annihilator for any basis of \(E\). For each \(y\in S\) the terms with \(x_i(y)=1\) number at least \(\operatorname{rk}T_y\). If the sum of their possible multiplicities \(\sum_{x(y)=1}\max(0,r-L(\ker x))\) is smaller, cap \(r\) fails. Increase the candidate lower bound only after such a contradiction or an exhaustive elimination. Multiset DFS at length \(r\) starts with \(L(S)=r\) already proved, so shorter lists have been covered.

**Orbit replay.** `lattice.py` infers candidate coordinate grids from equal kernels and images, solves for intertwiners, and checks invertibility and \(M(Gv)X=Y M(v)\) at every basis vector, with an optional transpose. Each edge stores three integers \((j,p,q)\) for a child and two group actions. Recompute the hyperplane, require equality of its transported span with the transported child, then derive the local dual map by change of basis. Every nonzero local label needs an edge lowering dimension by one. Correctness requires a cover. Neither group maximality nor a minimal number of representatives is needed.

The cube used lists of 168 and 336 actions, **496 representatives**, 15,311 edges, and **8,283,458 subspaces including zero**. Dimensions 0 through 9 had 1, 3, 14, 68, 162, 162, 68, 14, 3, 1 representatives. The 168 verified automorphisms fixing the first axis reduced the possible first chosen second factors from 511 to 15. Canonicalization uses the least member of an actual orbit. No assumption on the symmetries of a decomposition is made.

**Leaf facts used in replay**

* Flattening rank, maximum contraction rank and the dimension of an injective slice space are lower bounds. Passing to a hyperplane can also lose \(e\) dimensions of a different mode's support. Select \(e\) term factors independent modulo surviving support, then quotient by their span. This deletes the terms and remains injective on the child support. Add the larger of the two support drops to the child bound.
* Put \(d=\dim S\), \(f(y)=\operatorname{rk}T_y\). The binary evaluation code of a concise restriction has dimension \(d\), minimum distance at least \(\min_{y\ne0} f(y)\), and weights at least \(f(y)\). Use Griesmer, \(\sum f\le 2^{d-1}r\), and \(\sum_y {r-f(y)\choose k}\ge {r\choose k}2^{d-k}\) for \(2\le k\le\min(4,d,r)\) by counting zero-coordinate subsets. Systematic generators give \(d\) independent contractions of rank at most \(r-d+1\). Also \(\mathbb E_y2^{-f(y)}\ge(3/4)^r\) by expanding the product of \((3+(-1)^{x_i(y)})/4\). Character averages are nonnegative. All tests are integral.
* For a pencil \(M,N\), let \(e=\dim(M\ker N\cap N\ker M)\) and \(e'\) be the transpose analogue. Then \(2r\ge\operatorname{rk}M+\operatorname{rk}N+\operatorname{rk}(M+N)+e+e'\). For \(e\) independent shared images choose \(2e\) preimages giving the two separate outputs. They are independent. Kill their image span on the output and quotient the input dual by \(2e\) factors restricting to a basis there. The surviving input support annihilates the preimages and injects through this quotient. Each rank drops by \(e\), and transpose witnesses survive because their functionals annihilate the shared images. Repeat on the transpose and count the two contractions per remaining term. This is the singular-pair argument in Nodus `src/tensor_f2/reduce/pencil.rs`.
* In an invertibly normalized square pencil \(I,X\) of size \(n\), \(r\ge n+\operatorname{rk}X-\operatorname{rk}X^2\). Choose \(n\) independent output columns among terms active in \(I\). In this basis \(X=D+F\) with binary diagonal \(D\) and \(\operatorname{rk}F\le r-n\), by subtracting \(D I\). For \(J=\operatorname{im}X\cap\ker X\), \(FJ\subseteq\operatorname{im}D\) and \(J\cap\ker F\subseteq (I-D)\operatorname{im}F\). Hence \(\dim J\le\operatorname{rk}F\).
* A degree-\(p\) Koszul flattening on \(d\) slices costs at most \({d-1\choose p}\) rank per simple tensor, by wedging with one basis vector. Binary exterior powers retain zero diagonal. For three slices including an invertible one, reduction gives rank \(2n+\operatorname{rk}[X,Y]\) at \(p=1\). The cube had commutator rank 9 at masks 84, 10, 258, hence bound 14. The projected five-slice Koszul test at masks 1, 10, 84, 160, 256 gave \(90/6=15\).

| Input | Orbit count | Basic DP | Best tested projected Koszul | Astra A / B / C including fallback | Skew |
|---|---:|---:|---:|---:|---:|
| MM333 | 496 | 19 | 15 | 19 / 19 / 21 | 18 |
| MM244 | 86 | 23 | 20 | 24 / 24 / 24 | 25 |
| MM236 | 31 | 27 | 24 | 29 / 29 / 29 | 30 |

Astra A/B/C were ported from the supplied `../astra1/ASTRA1_REPORT.md` and checker. A bounds simultaneous lifts, B couples transfers to fibre occupancy, C refines B by projected incidence. Their raw SDT leaves replay independently. The 17 cube restrictions of dimensions 7 and 8 got no additional increase from these searches (`nested.json`). The independent DP + LRAT route needs none of A/B/C.

## 2. Residual and split proofs

**Residual deletion.** At each contraction let \(M\) have rows indexed by the second mode, and let \(n\) be the number of remaining active labels. Reject if \(\operatorname{rk}M>n\). When equality holds, deleting an active pair \(bc^t\) must lower rank. This is equivalent to \(b\in\operatorname{col}M,\ c\in\operatorname{row}M,\ c^tz=1\) for any solution \(Mz=b\), by restriction to the rank block. With one spare term, \(b\notin\operatorname{col}M\) forces \(c\in\operatorname{row}M\), since two outside factors increase rank. Enumerate all remaining \(b\), solve the affine equations in \(c\), XOR the update at every affected contraction and recurse. If any completion survives, the profile is open. A budget exit cannot prove a cut.

**G7 in higher dimensions.** For \(S\le A\) let \(H\subseteq S^*\otimes B^*\) be the image of the third-mode flattening of the restriction. It lies in the span of the \(n\) active \(x_i|_S\otimes b_i\). When \(n=\dim H\) each must lie in \(H\). Intersect these linear conditions across restrictions. When \(n\le\dim H+1\) the nonzero cosets must all agree over \(\mathbb F_2\). Intersect the possible common values forced by terms that cannot take zero, then remove incompatible choices to a fixed point. The same applies with the other factor. The argument remains necessary for any selected subset of labels and any upper bounds on activity.

**Split and idempotence.** Reshape the first coordinate as a grid and regroup the four indices into a matrix \(P\). A term contributes rank at most \(w(x_i)\), the rank of the reshaped first label. Thus \(\sum w\ge\operatorname{rk}P\). For square invertible \(P=XY^t\) using \(m=\sum w\) columns, \(\Gamma=Y^t P^{-1}X\) satisfies \(\Gamma^2=\Gamma\), \(\operatorname{rk}\Gamma=\operatorname{rk}P\), \(\operatorname{rk}(I-\Gamma)=m-\operatorname{rk}P\). The cube control gave \(m=31\), rank 27, complement rank 4.

At zero excess \(\Gamma=I\). A full-weight diagonal block forces \(H(c_i,b_i)=(I\otimes c_i^t)P^{-1}(I\otimes b_i)\) invertible, up to invertible block bases. A second full-weight term requires \(H(c_i,b_j)=0\). `full_pair` checks that whenever an invertible block is possible, \(b\mapsto H(c_i,b)\) is injective, by rank or exhaustive image enumeration. Then there can be at most one full-weight term at equality.

**Unconditional cap 20.** After 88 successful internal exclusions the first table gives 20 at the root and 19 in each codimension-one class. At cap 20 each label occurs at most once. As \(P\) has rank 27, the heavy labels \(w>1\) supply at least 7 units of \(\sum(w-1)\). A heavy pivot must occur. Verified weight-preserving actions reduce it to 10 or 84. Each branch encodes the pivot, subspace capacities for selected pairs, triples and affine quadruples, weighted threshold and equality obstruction. Both are UNSAT. This covers all decompositions of length at most 20.

**Independent upper layers.** Optional replay validates each retained incidence row from its generating basis, checks stabilizers, then uses a native subset traversal. Saturated rows remove further choices. A lexicographically minimal full subset cannot have a prefix mapped to a smaller prefix, since the sorted image of the full subset begins no later. Five exhaustive traversals and three elementary promotions give 20 at **all three** codimension-one classes and 21 at the root. The following table is the entire nontrivial upper-layer search. IDs refer only to this generated graph.

| Node / cap | Live labels | Rows | Actions | Prefixes | Final trials | Profiles needing residual DFS |
|---|---:|---:|---:|---:|---:|---:|
| 9 / 18 | 39 | 5,168 | 12 | 360,410 | 6,196 | 3 |
| 8 / 18 | 42 | 6,958 | 32 | 233,460 | 1 | 1 |
| 7 / 18 | 44 | 8,687 | 16 | 577,414 | 332 | 34 |
| 5 / 18 | 39 | 5,806 | 128 | 28,899 | 0 | 0 |
| 1 / 19 | 42 | 20,101 | 1,152 | 383,366 | 278 | 0 |

## 3. Where the cube search stops

The exact integer relaxation uses unary occurrence thresholds, total mass \(r\), and the rearranged rank bound. Any shorter decomposition of this nonzero tensor can be extended to exactly \(r\) nonzero terms by splitting \(b\) into two nonzero summands in dimension at least two. Each violated row supplies a clause forbidding the simultaneous observed multiplicity thresholds inside that subspace. The separator walks all **8,283,457 nonzero subspaces** in echelon order. The proof checker needs only the supplied rows and recomputes their capacities.

| Cap | Violations in four initial models | Three more models after neighborhood and G7 cuts | Cuts generated across both passes | Nodus wall, both passes |
|---|---|---|---:|---:|
| 21 | 4,023 / 2,923 / 5,804 / 5,103 | 3,365 / 3,046 / 3,039 | 680 | 0.315 s |
| 22 | 20,238 / 14,499 / 14,692 / 16,893 | 20,559 / 19,536 / 21,091 | 446 | 0.534 s |
| 23, pinned control | 0 | 0 | 0 | 0.080 s |

All these Nodus exits were 10. Assignments satisfy the active CNF. Only the complete term list demonstrates SAT for the tensor. The second pass uses earlier cuts plus three minimal incompatibilities and the bound \(\#(\mathrm{supp}(V)\cap V_r)\le r-3\) for the corresponding distinct-label anchor \(V_r\). The last generated cuts are logged even when there is no further round. The per-call solver budgets were 400 ms and 650 ms, respectively. The remaining global CNFs had 116,889 and 225,721 clauses in their last solved versions.

Separately, deterministic local search from shortened control lists found anchors `v21.json` and `v22.json`. Their **second JSON elements** are the exact profiles. Both pass every final-table capacity, even though neither lifts.

| Length | Split weight | Tight nonzero subspaces | Tight / excess-one flattening tests | Result |
|---|---:|---:|---:|---|
| 21 | 27 | 679 | 22 / 94 | empty tight intersection |
| 22 | 30 | 249 | 28 / 111 | inconsistent nonzero cosets |
| 23 control | 31 | 178 | 18 / 84 | all factors survive |

Write \(N(S)\) for the number of labels nonzero on the row span \(S\). Three compact, independently replayable **forbidden conjunctions** were extracted. The integers are little-endian bit masks.

| Required labels | Simultaneous upper limits on activity | Distinct images under checked actions |
|---|---|---:|
| 98 | \(N(327,56)\le9,\ N(341,18)\le9\) | 28,224 |
| 219, 438, 65, 32 | \(N(2,260,32)\le10,\ N(309,56)\le10,\ N(433,448)\le10\) | 56,448 |
| 219, 8 | \(N(34,56)\le9,\ N(73,258)\le10\) | 56,448 |

These implications need no cap, DP table or claim of exhaustiveness. All their symmetry images were checked against the upper control. Only the three representatives were added in the second global pass.

**Conditional neighborhood theorem.** At \(r=21,22\) no decomposition of length exactly \(r\) has at least \(r-2\) of the distinct first labels of \(V_r\). Delete two anchor slots and insert an arbitrary unordered pair of nonzero labels with repetition, permitting reinsertion. A row with slack \(s\) and \(d\) deletions inside permits at most \(s+d\) new members inside. Only slack 0 and 1 can constrain this move. The one-edit proof uses only tight rows. Both use the weaker, independently checked first table. The two-edit sets include the one-edit sets.

| Cap / radius | Slot choices × fills | Surviving moves | Distinct profiles | Single-slot exclusions | DFS profiles | DFS nodes / updates | Clean replay incl. LRAT |
|---|---:|---:|---:|---:|---:|---:|---:|
| 21 / 1 | 10,731 | 28 | 8 | — | 8 | 264 / 256 | 0.375 s |
| 22 / 1 | 11,242 | 64 | 43 | — | 43 | 1,457 / 1,414 | 1.678 s |
| 21 / 2 | 27,471,360 | 395 | 53 | 41 | 12 | 1,460 / 1,448 | 2.101 s |
| 22 / 2 | 30,218,496 | 4,467 | 3,397 | 3,238 | 159 | 4,386 / 4,227 | 6.782 s |

There are \( {r\choose2}{512\choose2}\) raw choices. Counts include duplicates across deletion choices. For radius two the replay validates 602 + 26,768 and 249 + 3,602 tight and one-slack rows. Bit masks intersect possible factor pairs over all contractions, using the fixed-axis symmetry individually for each possible distinguished slot. DFS handles the exceptions. The CNF requires a deletion choice and a permitted fill for it. Each impossible combination gets a clause only after its residual test succeeds. **The LRAT files alone certify the resulting Boolean contradictions. The mathematical exclusions require the row and residual checks as well.**

## 4. Universal skew-augmentation theorem

This finite-field specialization of [Yang v3, sections 3–4](https://arxiv.org/pdf/2609.14393) gives both rectangular lower bounds. It uses no test that the tensor is a matrix product.

Choose any axis order. Let \(d=\dim\operatorname{span}T(A,B)\). Over a checked binary extension \(K\), supply \(L,P_1,\ldots,P_k,Z\in A_K\) with \(k=2\) or 3, and two matrices \(Y,X:K^m\to B_K\), \(m\ge k\). Require

1. the coordinates of \(L\) are binary independent, \(Y\) has rank \(m\), \(T_LY=T_{P_i}Y=0\) for every \(i\), and \(T_LX=T_ZY\),
2. for every **binary** nonzero \(x\in B\), the \(k+1\) vectors \(T_Lx,T_{P_1}x,\ldots,T_{P_k}x\) are \(K\)-independent.

Compute \(g=\operatorname{rk}[T_{P_i}X]_i\bmod\operatorname{im}(T_ZY)\) by horizontal concatenation. Then a decomposition of length \(s\) requires integers \(h,p,q\) with
\[
 s\ge d+m+h,\qquad k\le q\le\min(h,km),\qquad g+p\le q+kh .
\]
For \(k=2\), require \(0\le p\le\min(m,2q)\) and \(2p-q\ge\min(2,m-p)\). For \(k=3\), require \(2p\ge9+q\).

**Proof.** Write \(\beta(x)_j=b_j(x)\), \(We_j=x_j(L)c_j\) and \(S_i=\operatorname{diag}(x_j(P_i)/x_j(L))\). Use \(D_Z\) for the corresponding diagonal for \(Z\). Each nonzero linear combination of \(I,S_1,\ldots,S_k\) is injective on the evaluation space \(\beta(B_K)\), and \(\beta\) is injective. Indeed a killed nonzero input has a nonzero binary component with evaluation support contained in its support. Applying \(W\) would contradict test 2. Thus the multiplier space \(M\) has dimension \(k+1\).

Set \(H=\ker W,\ J=\operatorname{im}\beta Y\subseteq H,\ D=H/J,\ h=\dim D\). Since \(\operatorname{rk}W\ge d\), the cost follows. Let \(F_i:J\to D\) be multiplication by \(S_i\) modulo \(J\). Let \(q=\dim\sum_i F_iJ\), and \(p\) be the rank of the map on symmetric zero-diagonal arrays \(v_{ij}\in J\) sending them to \((\sum_j F_jv_{ij})_i\). For any nonzero \(U\le J\), choose \(v\in U\) with the smallest possible last nonzero coordinate index. Then \(Mv\) has dimension \(k+1\), and \(U\cap Mv\) has dimension one by cancellation of that last coordinate. Hence \(\dim MU\ge\dim U+k\), giving \(q\ge k\).

The map \(D^k\to C_K\) formed by the \(WS_i\) kills the skew image by commutation and characteristic two. Its rank is at most \(kh-p\). The lifted vector \(\xi=\beta X+D_Z\beta Y\) lies in \(H\). Modulo \(T_ZY\), the outputs \(T_{P_i}X\) are \(WS_i\xi+WD_Z S_i\beta Y\). The second terms factor through the horizontal image of dimension \(q\). This proves the lift inequality.

For two displacements put \(N=\ker F_1\cap\ker F_2\), of dimension \(m-p\). The map \(v\mapsto(S_2v,S_1v)\) sends \(N\) into the kernel of the horizontal map. Inside this kernel \(N^2\) has codimension \(2p-q\). Its preimage \(U\le N\) satisfies \(MU\subseteq N\). Either \(U=0\) or growth costs two dimensions, which proves the bound.

For three displacements choose three coordinate tests independent on \(J\). A nonzero multiplier killing the three coordinates still maps \(J\) injectively, and its image meets \(J\) in dimension at most \(m-3\). The maximum rank \(\rho\) of a linear combination of the \(F_i\) is therefore at least 3. Make that combination \(F_1\). Congruence on alternating arrays preserves the skew rank. Slots 12 and 13 contribute at least \(2\rho\) in outputs 2 and 3. In those outputs modulo \(\operatorname{im} F_1\), slot 23 contributes at least \(\lceil(q-\rho)/2\rceil\) since the two projected images together span dimension \(q-\rho\). Hence \(2p\ge3\rho+q\).

| Input | Binary modulus, decimal | \(d,m,k,g\) | First feasible \(h,q,p\) in the inequality test | LB | Witness bytes | Replay |
|---|---:|---|---|---:|---:|---:|
| MM333 | 515 | 9,6,2,6 | 3,2,2 | 18 | 514 | 4.89 ms |
| MM244 | 283 | 16,4,3,12 | 5,3,6 | 25 | 413 per cap | 4.01 / 3.95 ms |
| MM236 | 67 | 18,6,2,12 | 6,2,2 | 30 | 543 | 60.94 ms |

Feasibility of the inequalities gives no decomposition. At MM244 cap 25 only \(h=5,\rho=3\) and \((q,p)\in\{(3,6),(4,7),(5,7),(5,8)\}\) remain. `frontier.py` also verifies a swap taking the mask space to the other side's \(Y\) and conversely. Every four-position basis of the evaluation code of \(Y\) must then be a basis of the mask evaluations, and conversely. Otherwise a nonzero multiplier vanishing there would have rank four modulo \(J\), contradicting \(\rho=3\). This necessary condition remains unresolved.

## 5. Certificates and engineering record

`cube.dp` is 152,553 bytes. Canonical frames are sorted compact ASCII JSON with `version, bind, cap, scope, body`. The binding is SHA-256 of `sudriter-v2`, three dimension bytes, a little-endian 64-bit cap and little-endian 32-bit entries. The checker uses the caller's tensor, cap and scope, reconstructs the frame, and rederives the mathematics. Digests alone never imply correctness. Lattice and implication scopes use a reserved cap of zero. The lattice body carries generators, edges, ordered `[node,cap]` steps and derived vectors. The core verifier recomputes the first vector and ignores the optional second one. `--extended` checks both. `*.skew` contains the axis permutation, degree, masks, \(Y,Z,X\). The checker verifies the modulus by exhaustive small polynomial division. `*.sdt` uses the earlier research frame with rule bytes 241–243, canonical variable-length size and JSON. These are standalone research leaves.

`local*.dat` and `r2-*.dat` bind a replacement radius, the exact anchor and cap, with a list of subspace bases. Omitting rows weakens the filtering and creates more obligations. `cut*.dat` binds the side, required labels and activity tests. The regenerated CNF must match DIMACS byte for byte. ASCII LRAT replay checks live IDs, deletions, unit chains to contradiction, all complementary pivot clauses for RAT, and a final empty clause. Unsupported traces are rejected. The generated proofs also passed external `lrat-check`. Nodus used one thread, `--no-xor --lrat --print-model --no-telemetry` inside the study wrapper. No other SAT solver was used.

| File stem | Scope | Variables / clauses | LRAT bytes | Additions / RAT | Hints checked | Nodus / Python / external, ms |
|---|---|---:|---:|---:|---:|---:|
| split20-10 | pivot 10 | 927 / 4,436 | 250,127 | 1,703 / 305 | 40,727 | 10.08 / 60.08 / 16.58 |
| split20-84 | pivot 84 | 1,125 / 5,636 | 380,461 | 1,846 / 395 | 62,440 | 11.71 / 96.37 / 18.33 |
| local21 | radius 1 | 533 / 542 | 2,589 | 27 / 0 | 567 | 1.13 / 0.53 / 12.79 |
| local22 | radius 1 | 534 / 578 | 3,243 | 52 / 0 | 628 | 1.30 / 0.64 / 12.99 |
| r2-21 | radius 2 | 513 / 607 | 5,990 | 221 / 0 | 828 | 1.71 / 1.09 / 13.22 |
| r2-22 | radius 2 | 3,187 / 4,700 | 62,475 | 971 / 703 | 6,573 | 8.17 / 116.49 / 15.94 |

**Search and replay timings.** AMD Ryzen 9 7950X3D, Python 3.14.4, Lean 4.36.0. Wall-clock samples are single runs. Basic orbit/leaf passes took 0.428, 0.128 and 0.009 s for MM333, MM244, MM236. The 8.463 s cube pilot made 548 attempts, with 88 exclusions, 87 surviving searches, 178 global and 195 local budget exits. Only the 88 exclusions entered the proof. Clean graph replay took 0.227 s and multiset replay 6.693 s for 129,918 prefixes, 642 profiles, 30,612 residual nodes and 29,970 pair updates. Both heavy branches combined took 0.186 s to replay. The optional upper layers took another 1.879 s in a separate run. Full per-case data are in `verified*.json`, `counts.json`, `abc.json`, `leaves.json`, `proof_runs.json`, `r2-*.json`, `rigidity.json` and `global.json` / `tightened.json`.

**Attempts to falsify the checks**

* Zero false exclusions on 72 random concise planted tensors, seed 2070311, dimensions 2–4 by 2–5 by 2–5. Eight additional scrambled structured positives passed. Of the 80, 76 ran through the orbit, residual and rigidity path with 2,103 subspace checks. Four larger ones exercised the skew rule directly. Eighteen also had pinned Nodus models. Planted length is an upper bound. The driver separately checked all 72 again. Main suite 0.606 s, driver 0.462 s.
* Exhaustive BFS from zero using all 27 nonzero simple \(2\times2\times2\) tensors classified 256 entries by ranks 0–3 with counts 1, 27, 162, 66. The verified lower bound agreed in all 256 cases, 0.269 s.
* **83/83 corruptions rejected** in 1.671 s, including semantic edits with fresh serialization, false caps, wrong anchors and scopes, singular generators, missing edges, invalid promotions, lost pivots, forged slack, corrupted masks and lifts, bad upper terms, swapped CNF or LRAT, missing hints, fabricated RAT and truncated proofs. See `attacks.json`. Passing finite tests gives no proof of implementation correctness.

**Lean plan.** `Kernel.lean` uses `decide +kernel` on the three packed reconstructions, with explicit term bounds. The kernel also checked the filter count, capacity arithmetic and both conditional rectangular inequalities. `lean.log` records only `propext` and, for the arithmetic/counting lemmas, `Quot.sound`. No `sorry` or native decision axiom. The run took 0.418 s. Remaining work in dependency order follows.

1. Give packed labels and matrices semantics over `ZMod 2`. Prove XOR, transpose, restriction, rank witnesses and the packed reconstruction equivalence to a sum of simple tensors. For extension arithmetic verify irreducibility and use multiplication matrices or a proved field instance.
2. Prove the leaf bounds and skew theorem, then verify every edge and propagate \(L(S)\) by induction on dimension. Express occupancy using a filtered list to preserve repetitions. Prove that canonical prefix pruning retains a minimum orbit member.
3. Prove that contraction updates preserve every completion, that the affine solver enumerates all options and that every domain deletion follows from a rank condition. Use explicit termination measures on slots and finite sets. Treat exhaustion of fuel as unknown.
4. Prove the one-way map from a decomposition satisfying the declared scope to a Boolean model. Check LRAT satisfiability preservation and coverage of all pivot branches. Give conditional exclusions a distinct proposition requiring the overlap premise. Only a separate cover theorem may remove it.

**Provenance.** The supplied `ds01.rap`, `ds03.rap`, `ASTRA1_REPORT.md` and Nodus README informed the rule selection. The initial Sudriter revision was `57f246e0`. The shared checkout advanced during the work. The initial revision identifies the starting tree only. Nodus was `2541d7c3`. No repository files were written or committed. The requested isolated Visualis spool was validated and archived as `visualis_spool/` with `experiments.json`, 210 records from 70 runs, 68 completed and 2 failed pilots. One early proof-check assertion and one interrupted infeasible planted dimension were superseded by successful reruns. Central receipt was not confirmed. All matching temporary directories were removed.

**Decision.** Port the two rectangular witnesses and the capacity/conditional proof distinction first. For MM333 the next useful target is to raise the two heavy codimension-one classes from 20 to 21, or prove an equivalent cover. Then at cap 21 every heavy label would be forbidden while the rank-27 split requires one. The present table leaves both classes at 20. Cap 22 would still require a further cover.

