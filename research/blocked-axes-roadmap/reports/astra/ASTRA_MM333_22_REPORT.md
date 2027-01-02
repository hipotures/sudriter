# ASTRA MM333 · Binary rank at caps 21 and 22

**GO for cap 21.** The supplied binary tensor has no decomposition of length at most 21. Both heavy hyperplane classes reach 21 by a fresh bottom-up replay. The 23-term decomposition reconstructs every entry.

**NO-GO for a complete cap-22 exclusion in this run.** The independently replayed interval is
\[
  \boxed{22\ \le R_{\mathbb F_2}(\langle3,3,3\rangle)\ \le 23}.
\]
At length 22 the replay requires split weight at least 28, excludes five further weight distributions and rules out an entire radius-three neighborhood. A global cover is missing.

**Assurance.** All decisions use finite exact arithmetic. The checker trusts no optimizer, rank table, SAT answer, timing, search log or unchecked orbit claim. It recomputes the mathematical checks from the public input and proposed frame. Python, the C++ evaluator and their execution environment remain in the trusted base. Lean checks the generic final implication, counting lemmas and packed upper witness. Full kernel verification of the lower search is outstanding.

## Replay

The review archive [ASTRA-MM333-22-evidence-v1.zip](ASTRA-MM333-22-evidence-v1.zip) is 121,834 bytes. It contains source and data only. Extract into a fresh directory, enter it and run

```bash
bash replay.sh
```

The launcher checks SHA-256, compiles locally, then runs the following command. Python assertions must be enabled. Linux, Bash, Python 3.10+ and a C++20 compiler suffice. The native fast path uses AVX-512 when available. A scalar path is included.

```bash
python3 -B check.py input-MM333.json 21 bound.sdt --upper upper.json --output latest.json
```

Only a successful exit with `VERIFIED` for the caller's tensor and cap proves the claim. An exception, limit, incomplete traversal or failed assertion supplies no negative verdict. The main command needs no prior project, Lean, Nodus, third-party Python packages or network. The optional commands below run in the extracted directory after the build.

```bash
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1 VISUALIS_SPOOL=/tmp/astra_mm333_22_vis
python3 -B study22.py input-MM333.json 21 bound.sdt anchor.json --radius 3 --log latest22.json
python3 -B stress.py positive bfs plants slots tamper
python3 -B leancheck.py local
CXX=clang++ ARCH='-march=x86-64-v3 -DEXTRA_CHECKS' LABEL=scalar bash replay.sh
```

The final two commands require Lean 4.36.0 and Clang on x86-64-v3 respectively. The Visualis producer writes only local records. Preserve pending records by moving that spool to a fresh archive directory after reruns.

| Input or evidence | Bytes | Role |
|---|---:|---|
| `input-MM333.json` | 660 | Explicit caller input, separately compared with the matrix product formula |
| [bound.sdt](proof/bound.sdt) | 149,880 | Complete lower certificate with graph, proposed lower vector and coordinate grid |
| `upper.json` | 269 | 23 triples of nonzero labels |
| `anchor.json` | 75 | Conditional scope at length 22, first labels only |

SHA-256 of `bound.sdt` is `c66ce023cc98c6eeaf3dafd0f673f58a8245e600e75aa8dc4138a92c14f58c84`. The archive digest is `cc816d90ffe13b7c8f800191824d40e8700c363c99b9bd23c3bde54ad1e24a96`.

## 1. Why the root closes

Write the arbitrary binary tensor as \(T=\sum_{i=1}^{s} x_i\otimes b_i\otimes c_i\), omitting zero terms. Its contraction at \(y\) is the binary matrix \(T_y=\sum_i x_i(y)b_ic_i^t\). Let \(L(S)\) be a proved lower bound on the restriction to \(S\) of the first input.

**Capacity theorem.** For any \(E\le S^*\), every decomposition of the restriction satisfies
\[
  \#\{i:x_i\in E\}+L(E^\perp)\le s .
\]
Here labels are in local coordinates and multiplicities count. Restricting to the common kernel removes precisely those terms. This proves the inequality even if the remaining list can be shortened.

**Split theorem.** Place the first coordinate in any bijective rectangular grid \(G\). Put \(P_{(i,u),(j,v)}=T_{G_{ij},u,v}\) and \(w(x)=\operatorname{rk} [x_{G_{ij}}]\). A simple term contributes a Kronecker product of that label matrix with \(bc^t\), of rank at most \(w(x)\). Hence \(\operatorname{rk}P\le\sum_i w(x_i)\). At cap \(r\), take at most \(r\) largest weights from the multiset with \(\max(0,r-L(\ker x))\) copies of each nonzero \(x\). Their sum bounds the possible split rank from above.

The input uses row-major matrices, output bit 0 first. Its checked split is a \(27\times27\) matrix of rank 27. The graph gives the following complete enumeration of all 511 nonzero labels.

| Weight | Number | Hyperplane node | Proved \(L\) | Maximum copies at 21 | Maximum copies at 22 |
|---:|---:|---:|---:|---:|---:|
| 1 | 49 | 1 | 20 | 1 | 2 |
| 2 | 294 | 2 | 21 | 0 | 1 |
| 3 | 168 | 3 | 21 | 0 | 1 |

A list of length at most 21 would have split weight at most 21. Since \(27>21\), this excludes **every** such list. No symmetry, distinctness or proximity to a known algorithm is imposed on the sought decomposition. The split alone does not close cap 22.

## 2. Deriving the table from entries

**Restriction graph.** Start at the identity basis. At a node with basis \(S\) of size \(d\), require one checked edge for every nonzero \(d\)-bit local label. Verify the proposed invertible maps on every basis slice, allowing interchange of equal-size remaining modes. Each map satisfies \(M(Gy)X=Y M(y)\) or its transposed version, with slices viewed as maps. Compose verified actions only. For each edge check that the transported local hyperplane and transported child have equal reduced spans. Compute the pullback of further labels by changing basis. Every lookup descends strictly in dimension. Induction therefore validates every capacity used by a parent, regardless of whether the group is maximal.

The two action lists have lengths 168 and 336. The graph has 496 representatives and 15,311 edges. The replay starts from zero and checks each proposed target in increasing dimension. It reuses the supplied graph proposal. It consumes no previous table as an axiom.

**Elementary rules.** Use the three flattening ranks and child monotonicity. A child may also lose \(e\) support dimensions on a different mode. Choose \(e\) parent term factors independent modulo that child's support and quotient by their span. This deletes at least \(e\) terms while acting injectively on the child support. Restricting the first axis then proves \(R_{\rm parent}\ge L_{\rm child}+e\). Take the larger of the two losses. At any proposed length \(r\), if
\[
 \sum_{x(y)=1}\max(0,r-L(\ker x)) < \operatorname{rk}T_y
\]
for a contraction \(y\), even all possible active terms cannot supply its rank.

**Square-zero pencil rule.** Normalize an invertible component to \(I_n\) and call the other matrix \(X\). If \(X^2=0\), then \(r\ge n+\operatorname{rk}X\). Choose \(n\) terms active in \(I\) with independent left factors and change basis by similarity to make them coordinate vectors. Let \(D\) be their diagonal of coefficients in \(X\). In \(F=X-DI\) these \(n\) terms cancel and each other term contributes rank at most one. For \(J=\operatorname{im} X\subseteq\ker X\), \(DJ\subseteq\operatorname{im}F\cap\operatorname{im}D\) and \((I-D)J=(I-D)\operatorname{im}F\). The two right-hand dimensions sum to \(\operatorname{rk}F\), since \(D^2=D\). This proves the rule. It handles the difficult size-nine pencil with normalized square-zero rank three.

**Exhaustion.** Each new trial at \(r\) starts with \(R\ge r\) established. It suffices to rule out exactly \(r\) terms. The checker enumerates bounded multiplicity vectors. At larger nodes it expands labels to ordered slots and requires the first \(m\) slots for multiplicity \(m\). It checks every retained incidence row from its generating basis. Missing rows can only expand the search. Saturating a capacity drops its later slots. Larger rows are tested on complete candidates.

The search keeps a lexicographically minimal sorted list under verified stabilizers. If the image of a prefix sorts earlier, the corresponding full image starts no later than that earlier prefix. This contradicts minimality. Slot permutations must preserve the copy counts and slot order. Testing only some actions or only early depths is safe. For parallel traversal a deterministic function of the selected prefix assigns a subtree to one worker. All shard indices must pass.

**Residual theorem.** At each nonzero contraction maintain its residual matrix \(M\) and remaining activity \(n\). Reject if \(\operatorname{rk}M>n\). If equality holds, deleting an active pair \(bc^t\) must lower rank. Equivalently \(b\in\operatorname{col}M,\ c\in\operatorname{row}M,\ c^tz=1\) for any solution \(Mz=b\). Reduce to the invertible rank block to see the last condition. If \(\operatorname{rk}M=n-1\), two outside factors would raise rank, so \(b\) lies in the column space or \(c\) in the row space. Intersect these constraints, solve the remaining affine equations exactly, XOR each update at every affected contraction and recurse. At zero remaining terms all contractions must vanish.

**Repeated labels.** In a shortest list the \(p\) pairs sharing one label have independent second factors and independent third factors. Otherwise their matrix sum has rank below \(p\) and fewer terms suffice. A change of basis within this block can make any nonzero combination of second factors the first one, compensating by the inverse transpose on third factors. If the admissible second space from tight contractions has dimension \(m\), its first \(m-p+1\) basis vectors span a space meeting that \(p\)-space nontrivially. With this choice fixed, adding combinations of the other \(p-1\) third factors is still possible, with compensating changes of the second factors. Thus the affine space for the first third factor must have dimension at least \(p-1\). These arguments also apply after a partial assignment that extends to a shortest list.

At the first deletion, verified actions fixing the first mode reduce joint pairs to local minima. There are 168 such actions and 2,079 pairs retained. For a repeated block some nonzero second vector has its top \(p-1\) bits zero. Minimization in second-then-third order preserves that bound. The implementation uses joint bit masks at the first deletion, then dynamic elimination. Rank, parity and coverage are integral throughout.

## 3. Work and reproducibility

On the Ryzen 9 7950X3D host, the clean archive run used Python 3.14.4, GCC 15.2 and 12 requested workers. Verification took **20.525 s** excluding compilation. The Clang 21.1.8 scalar audit with 16 requested workers took **30.892 s**. It additionally compared the first-pair rules with direct rank updates, rechecked all rows on admitted slot sets and sampled the reasons for slot removal. These are separate builds of the same checker. The unsharded original replay took 36.997 s. All four complete runs, including the 22.507 s ground proof inside the optional study, matched per trial on the number of admitted profiles, residual nodes and updates.

| Dimension | Nodes | Exhaustive trials | Profiles reaching residual check | Residual nodes | Clean wall, s |
|---:|---:|---:|---:|---:|---:|
| 0–1 | 4 | 0 | 0 | 0 | 0.001 |
| 2 | 14 | 5 | 20 | 657,382 | 0.349 |
| 3 | 68 | 17 | 133 | 434,376 | 0.488 |
| 4 | 162 | 77 | 43,628 | 7,798,635 | 2.212 |
| 5 | 162 | 54 | 113,064 | 2,046,512 | 1.115 |
| 6 | 68 | 22 | 5,220 | 91,979 | 0.604 |
| 7 | 14 | 9 | 239,503 | 401,527 | 6.081 |
| 8 | 3 | 2 | 132,856 | 664,030 | 9.374 |
| 9 | 1 | 0 | 0 | 0 | 0.019 |
| **Total** | **496** | **186** | **534,424** | **12,094,441** | **20.525 including graph setup** |

There were 11,560,017 pair updates. Prefix work includes common prefixes repeated by shards. Counts of complete profiles are traversal counts across different restrictions. They need no assumption of unique orbit representatives.

The 68 six-dimensional bounds have histogram \(15^1,17^8,18^{34},19^{25}\), with superscripts denoting counts. Dimension seven has \(18^1,19^5,20^8\). The eight promotions to 20 reduce the two crucial cap-20 problems to **46 and 49 individual slots**.

| Node | Weight | Checked rows | Stabilizer actions | Prefix work | Profiles | Pair updates | Clean wall, s |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 22,140 | 192 | 103,793,818 | 119,595 | 501,741 | 9.360 |
| 3 | 3 | 28,103 | 336 | 64,753,904 | 13,261 | 29,433 | 2.305 |

The two jobs overlap. Node and mask numbers identify evidence, never conditions in the verifier. Logs are [clean replay](clean/latest.json), [scalar audit](proof/clang-replay.json) and [full optional study](proof/explored.json).

## 4. Cap 22

**Conditional type theorem.** Write \((n_1,n_2,n_3)\) for counts of the three split weights and \(\Delta=n_1+2n_2+3n_3-27\). Every length-22 solution would have \(\Delta\ge1\). It would avoid
\[
 (19,0,3),\ (18,2,2),\ (17,4,1),\ (18,1,3),\ (17,3,2).
\]
In particular at least four first labels must be heavy. With exactly four, only \((18,0,4)\) remains. Repeated light labels were permitted. The tests cover 17 of the 276 numerical triples, including nine eliminated by split rank alone. The 259 other triples have no whole-type exclusion here. This count does not imply they are realizable.

**General Gram rule.** For a square invertible split, factor each grid label \(A_i=L_i R_i^t\) at its rank. Put \(X_i=L_i\otimes b_i,\ Y_i=R_i\otimes c_i\), and concatenate the blocks. Then \(P=XY^t\), and \(I+Y^t P^{-1}X\) is idempotent of rank \(\Delta\) in characteristic two. Factor it with inner dimension \(\Delta\).

Form \(H(b,c)=(I\otimes c^t)P^{-1}(I\otimes b)\). Flatten its coefficients with row index (second-factor coordinate, output row of \(H\)) and column index (third-factor coordinate, output column of \(H\)). For a square grid of side \(p\), rank \(q\le p\) of this matrix gives \(H(b,c)=U(b)V(c)\) with square \(p\times p\) matrices after padding. Each nonzero input has a nonzero image, since otherwise the inverse split would have a nontrivial left or right kernel. The replay computes \(p=q=3\). Multiplying the complement blocks on the left by \(L_i\) and on the right by \(R_j^t\) gives
\[
 A_i U_j V_i A_j=\delta_{ij}A_i+\ell_i m_j^t.
\]
The \(\Delta\) columns of \(\ell_i,m_i\) belong to the column and row spaces of \(A_i\). Free matrices satisfying these necessary equations suffice for an exclusion.

At equality, an invertible label forces its \(U,V\) invertible. For another term of weight \(k\), its diagonal gives \(\operatorname{rk}U_j\ge k\), while the off-diagonal against the full term gives \(\operatorname{rk}U_j\le p-k\). This removes \((18,3,1)\) and \((19,1,2)\). The remaining equality case and five positive-excess cases use finite graphs.

Normalize one heavy label by invertible left and right changes. The equations are invariant under \(A\mapsto DAE,\ U\mapsto E^{-1}UZ,\ V\mapsto Z^{-1}VD^{-1}\), with \(\ell\mapsto D\ell S,\ m\mapsto E^tm S^{-t}\) for invertible changes of the indicated sizes. Enumerate anchor data up to the stabilizer. Subsequent vertices satisfy the diagonal and both cross equations with the chosen vertices. Caching by column space is valid because \(m=A^td\) makes the relevant equation \((A_i U V_i+\ell_i d^t)A=0\). The transpose argument uses the row space. Heavy labels must be distinct by the proved point capacities. On light vertices, only the equations constrain pair compatibility. Two occurrences of the identical full vertex would contradict its diagonal equation. Coloring and exhaustive branching bound the clique size.

| Type | Anchor representatives | Compatible heavy families tested for light extension | Required lights | Successful extensions |
|---|---:|---:|---:|---:|
| (17,5,0) | 4 | 24,315 | 17 | 0 |
| (17,4,1) | 7 | 708 | 17 | 0 |
| (18,2,2) | 7 | 0 | 18 | 0 |
| (19,0,3) | 7 | 0 | 19 | 0 |
| (17,3,2) | 36 | 96,717 | 17 | 0 |
| (18,1,3) | 36 | 68 | 18 | 0 |

**Independent conditional neighborhood theorem.** No length-22 solution contains 19 or more of the distinct first labels in
```text
415 247 25 193 388 52 9 219 24 438 65 192 128 260 4 384 144 48 2 32 8 64
```
This inherited anchor has type \((16,4,2)\), split weight 30 and no capacity violation among 8,283,457 nonzero subspaces, of which 348 are tight. Thus the new capacities and the weight tests by themselves still admit a profile. Its second and third factors cannot be completed.

Delete exactly the absent anchor labels and refill in nondecreasing order with repetition, excluding the deleted labels. A row of slack \(s\) with \(d\) deletions inside permits at most \(s+d\) additions inside. The verifier regenerates and checks 11,624 rows at slack 0 or 1. Other rows may be omitted because every remaining profile receives the residual test. Exact distances 0 through 3 leave respectively 1, 42, 2,942 and 438,716 profiles. All **441,701** are refuted. A width-only radius-four pilot left 79,099,551 final trials at distance four. No distance-four conclusion is claimed.

The fresh optional run took 37.868 s including the ground proof, 1.691 s for the neighborhood and 13.365 s for type exclusions. The two conditional arguments may overlap. Neither constitutes a global root cover.

## 5. Falsification and formalization

* The positive 23-term control stayed **OPEN** for exclusion and passed exact SAT reconstruction. There were zero capacity violations, 178 tight rows, 5,888 deletion updates checked against remaining activity, and 529 checked Gram block equations at excess four.
* Seed 2070102 gave **0 false exclusions in 80 random planted tensors** with dimensions 2–4 and planted lengths 1–7. The driver generated entries independently, checked the planted upper list, ran bottom-up trials and replayed the inferred positive lower bounds. A separate 54 planted slot tests at dimensions 6–8 included repeated labels and returned actual completions. Their constraints were chosen to retain the planted profile.
* All 256 binary \(2\times2\times2\) tensors agreed with exact breadth-first search. Rank counts 0–3 were 1, 27, 162 and 66. **135/135 forgeries rejected**, including reserialized false mathematical claims, invalid actions, broken transport, missing branches, budget exhaustion and altered upper terms. A mutation initially called invalid was a valid stabilizer transporter. It is now a positive control alongside a genuinely invalid transport. See [test details](proof/controls-log.json). Tests took 2.461 s.
* [Kernel.lean](proof/Kernel.lean) ran in 0.307 s. Lean reported `propext` and `Quot.sound` for the two generic lemmas and only `propext` for the upper reconstruction. No `sorry` or native decision axiom. The split rank inequality and hyperplane bounds are hypotheses of `split_cover`.

**Lean 4 proof sketch.** Interpret masks as vectors over `ZMod 2` and prove XOR, Gaussian elimination and row-major flattening correct. Prove the support and pencil rules and the capacity theorem using filtered lists. Transport restrictions by checked invertible matrices. Induct on dimension and then candidate length. In the exact-length branch establish shortest-list independence, preservation of a minimal representative under prefix pruning, completeness of the affine solutions and preservation of a completion under every permitted deletion step. Use a finite search tree with a separate unknown result for fuel exhaustion. Finish by instantiating `split_cover` from the proved hyperplane vector and split rank. Give overlap and type results separate propositions with explicit premises. No formal type exclusion is needed for the rank-22 lower theorem.

**SDT v2 proposal.** The implemented research frame uses `53 44 54 02 01` in hex, 32 binding bytes, tentative rule `F4`, minimal unsigned LEB128 size, then compact sorted-key ASCII JSON with `version, cap, grid, graph, L`. The digest covers ASCII `sudriter-v2`, three dimension bytes, little-endian u64 cap and little-endian u32 entries. The caller supplies the tensor and cap independently. The verifier requires canonical round-trip bytes, exact lengths, all local edges and a strictly dimension-decreasing proof. Reserve separate rule tags for conditional Gram and overlap proofs, binding the parent certificate, precise type or anchor, radius and length. Such leaves must never promote a root without a checked cover. No wire tag has been registered in either repository.

**Universality and limits.** The lower checker has no product recognition, known-answer branch or fixed list of orbit IDs. It accepts arbitrary binary entries subject to explicit resource limits. The selected axis has at most nine bits, the others at most ten, stored lower bounds are below 32, the graph has fewer than 15,000 nonzero nodes, and large subset searches need at most 63 slots. The optional graph specializer requires a verified side-three square split and crossed rank at most three. Unsupported cases give no proof. The main native checker is compiled C++ with exact binary operations. No LRAT output is needed for this route.

**Provenance.** The supplied earlier report, graph, control, research notes and code informed this implementation. The heavy target agrees with [Rudich and Rousseau, Table 1](https://arxiv.org/pdf/2610.01639). The Gram relaxation and completion method draw on [Tomar, sections 3–7](https://arxiv.org/pdf/2610.11823), which reports rank 23. No external lower bound enters the replay. The open verdict here describes this evidence package. Sudriter and Nodus were read-only throughout. The shared Sudriter checkout moved from `e6bceb5` while work was underway. Nodus was `2541d7c`. No repository changes, commits or pushes were made by this run.

**Experiment record.** The isolated Visualis spool was validated and moved to [visualis_spool](visualis_spool/) with [50 indexed experiments](experiments.json), 151 documents, 759,711 bytes. Of these runs 46 completed, three early pilots failed and one aborted prefilter left no terminal measurement. Corrected runs supersede them. Local telemetry publication cost 3.34 ms on the clean replay. Central receipt is unconfirmed. The matching temporary directories were removed.

**Decision.** Accept the cap-21 exclusion as a replayable computational proof over \(\mathbb F_2\). Retain cap 22 as open in this checker. The next missing global step is to cover the remaining profiles, including those with repeated weight-one labels. The light hyperplane is still at 20.

