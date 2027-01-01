# SS4 over F₂. Shallow exclusions and a direct rank-26 lower bound

**GO at the root and at both requested depths.** The shortest certificate is the root proof in `puncture.rs`. The argument below proves \(R(\mathrm{SS4})\ge26\). Independently, all 1,023 first A quotients exclude length 23. All 3,068 second A or B directions following the two difficult representatives exclude length 22. These second directions count labelled children, including isomorphic cases.

These are mathematical deductions from finite computations. The Rust checkers reconstruct the tensor, spaces and numerical hypotheses. `Collision.lean` checks the final arithmetic implications. It does not formalize the geometric arguments or the Rust enumeration. No solver source or checkpoint is required. The starting revision was `0d5ac29`.

## 1. Conventions and basic counting

Use the ten symmetric basis matrices in upper-triangular row order \(00,01,02,03,11,12,13,22,23,33\). An off-diagonal basis element has both symmetric entries. Output bit \(4i+j\) records entry \(ij\). The checkers multiply all 100 basis pairs over F₂. A quotient kills a direction by clearing its lowest set bit using that direction, then deleting that bit. `certify.rs` keeps the cleared bit as zero, which does not affect spans or ranks.

Suppose a decomposition of length at most \(r\) exists. Pad with all-zero terms. For each output mask \(h\) write

\[
 c(h)_i = h\cdot z_i,\qquad
 M_h=\sum_{i:c(h)_i=1}a_i b_i^T,\qquad
 d(h)=\mathrm{rank}(M_h)\le w(h)=|c(h)|.
\]

For a concise C axis of dimension \(n\), the map \(c\) is injective. Let \(N_j\) count nonzero masks of rank \(j\) and \(W_j\) count words of weight \(j\). A word is tight when \(w=d\). Its two factor families are bases of the column and row spaces.

Let \(P=\binom r2,\ E=1+r+P,\ q=2^{r-n}\). Distribute the \(E\) binary errors of weight at most two among the \(q\) cosets of the code. Each coset of size \(m\) in this error set gives \(\binom m2\) unordered collisions. With \(a=\lfloor E/q\rfloor\) the minimum is attained by balanced counts. Thus

\[
 D(E,q)=aE-q\binom{a+1}{2}
 \ \le\ \sum_s \binom{m_s}2
 = r(W_1+W_2)+3(W_3+W_4).
 \tag{1}
\]

The identity follows by counting error pairs with a prescribed difference. A weight-one difference gives one zero/single pair and \(r-1\) single/double pairs. A weight-two difference gives one zero/double pair, one single/single pair and \(r-2\) double/double pairs. Weights three and four each give three partitions. Higher weights contribute nothing.

## 2. A direct proof that the rank is at least 26

Use `puncture.rs` alone. The following finite facts are recomputed by independent binary row reduction.

* The 65,535 nonzero masks have counts \(226,0,4145,6160,24892,20320,9792\) in ranks 4 through 10.
* Group the 226 rank-four contractions by equal column space \(U\). There are 15 groups of 15 masks and one singleton with mask `8421` in hexadecimal. The row grouping has the same sizes and the same singleton. Call a group of 15 regular. On each side a nonzero factor lies in at most two regular spaces.
* Within a regular group, the opposite spaces of distinct members intersect in dimension at most one. For each regular \(U\), projecting out \(U\) kills exactly its 15 nonzero masks. Every surviving contraction has rank at least three. In the resulting four-dimensional kernel \(K_U\), every hyperplane of masks has combined opposite support of dimension at least nine. The checker enumerates all 15 hyperplanes for each of the 30 groups on the two sides.

**Projection forces at most six positions inside a regular space.** Suppose \(r=25\). Fix the A space \(U\) and let \(m\) be the number of terms with \(a_i\notin U\). The projected tensor has output support dimension 12 and minimum nonzero contraction rank at least three. Its rank is at least 17. Otherwise padding to length 16 would give a binary code of dimension 12 and distance at least three, with \(2^{12}\cdot17>2^{16}\) points in disjoint radius-one balls.

The \(m\) projected products \(\bar a_i b_i^T\) span a space of dimension at least 17. Indeed a smaller basis chosen from these products would decompose the projected tensor by collecting its output coefficients in that basis. Hence \(m\ge17\) and there are at most eight positions inside \(U\).

If at least seven positions were inside, \(m\le18\). The linear relations among the outside products would have dimension at most \(18-17=1\). For \(h\in K_U\) the restriction of \(c(h)\) to the outside positions is such a relation. The kernel of this restriction inside \(K_U\) therefore contains a three-dimensional subspace. Its contractions would use only the at most eight inside positions, in contradiction with opposite support dimension at least nine. The argument applies on both sides.

**Counting words of weights four and five.** A word of weight four uses its group on each side, meaning all active factors belong to the indicated group space. A word of weight five also has contraction rank four because there are no rank-five masks. It uses its group on at least one side. If the five factors on each side were independent the product would have rank five. A dependent side must span exactly the corresponding four-dimensional support.

A regular group can be used by at most one of these words on its side. Two fours could share at most one position because the opposite factors of each are independent and the opposite spaces intersect in dimension at most one. Their union would have size at least seven. If either word weighs five, the distance bound gives union size at least \(\lceil(4+5+4)/2\rceil=7\). Both conclusions contradict the cap of six.

The groups on both sides and the singleton therefore give \(2W_4+W_5\le 30+2=32\). On A alone each nonzero position can contribute to at most two regular groups. Each regular four uses four positions. Allowing one more four for the singleton gives \(W_4\le 1+\lfloor 2\cdot25/4\rfloor=13\).

**Puncture one coordinate in all 25 ways.** Each resulting code has dimension 16 and distance at least three. It has \(301\) errors of weight at most two and \(256\) syndromes. Equation (1) requires at least \(45\) collisions in every puncture. Each original four contributes three collisions in all punctures. Each five contributes three in its five active coordinates. Summing yields the contradiction

\[
 1125=25\cdot45
 \le 3(25W_4+5W_5)
 = 45W_4+15(2W_4+W_5)
 \le 45\cdot13+15\cdot32=1065 .
\]

This argument uses hypotheses special to the root. The following first- and second-level arguments apply after the minimum distance falls below four.

## 3. First quotients

### Fixed-pair incidences

For a fixed nonzero pair \(p=(a,b)\), let \(j_d(p)\) count rank-\(d\) masks with \(a\) in the column space and \(b\) in the row space. Define \(J_d=\max_p j_d(p)\). A stronger count \(j_d^*(p)\) requires \(\mathrm{rank}(M_h+ab^T)=d-1\). Given support membership, this is equivalent to \(b^T u=1\) for any solution \(M_h u=a\). In bases reducing the rank-\(d\) block to \(I_d\), the update \(I_d+u b^T\) is singular precisely then and loses at most one rank. The Rust survey checks every computed pairing against a direct rank update. Each tight word pays for \(d\) incidences, so the count of tight words at rank \(d\) is at most \(L_d=\min(N_d,\lfloor rJ_d^*/d\rfloor)\).

For minimum distance at least three, (1) gives the necessary condition \(D(E,q)\le3(N_3+L_4)\), and \(W_3\le L_3\). A rank-three mask giving weight four is counted once among the \(N_3\) masks. For minimum distance at least two the corresponding bound is

\[
 D(E,q)\le3(N_2+N_3+L_4)+(r-3)L_2.
\]

For \(d_{\min}\ge4\), replacing \(D\) by the weaker \(E-q\) and expanding \(L_4\) recovers \(4E\le4q+3rJ_4\).

### The difficult direction \(x=2\)

At \(r=23,n=16\) equation (1) needs 170 collisions. The three distributions below list counts on nonzero masks in rank order. The complete table in `survey.tsv` includes all the second representatives.

| Axis | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 0 | 0 | 11 | 0 | 0 | 80 | 0 | 212 | 208 |
| B | 0 | 2 | 13 | 0 | 52 | 88 | 308 | 560 | 0 |
| C | 0 | 30 | 196 | 693 | 5404 | 13244 | 30032 | 15936 | 0 |

There are no rank-two masks. The 30 rank-three C masks are exactly \(1,\ldots,15\) and \(16\cdot(1,\ldots,15)\), the nonzero parts of two four-spaces with zero intersection. Their span has dimension eight. On each four-space the combined B support has dimension nine. Thus its subcode uses \(L\ge9\) active positions. Every such position is active on eight of the fifteen masks. If \(s\) words have weight at most four, then \(8L\le4s+(15-s)L\), giving \(s\le\lfloor7L/(L-4)\rfloor\le12\). This allows at most 24 short words from the rank-three masks.

Here \(J_3=J_3^*=2\), \(J_4=J_4^*=8\). The basic bound allows 228 collisions. Use the additional fact that the 315 pairs with **raw** \(j_4>4\) all have A factor in the two-space spanned by decimal masks 82 and 292 in compressed quotient coordinates. The uncompressed masks are 164 and 584. Killing this two-space leaves the C support dimension 16 since every nonzero C contraction has rank at least three. At most seven positions can therefore have the exceptional A factor. The number of tight fours is at most \(\lfloor(7\cdot8+16\cdot4)/4\rfloor=30\). This proves

\[
 170\le3(W_3+W_4)\le3(24+30)=162 ,
\]

a contradiction. The rank-drop refinement is optional for this proof.

### Complete A-direction scan

`certify.rs` enumerates every nonzero \(x\). The root has no rank-five contraction, and a one-dimensional projection drops rank by at most one. It suffices to revisit the 226 root fours for each \(x\). The table gives raw-incidence certificates using the preceding subspace bound where needed.

| \(N_3\) | \(J_4\) | Directions | Short rank-three cap | Tight four cap | Collision upper, need 170 |
|---:|---:|---:|---:|---:|---:|
| 0 | 4 | 168 | 0 | 23 | 69 |
| 0 | 6 | 35 | 0 | 26 | 78 |
| 0 | 8 | 700 | 0 | 46 | 138 |
| 16 | 4 | 15 | 16 | 23 | 117 |
| 30 | 8 | 105 | 24 | 30 | 162 |

Killing the A direction of any nonzero term removes at least one summand. This independently proves rank at least 25 at the root.

## 4. General bounds tested at depth two

### Incidence thresholds and low-rank spaces

For each integer threshold \(k\ge1\), span the factors on each side among pairs with \(j_d^*(p)\ge k\). If the two corresponding separate projections have C support ranks \(n_A,n_B\), at most \(r-\max(n_A,n_B)\) positions can reach the threshold. Sum these caps over \(k\), divide by \(d\) and round down for a stronger \(L_d\). This is a count of total incidences.

For a \(b\)-dimensional mask space whose combined supports and dimension force \(L\ge L_0>k\) active positions, the number of nonzero words of weight at most \(k\) is at most

\[
 \left\lfloor\frac{(2^{b-1}-1)L_0}{L_0-k}\right\rfloor.
\]

The proof sums weights as in Section 3 and uses monotonicity in \(L\). The survey enumerates additive subspaces within masks of ranks at most three. It combines lower bounds on the number of heavy words by subtracting overlaps. `low_spaces.tsv` lists the maximal constant-rank subspaces of ranks two and three for every representative. The file gives each nonzero mask in hexadecimal, the dimension and the active-position lower bound. Their unions recover the complete two rank classes.

### Weight-two words

For minimum distance at least two, the binary parity-check columns are nonzero. A class of \(a\ge2\) equal columns contributes \(\binom a2\) weight-two words spanning an even subcode of dimension \(a-1\) supported on these \(a\) coordinates. Spans from distinct classes add directly.

When the rank-two masks plus zero form an entire space of dimension \(s\), the class subcodes have all masks in that space. The largest possible class \(M\) is bounded by checking which dimension-\((a-1)\) mask subspaces have active-position lower bound at most \(a\). Hence \(W_2\le\lfloor Ms/2\rfloor\). For a proper span replace \(s\) by \(s-1\). For a full span with active lower bound \(L_0\), use

\[
 \binom a2\le (a-1)+M(a-2)/2,\qquad
 \sum(a-2)=2s-\sum a\le2s-L_0 .
\]

Take the larger cap across the two cases. At `A2-A1` and `A2-A2` one obtains \(s=4,M=3,L_0=7\) and \(W_2\le5\). For nonclosed rank-two sets the code keeps the count and the subspace weight bounds only.

### Separate singleton syndromes

Write \(S_j\) for the computed cap on \(\sum_{i=1}^j W_i\). For \(d_{\min}\ge2\) fix \(w=W_2\) in \(0,\ldots,S_2\). The zero syndrome has \(w\) double errors. At least \(\max(0,r-w)\) nonzero syndromes contain a singleton, since equal singletons have \(w\) collisions in all. At most \(3W_3\) doubles meet any singleton syndrome. The exact double/double collision count is \((r-2)w+3W_4\).

Write \(T(k)=k(k+1)/2\). Apply \(\binom m2\ge km-T(k)\) on the free nonzero syndromes and the corresponding inequality with \(j\le k\) on the singleton syndromes. For each \(0\le j\le k\le r+1\), necessity gives

\[
 \binom w2 + k(P-w)-T(k)(q-1)+(T(k)-T(j))\max(0,r-w)
 \le (r-2)w+3(S_4-w)+3\max(0,k-j-1)(S_3-w).
\]

The right side bounds the double/double collision count plus \(3(k-j)W_3\). The split margin is the minimum over \(w\) of the maximum left-minus-right difference over the slopes. A positive margin excludes the length. At \(x=2\) it is 9.

### Exact Delsarte inequality

For \(s=\min(10,r)\) and \(y=r+(r\bmod2)-2j\), use the nonnegative function

\[
 F(j)=2^{20}(y^2-16)(y^2-36)+2^s\binom{r-j}{s}.
\]

The first term is nonnegative because \(y\) is even. The binomial term brings in all observed ranks through ten. Define

\[
 \beta_w=2^{-r}\sum_{j=0}^r F(j)\sum_i(-1)^i\binom wi\binom{r-w}{j-i}.
\]

Summing characters over the code gives \(\sum_{v\in C^\perp} F(|v|)=q\sum_{c\in C}\beta_{|c|}\), where \(C\) here denotes the binary code. The left side is at least \(F(0)\). For positive weights set \(B_k=\max_{w\ge k}\beta_w\). For \(k>4\), use \(S_k=\#\{h\ne0:d(h)\le k\}\) from the full census. Telescoping gives the necessary bound

\[
 F(0)\le q\left[\beta_0+(2^n-1)B_r+\sum_{k=1}^{r-1}(B_k-B_{k+1})S_k\right].
\]

The survey uses signed 128-bit integers and checks transform divisibility. This is a particular exact dual inequality for a weight-distribution relaxation. It makes no claim of LP optimality. Its left-minus-right margin at \(x=2\) is 4,648,346,368. Contraction counts enter through their exact rank histogram, so this relaxation drops the individual labels beyond the subspace constraints.

### Extra bounds for the eight surviving orbits

`spectrum.rs` checks every multiset of nonzero binary four-bit generator columns of length 7 through 11. There are 5,454,156 with minimum distance at least two across those lengths. At length at least 12 the preceding average bound gives at most ten short words. Together these checks bound the short words in any four-dimensional subcode of minimum distance at least two.

| Hypotheses on active length and words | Maximum used for weight at most four |
|---|---:|
| \(L\ge7\) | 14 |
| \(L\ge8\), at least one word of weight two | 12 |
| \(L\ge9\), minimum distance at least three | 10 |

For fixed \(W_2=w\), any four-space containing more than \(N_2-w\) rank-two masks must contain a weight-two word. When \(w=N_2\), no rank-two mask is heavy. `charge.rs` applies these conditions and subtracts overlaps of possible heavy words.

For rank-four masks use nonnegative integer prices \(p_{h,a,b}\) with \(\sum_h p_{h,a,b}\le 2^{20}\) for each pair \((a,b)\). For each \(h\) compute the minimum price of a four-term factorization, over all \(15\cdot14\cdot12\cdot8/24=840\) unordered bases of its column space. The row vectors are uniquely determined in each basis. The code reconstructs each factorization to check it. Any tight four must pay this minimum. Total charges paid by all tight fours cannot exceed \(r\cdot2^{20}\), since each active position has a single fixed pair. Sort the minima and count how many fit the budget.

`basis_cost.rs` chooses the integer prices by iteratively raising the entries used by the cheapest factorizations and normalizing each pair's total. The search strategy is heuristic. The result is checked independently of convergence by summing each pair budget and minimizing over all bases using the rounded integer prices. `charges.tsv` records the deterministic round count, price for the required number of words, budget and verified cap. Replaying reconstructs the prices without a large witness file.

## 5. Depth-two results

The first representative is `A2` for \(x=2\), or `A1` for \(x=1\). The second direction is decimal in the current coordinates. The two difficult types arise from the functionals \(S\mapsto u^TSv\) with \(u=v\ne0\) or independent \(u,v\). These give 15 and 105 distinct masks respectively, and their counts agree with the complete direction scan. Symmetry follows by sending the two symmetric inputs to \(G^TSG\) and \(G^{-1}TG^{-T}\), with invertible output map \(ST\mapsto G^TSTG^{-T}\). The action on factor pairs is \(G\) on both vectors of the first functional and \(G^{-T}\) on both vectors of the second.

The survey enumerates the stabilizer of the first direction in \(\mathrm{GL}_4(\mathbf F_2)\). It partitions all second directions into 85 orbits. Full A, B and C mask histograms are computed from products for every representative. A separate direct calculation updates the C rank of each mask for each labelled direction by its support membership. These 3,068 labelled distributions agree with transport. `survey.tsv` lists the orbits and all direction IDs.

At \(r=22,n=16\) equation (1) needs \(D(254,64)=378\) collisions.

| First and second axes | Orbits | Directions | Basic | Refined | Split | Delsarte | With prices and spectra |
|---|---:|---:|---:|---:|---:|---:|---:|
| A2 then A | 23 | 511 | 421 | 494 | 494 | 494 | 511 |
| A2 then B | 37 | 1,023 | 953 | 993 | 993 | 953 | 1,023 |
| A1 then A | 10 | 511 | 490 | 504 | 504 | 497 | 511 |
| A1 then B | 15 | 1,023 | 1,002 | 1,002 | 1,002 | 1,002 | 1,023 |
| Total | 85 | 3,068 | 2,866 | 2,993 | 2,993 | 2,946 | 3,068 |

The raw and rank-drop versions of \(J_4\) can differ substantially. At `A2-A1` the two values are 59 and 28. Here \(N_2=15,N_3=31,N_4=353\), with rank-two and rank-three mask spans of dimensions 4 and 9. At `A2-B1` the counts are \(1,43,213\), the spans have dimensions 1 and 11 and both \(J_4\) values equal 13. At `A2-B2` the counts are \(2,54,295\), the spans have dimensions 2 and 12 and the two \(J_4\) values are 53 and 12. The refined collision upper bounds at the latter two nodes are 262 and 371.

The eight extra checks below close precisely the rows with `cut=0` at depth two in `survey.tsv`. The final upper bound maximizes \(3(\text{short low cap}(w)+\text{tight four cap})+19w\) over allowed \(w=W_2\).

| Representative | Directions | Tight four cap | Final collision upper |
|---|---:|---:|---:|
| A2-A1 | 2 | 58 | 374 |
| A2-A2 | 12 | 50 | 377 |
| A2-A82 | 3 | 56 | 348 |
| A2-B4 | 24 | 56 | 360 |
| A2-B128 | 3 | 50 | 293 |
| A2-B256 | 3 | 56 | 376 |
| A1-A1 | 7 | 58 | 374 |
| A1-B32 | 21 | 50 | 293 |

## 6. Reproduction and limits

Use rustc directly in this directory. The relative publisher is the neutral Visualis wrapper for this workspace. The checkers themselves require only the Rust standard library. The direct root checker is 7,040 bytes, the independent first-level checker 6,042 bytes. The survey and pricing sources together occupy 33,911 bytes. There is no serialized search tree. The deterministic data files and source are sufficient to replay the checks.

```bash
export TMPDIR="$PWD"
for program in puncture certify survey charge bfs
do
  rustc --edition 2021 -O -C overflow-checks=yes "$program.rs" -o "$program"
  ../publish shallow "Replay SS4 $program verification" "./$program"
done
../publish shallow 'Replay SS4 arithmetic formalization' lean +leanprover/lean4:v4.36.0 Collision.lean
```

`puncture.txt` and `certify.txt` capture the standalone results. `survey.tsv` and `low_spaces.tsv` come from `survey.rs` with `shallow.rs`. `charges.tsv` and `spectra.tsv` come from `charge.rs` with `basis_cost.rs`, `spectrum.rs` and `shallow.rs`. `bfs.tsv` comes from `bfs.rs` with `bfs_extra.rs`, `basis_cost.rs` and `shallow.rs`.

For the small cases an exact breadth-first search in the additive tensor space uses every nonzero rank-one tensor as a generator. It records shortest decompositions. Every tensor was checked for shapes \(2\times2\times2\) and the three permutations of \(2\times2\times3\). For each permutation of \(3\times3\times2\), BFS covered all 262,144 states, with a deterministic 4,096-state sample for the rule checks. The sample index is \((171575i+1729)\bmod 2^{18}\) for \(0\le i<4096\). All three orientations were checked.

**Zero false cuts** occurred. Tests checked the collision identity at the true rank and padded lengths, the combined bounds at lengths at least three, and the support, pricing, kernel and puncturing implications. The small tensors cannot exercise rank-four contractions, so pricing and projection tests there use the available ranks one through three. No nonsingleton tiny group reached the special cap of one. The rank-four geometry and the four-dimensional spectra were checked separately on their actual domains. The sampled results provide regression evidence only.

All verification jobs were short CPU runs. Final Visualis experiment identifiers carry the prefix `ss4-shallow-`.

| Check | Suffix |
|---|---|
| Direct root | `071a9f1d-8558-486a-b3ea-0e66652aa747` |
| All first directions | `9bb8bfb3-9b8d-4c35-8abe-d0b4ca9fa8a4` |
| Depth two and direct census | `1a660ad7-bf34-4120-8032-f4519e28ba53` |
| Prices and spectra | `c7740a7b-4bb1-44b0-81bd-7d1b55374169` |
| Small tensors | `077cb0e8-b4c5-480c-b5eb-0260c0727f08` |
| Lean arithmetic | `a34222fc-57f9-4222-bd4b-5fe5780f97a9` |


## 7. Post-dispatch comparison

The additional [per-rule table](bounds_by_rule.tsv) records the greatest lower bound obtained at caps 16 through 25 for each of the 88 tensors, including all 85 depth-two representatives. It uses 16, the verified C flattening rank, as the floor when a rule is disabled or inconclusive. The entries are proved lower bounds on rank, not claims about the true ranks. The final column below also uses the additional pricing certificates for the eight exceptional orbits and the puncture proof at the root.

| Tensor | Packing C | PairPacking C | Basic mixed | Refined | Split | Delsarte | Combined |
|---|---:|---:|---:|---:|---:|---:|---:|
| SS4 | 22 | 24 | 24 | 24 | 24 | 24 | 26 |
| A2 | 21 | 16 | 23 | 24 | 24 | 24 | 24 |
| A2-A1 | 16 | 16 | 21 | 22 | 22 | 22 | 23 |
| A2-A2 | 16 | 16 | 22 | 22 | 22 | 22 | 23 |
| A2-B1 | 16 | 16 | 23 | 23 | 23 | 23 | 23 |
| A2-B2 | 16 | 16 | 22 | 23 | 23 | 22 | 23 |

Reproduce with `rustc --edition 2021 -O -C overflow-checks=yes bounds_by_rule.rs -o bounds_by_rule` and `../publish shallow 'Recompute per-rule lower bounds' ./bounds_by_rule > bounds_by_rule.tsv`. The [second root check](../SS4-26-proof-v1.md) includes the diagonal space in the multiplicity count and strengthens the collision upper bound to 1,020.
