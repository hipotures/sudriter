# ASTRA ETG F₂ · Finite geometry of shared rank-one products

**Round 4 · 2 January 2027 · Exact rank over the binary field**

**GO for dense tensors.** Three reproducible $10\times10\times16$ tensors have **rank at least 31**. The previous full scalar weight-distribution bound was 29. A minimum-word erasure proves 30. Keeping track of *which rank-one products can occur together* proves 31. The three proofs take 574, 574 and 502 bytes. A second implementation independently reproduced the largest enumerations. Cap 31 remains open.

**NO-GO for the structured frontier.** The new rules reach 24 on SS4. They leave cap 27 open and preserve the earlier interval $27\le R\le32$ when combined with prior work. They reach 17 on MM333 and 30 on MM444. None of the structured results supersedes the strongest relevant prior bound identified here. Do not deploy a new production opcode on that basis.

**What is established.** Four finite tests give universal necessary conditions. Together they strictly improve the scalar relaxation on 19 of 29 tensors, including all three $8\times8\times12$ draws, from 21 to 22. Exact rational witnesses certify the comparison on the chosen sections. These are individual lower bounds. No claim of typical rank, priority in the literature or complete formal verification is made.

Start with [the data table](BENCHMARKS.csv), [the smallest main proof](proofs/D10x10x16-2-short.etg) and [the exact checker](verifier.py). Section 7 gives replay commands.

## 1. What survives quantization

The motivating question in [Bryant and Tupper's account of Euclidean tensor geometry](https://arxiv.org/abs/2612.34058) is how much a shared bit costs on a set of sites. Here sites are **contraction masks**. A unit of cost is one physical rank-one product. A finite solution has to place the *same* products consistently across every subset.

Choose a mode of any binary tensor and $k$ independent matrices in its contraction image, with fixed linear preimages. Write $M_h$ for the matrix indexed by $h\in\mathbb F_2^k$ in this basis, $d_h=\operatorname{rk}M_h$, with matrix sizes $a\times b$. Suppose the tensor has rank at most $n$. Choose a shortest expansion and pad to $n$ by inactive zeros. Each active coordinate has a product $P_i=x_i y_i^t$ and a linear form $l_i$ on masks. Put

$$
W_h=\{i:l_i(h)=1\},\qquad M_h=\sum_{i\in W_h}P_i,\qquad w_h=|W_h|\ge d_h .
$$

True products are distinct, since equal ones combine by adding their third factors. $W_{g+h}=W_g\triangle W_h$ and $W_h=\varnothing$ implies $h=0$. Thus the supports form an injective binary linear code of length $n$. This starting connection to rank-metric codes is classical. See [Byrne, Neri, Ravagnani and Sheekey](https://arxiv.org/abs/1904.05227). The following tests need only the chosen section, so nonconcise tensors and smaller sections are allowed. The zero tensor has lower bound zero.

**Two collapses.** The affine diversity $\dim\langle M_x+M_y:x,y\in A\rangle$ reaches exactly $k$ on the whole section by linear independence. Maximizing over the mode gives a flattening. Even a normalized nonnegative weighted sum of log flattening ranks exponentiates to at most their maximum.

The binary cut diversity $\Delta(A)$ counts coordinates nonconstant on $A$. It equals the support size of the span of differences. On subspaces this is submodular because supports of sums are unions and supports of intersections lie in intersections. But

$$
\Delta(\{0,g,h\})=(w_g+w_h+w_{g+h})/2 .
$$

Every nonconstant coordinate contributes twice to the numerator. Substituting the three rank floors gives exactly the ordinary two-mask average. More generally on an $s$-space every active coordinate hits $2^{s-1}$ times. The floor-only argument gives $\lceil\sum d_h/2^{s-1}\rceil$. Retaining labeled intersections after deleting coordinates is what strengthens this geometry.

**A clean separation from asymptotic rank.** For multiplication in $L=\mathbb F_2[u]/(u^3+u+1)$ the row-major output masks are `[1,2,4,2,4,3,4,3,6]`. Every nonzero output contraction has rank three since multiplication by a nonzero field element is bijective. Hence $4n\ge21$ and $R\ge6$. [Six explicit terms and four separate cap-5 certificates](out/field8.json) give equality. Over an algebraic closure, separability gives a diagonal tensor of size three, with border rank three by flattening. Over the base field $L\otimes L\simeq L^3$ by the three distinct conjugate roots. Power $q$ therefore has rank between $3^q$ by flattening and $6\cdot3^{q-1}$ by direct sum. Its asymptotic rank is exactly three. Even the old average sees this separation. The dense results below isolate the extra contribution of incidence.

For MM333 the usual exponent estimate gives $3^\omega<14$ from [Alman et al.](https://arxiv.org/abs/2404.16349), which by itself does not give a real upper bound of 13. The finite proof here gives 17. [Tomar](https://arxiv.org/abs/2610.11823) reports exact rank 23 by a different argument. Only the upper expansion is independently checked here.

## 2. A scalar test and its exact limit

For any length $m$, dimension $k'$ code and integer score $f_0,\ldots,f_m$, put

$$
K_i(j)=\left[z^i\right]\,(1-z)^j(1+z)^{m-j},\quad
F_j=\sum_i f_i K_i(j),\quad G(d)=\max_{i\ge d} f_i .
$$

**Lemma R.** If $F_j\ge0$ for every $j>0$, any nonzero word floors $D_h$ must satisfy

$$
2^{k'}F_0 \ \le\ 2^m\sum_h f_{w_h}
\ \le\ 2^m\left(f_0+\sum_{h\ne0}G(D_h)\right). \tag{1}
$$

Indeed $F_{|y|}$ is the unnormalized Fourier transform of $x\mapsto f_{|x|}$ at $y$. Summing characters over the code keeps exactly its annihilator, each with multiplicity $2^{k'}$. Retain the zero frequency. The upper bound is termwise. Reject only a **strict** contradiction, an impossible floor or impossible dimension. R uses $D_h=d_h$. This is the scalar comparison associated with Sudriter's existing weight-distribution approach (opcode 31).

**Matching obstruction.** At length equal to column R in `BENCHMARKS.csv`, [87 rational distributions](out/primal.json) pass, one per tensor and axis. With $A_i$ the stored numerator divided by the denominator, the checker verifies

$$
A_i\ge0,\quad A_0=1,\quad \sum A_i=2^k,\quad
\sum_{i\le t} A_i\le\#\{h:d_h\le t\},\quad
\sum_i A_i K_j(i)\ge0\quad(0\le j\le n).
$$

For the upper side of (1), match sorted fractional word masses to sorted floors, matching the zeros together. The cumulative inequalities guarantee each weight is large enough. For the lower side use Fourier inversion $2^n f_i=\sum_j F_j K_j(i)$ and the last inequalities. Thus no score of form (1) with just those floors can exclude that length. This proves strict separation even from optimizing *all* these scores. The distributions need not be codes. Other sections, integrality, higher correlations and joint-axis tests are outside the comparison.

## 3. Four finite tests

### A. Parity across every cut

The parity of $w_h$ is one linear form $\lambda(h)=\sum_i l_i(h)$, including the possibility $\lambda=0$. Let $G_p(d)=\max_{i\ge d,\ i\bmod2=p} f_i$. When $n>\max d_h$, twice the tightest upper score allowed by this parity constraint alone is

$$
2f_0+\sum_{h\ne0}(G_0+G_1)(d_h)+
\max_{\lambda}\sum_{h\ne0}(-1)^{\lambda(h)}(G_0-G_1)(d_h).
$$

Expanding the indicator of each parity proves the formula. One integer Walsh transform covers every $\lambda$. Compare to twice the lower score in (1). The ordinary envelope can choose incompatible parities at different masks. A improves four rows, including two dense cubes of side ten.

### B. Puncturing through one common projective point

Suppose $\min_{h\ne0}d_h\ge2$. Delete a true coordinate with product $P$. The code stays injective, since it had no weight-one word. The new weight is at least

$$
d_h-{\bf1}\{\operatorname{rk}(M_h+P)=d_h-1\}.
$$

If the coordinate was used, the remaining products sum to $M_h+P$. Otherwise the floor stays $d_h$. For each rank $d$, find the largest number of rank-$d$ labels that **one** $P$ can lower. Move that many floors from $d$ to $d-1$, simultaneously using the original shells, then apply (1) at length $n-1$. Different maximizing products on different shells only weaken the test by monotonicity of $G$. Above a work cutoff let every label drop.

For a rank factorization $M=YZ^t$ of rank $d$ and nonzero $P=xy^t$, a drop occurs precisely for $x=Yu,\ y=Zv,\ u^tv=1$. Reduce $M$ to an identity block and zeros. Inside both spaces the update is $I+uv^t$ with nullity one exactly in the stated case. Outside just one space the independent extra direction preserves rank. Outside both it gives a new independent row and column, increasing rank by one. The binary field has one representative per projective point. This enumerates $(2^d-1)2^{d-1}$ drops without a real optimization. B improves six rows.

### C. Erase a whole minimum word and constrain both factor spaces

Let $w=\min_{h\ne0}w_h$ and take any minimum label $h$. Erasing $W_h$ gives a code of length $n-w$, dimension $k-1$. Any nonzero kernel word must fill all of $W_h$ by minimality, hence equals $h$. Nonzero quotient words correspond to unordered pairs $\{g,g+h\}$ avoiding zero. Their weights $v$ satisfy

$$
2v+w=w_g+w_{g+h},\qquad
v\ge L_g=\left\lceil\frac{\max(w,d_g)+\max(w,d_{g+h})-w}{2}\right\rceil. \tag{2}
$$

The supports agree outside the erased set and partition it inside. Pair counts follow by XOR convolution of the positive rank classes, dividing ordered counts by two. The inverse Walsh transform additionally divides by $2^k$. For a choice among profiles take the **maximum cumulative count** at each threshold then difference, or prove each separately. The former gives weaker sorted floors, which preserve the upper bound in (1).

**Rectangle refinement.** Write $A=M_h$, $d=d_h$, $G=M_g$, $U=\operatorname{col} A$, $V=\operatorname{row} A$, $e=w-d$. Define

$$
x=\operatorname{rk}\binom{A}{G}-d,\quad
y=\operatorname{rk}[A\ G]-d,\quad
c=\operatorname{rk}\begin{pmatrix}G&A\\A&0\end{pmatrix}-2d,\qquad \mu=x+y-c .
$$

Then $\min_{B\in U\otimes V}\operatorname{rk}(G+B)=\mu$. In adapted bases $B$ changes the northwest block freely. The east strip has rank $x$, the south strip rank $y$ and the southeast corner rank $c$, the last identity by eliminating both copies of $A$ in the displayed block matrix. Pivot that corner. The two remaining off-diagonal blocks of ranks $x-c,y-c$ force independent pivots. Setting the remaining free block to zero attains their sum plus $c$.

The $w$ products at $h$ span factor spaces extending $U,V$ by $\ell,r$ dimensions. Sylvester's rank inequality for their matrix product gives $\ell+r\le e$. Every erased contribution lies in this enlarged rectangle. Modulo $U\otimes V$ it is a sum supported on $\ell$ extra rows and $r$ extra columns, of rank at most $\ell+r$. Projecting away the old row or column space gives the individual bounds $x-r,y-\ell$. Thus **one allocation** $0\le i\le e$ works for all pairs at this anchor, for instance $i=r$, with

$$
v\ge \max\{L_g,\ x-i,\ y-(e-i),\ \mu-e\}. \tag{3}
$$

The outside products sum to $G$ plus the erased contribution, proving (3). Enumerate all allocations. The `rect` variant uses $\mu-e$ and (2) alone. The `tail` variant computes this improvement only for small $L_g$ and caps the lift. The `split` and `separate` variants check all allocations with merged or separate scores. To compress the anchor list, verify each supplied invertible side map preserves the entire section and induces a bijection on masks. All quantities in (2) and (3) are invariant under these basis changes. The verifier constructs the orbits and checks coverage itself.

**Minimum-word pruning.** In this pruning argument $b$ denotes a demand, independent of the number of matrix columns. Put $t=\lceil w/2\rceil$. Use (1) with $b-1$ nonzero floors $t$ and all others $t+1$. A contradiction forces at least $b$ words of weight $t$ for *every* true minimum anchor. By (2) those pairs have weights $(w,w)$ for even $w$, or $(w,w+1)$ for odd $w$. Start with $H=\{h\ne0:d_h\le w\}$. Remove each $h$ admitting fewer than $b$ unordered pairs. For even $w$ both labels must remain in $H$. For odd $w$ one must remain, while the other only needs positive rank at most $w+1$, even if it was previously removed. True minimum labels survive by induction.

**Coverage.** Start at the least positive rank and reject successive $w$ without gaps. A terminal application of (1) with floors $\max(w,d_g)$ covers every larger minimum. Alternatively $w>n-k+1$ contradicts Singleton, since puncturing $w-1$ coordinates preserves injectivity. This proves soundness of the entire chain.

### D. Incidence of a product with several minimum words

The most useful extra constraint is that all anchors live in the same list of physical products. For each nonzero rank-one $P$ form

$$
J_P=\{h\ne0:d_h\le w,\ \operatorname{rk}(M_h+P)\le w-1\}.
$$

Every minimum label using $P$ belongs to $J_P$. Take the forced count $b$ from C.

* **Odd $w=2t-1$.** For an anchor $h$, each short pair has a distinct minimum member $g$ meeting $W_h$ in $t-1$ positions. For each $P$ with $h\in J_P$, count other $g\in J_P$ with $d_{g+h}\le w+1$. The sum of the $w$ largest counts over distinct products must be at least $(t-1)b$. This follows by counting the shared positions of the $b$ minima. If fewer than $b+1$ labels meet the sum test, no minimum anchor exists.
* **Even $w=2t$.** Join distinct $h,g\in J_P$ when $d_{h+g}\le w$. For every minimum $h$ using $P$, exactly one member of each short pair uses $P$, and both members are minima. The true minima using $P$ therefore induce minimum degree at least $b$. Iterative deletion of vertices of degree below $b$ preserves them. If **every** product graph has empty $b$-core, the branch is impossible. A graph with at most $b$ remaining vertices is already dead.
* **Tight $w=d_h$.** All products on $h$ are drops $(Yu_i,Zv_i)$ with $u_i^tv_j=\delta_{ij}$. Indeed the two square coordinate matrices multiply to the identity after transposing the second. For a drop $P$, let $E_s(P)$ contain those unordered pairs for which the smaller of the two orientations of
  $$
  \max(w,1+\operatorname{rk}(M_g+P))+\max(w,d_{g+h})
  $$
  is at most $w+2s$. Exactly one member uses each true $P$, so **all** actual pairs with $v\le s$ lie in **every** such $E_s(P)$. If $u$ pairs have $v\le s-1$ and more than $q$ have $v\le s$, join mutually cross-orthogonal drops when their intersections at the two thresholds have sizes at least $u$ and greater than $q$, respectively. The true products form a $w$-clique. An empty $(w-1)$-core thus proves the upper bound $q$ conditional on $u$. This only requires a necessary condition for a clique.

All four tests use matrix entries and a cap. No verifier recognizes an MM shape, a symmetry family, an SS4 mask, a random seed or an expected answer. The individual code, rank-update, residual-code and graph lemmas have classical antecedents. In particular, mutual orthogonality of tight products already appears in the prior SS4 work. The proposed strengthening is the combination of labeled pair floors, simultaneous excess allocation, common-product degrees and conditional intersections.

## 4. Worked exclusion of cap 30

Take the output axis on each $10\times10\times16$ draw. There are 65,535 nonzero masks, $k=16$, minimum matrix rank six. The entire certificate uses four scores. In each row read the initial entries from index zero, apply the extra entries at the stated indices, and fill everything else with zero. $B=2^{k'-m}F_0$ is the required total score.

| $m,k'$ | Initial entries | Extra entries | $B$ |
|---|---|---|---:|
| 24,15 | 824,180,152,40,24,5 | $f_{21}=-5$, $f_{22..24}=-40$ | 1120 |
| 23,15 | 103,19,19,3,3 | $f_{21..23}=-5$ | 140 |
| 22,15 | 748,252,128,36,15 | $f_{20}=-15$, $f_{21}=-20$ | 1540 |
| 30,16 | 27300,11088,11088,3850,3850,1050,1050,180,180 | $f_{11,12}=-7$, $f_{21,22}=-2$, $f_{27,28}=-105$, $f_{29,30}=-700$ | 78780 |

The transform signs and totals are small finite computations. Python uses the binomial sum. [Lean](Scores.lean) checks them with the recurrence from differentiating the generating polynomial,
$(i+1)K_{i+1}=(m-2j)K_i-(m-i+1)K_{i-1}$, starting with $0,1$.

1. **$w=6$.** All anchors are tight. By (2) there are no positive residual weights below four. Write $u=\#\{v=4\}$ and $s=\#\{0<v\le5\}$. The first score gives $824+19u+5s\ge1120$. The pair floors allow $u\le2,2,1$ for the respective draws. For $u=0,1,2$ whenever applicable, the intersection test D at threshold five proves $s\le59,55,51$. All corresponding graphs have empty 5-core, including the one with 582 edges. Consequently $19u+5s\le295,294,293$ respectively, below 296.
2. **$w=7$.** The second score needs at least $\lceil(140-103)/3\rceil=13$ fours. Each anchor needs 39 shared incidences. The maximum sums are 43, 42, 39. The decisive statistic is how many anchors reach 39. Only 3, 4, 2 do, while at least 14 are needed.
3. **$w=8$.** The third score needs at least $\lceil(1540-748)/15\rceil=53$ fours. All $1023^2$ product graphs per draw have empty 53-core. Maximum degree alone would fail.
4. **$w\ge9$.** The last score has $f_i\le0$ for every $i\ge9$, so the total is at most $27300<78780$. This finishes the partition. **Each tensor has rank at least 31.**

| Seed | Rank-6 anchors | Labels of rank ≤8 | Incidences at 8 | Max pool | Max degree examined | Rounds | Bytes | Replay |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 17177 | 4 | 8,803 | 362,517,077 | 432 | 97 | 4 | 574 | 7.30 s |
| 17178 | 3 | 8,875 | 365,752,925 | 442 | 103 | 6 | 574 | 7.17 s |
| 17179 | 1 | 8,695 | 361,016,042 | 434 | 97 | 4 | 502 | 6.15 s |

[First](out/short0.json), [second](out/short1.json) and [third](out/short2.json) traces include exact margins. The main implementation factors the contraction matrices and tests pair differences within each product pool. [An independent enumeration](audit.cpp) starts from raw tensor bits, counts images to determine ranks, solves on the transposed side and intersects adjacency bitsets. All seven graph statistics agreed for all three draws. This second check took 1.60–1.74 s for the even stage alone.

**What D buys.** At cap 29 the cheaper C chain suffices. For $w=6$ at most 2, 2, 1 fours are possible against 13 needed. At $w=7$ one needs 53 pairs. Pruning goes $341\to90\to0$, $349\to104\to0$, $362\to146\to0$. A terminal score excludes $w\ge8$. These proofs replay in roughly 0.12 s. At cap 30 the required pair count for $w=7$ falls to 13. The identical product must now serve multiple minima, which is the extra constraint used above.

## 5. Benchmarks and scope

Entries are lower bounds. A single value on a dense row means all three draws agree. Triples follow seed order. **F** is the largest ordinary flattening. **P** takes basis pairs, maximizing row and column union ranks and rounded three-mask half-perimeter. **K** samples standard exterior flattenings on cyclic basis windows of lengths 3, 5, 7, 9 with $p=\lfloor m/2\rfloor$. **Avg** is the full section average. **R** includes flattening and the scalar score. A, B and C each start from R, with C using (2), pruning and a small rectangle budget. **Best** adds the wider allocation search and product incidences. P and K are sampled, with a separate rigorous ceiling below.

| Tensor | F | P | K | Avg | R | A | B | C | Best |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6³ | 6 | 9 | 10 | 11 | 12 | 13/12/12 | 12 | 13/12/13 | **13/12/13** |
| 7³ | 7 | 11 | 13 | 13 | 15 | 15 | 15 | 15 | **15** |
| 8³ | 8 | 12 | 14 | 15 | 18 | 18 | 18 | 18 | **18** |
| 9³ | 9 | 14 | 17 | 17 | 21/21/20 | 21 | 21 | 21 | **21** |
| 10³ | 10 | 15 | 18 | 19 | 23/24/23 | 24 | 23/24/23 | 24 | **24** |
| 8×8×12 | 12 | 12 | 15 | 16 | 21 | 21 | 22 | 21 | **22** |
| 10×10×16 | 16 | 16 | 18 | 20 | 29 | 29 | 29/29/30 | 30 | **31** |
| MM234 | 12 | 8 | 13 | 14 | 14 | 14 | 14 | 16 | **16** |
| MM235 | 15 | 10 | 16 | 17 | 18 | 18 | 18 | 20 | **20** |
| MM244 | 16 | 8 | 14 | 15 | 17 | 17 | 18 | 18 | **19** |
| MM333 | 9 | 6 | 14 | 14 | 16 | 16 | 16 | 16 | **17** |
| MM334 | 12 | 8 | 18 | 18 | 19 | 19 | 19 | 19 | **20** |
| MM444 | 16 | 8 | 20 | 26 | 28 | 28 | 28 | 28 | **30** |
| MM245 | 20 | 10 | 18 | 19 | 20 | 20 | 20 | 20 | **22** |
| SS4 | 16 | 14 | 17 | 19 | 23 | 23 | 23 | 23 | **24** |

[Input generation](inputs.py) uses `Random(17017 + 10*c + j).getrandbits(c)` once per row-major input pair with $j=0,1,2$. SS4 multiplies two symmetric $4\times4$ matrices in upper-triangular row-major coordinates, with all 16 output entries. All three axes are tested, taking the first 16 independent echelon images at most. Only MM245 has a larger mode, for which the full flattening is retained. The methods improve 11 of 21 dense and 8 of 8 structured cases over R. The initial A, B and C improvements count 4, 6 and 11 cases with overlap. No parameter search is asserted exhaustive.

**An analytic comparison on $10\times10\times16$.** All ordinary flattenings are bounded by 16. Even the exact rank of any single two-slice restriction is at most $2\min(a,b)\le20$ by summing matrix decompositions. For a standard Koszul flattening on $m$ independent masks, divide by the rank $\binom{m-1}{p}$ of an active simple summand. Dimensions bound the unrounded quotient by

$$
\min\left(\frac{am}{m-p},\frac{bm}{p+1}\right)\le\frac{(a+b)m}{m+1}\le26.
$$

Here $a,b$ again denote matrix sizes. The first inequality follows by averaging with weights $m-p,p+1$. This holds in every orientation. Even a nonnegative weighted sum of these normalized Koszul and pencil demands divided by the peak simultaneous activation is at most 27 after rounding, with the other two legs left intact. Indeed sample each factor uniformly among nonzero vectors. Each row activates with probability at least $1-2^{-m}$, with $m=2$ for a pencil. The peak dominates the mean. For Koszul use $2^m\ge m+1$, and for pencils use $20/(3/4)$. This comparison does not cover arbitrary block maps, recursive substitution or coupled multi-pencil constraints.

**Structured controls.** In [MM444](proofs/MM444-split0.etg) the checker verifies 24 actions covering the 225 rank-four masks. At $w=6$ three allocations give two different profiles, proved separately. For [SS4](proofs/SS4-split2.etg) at cap 23 the tail lift removes every possible residual two at $w=4$. A binary $[19,15,\ge3]$ code is impossible since $20\cdot2^{15}>2^{19}$. The terminal score excludes $w\ge5$.

For context, the adjacent report `../astra_ss4/ASTRA_SS4_REPORT.md` gives 21 and 29 on the matching dense seeds and 27 on SS4. `../astra_frontier/ASTRA_FRONTIER_REPORT.md` reports 20, 25, 26, 31 on MM234, MM235, MM244, MM245. Sudriter's `research/general-reducers/general-reducers-v1.md` reports 19, 24, 34 on MM333, MM334, MM444. These are comparison sources. Their lower-bound proofs were not rerun here.

**A concrete reason to stop the scalar search.** At SS4 cap 27 the output anchor $h=1,w=4$ leaves dimension 15, length 23. Even strengthening every positive residual floor to at least four after the rectangle lift admits a rational distribution. At cap 31 the three dense anchors $1628,19141,49453$ at $w=6$ leave dimension 15, length 25. Even raising all positive floors to at least six admits distributions. [Exact witnesses](out/limits.json) rule out separating these particular residual histograms by (1). The extra lifts are hypothetical stronger constraints for this diagnostic. The witnesses supply neither actual codes nor products. The next useful test would require one assignment of products simultaneously realizing **two** erased supports and the shared outside words.

## 6. False-UNSAT and tamper checks

**Zero false exclusions observed.** Completeness of the small oracle follows by BFS from zero using every nonzero rank-one tensor as an XOR move. Paths and decompositions translate term for term. The two full oracles were the first test gate. Later refinements were checked again at known feasible lengths. A proposed proof counts only if independently accepted.

| Check | Coverage and result |
|---|---|
| [Small oracle](out/tiny.json) | Rank counts at 0,1,2,3 were $(1,27,162,66)$ for 2³ and $(1,63,1050,2982)$ for 3×2×2. All axes, caps 0 through 4, 65,280 dispatches per R/A/B/C. R cut 34,974 and C cut 6,624 with overlap. A and B gave no small cuts. 717,714 direct rank updates and 107,064 pair profiles agreed. |
| [Extended paths](out/extended.json) | The heavy selector was exercised on all 13,056 oracle orientations at true ranks. All 2,304 speculative proposals failed verification as required. Split projections were checked on the same spaces, including symmetry reduction versus unreduced profiles. |
| [Plants A](out/plantsRA.json) and [B/C](out/plantsBC.json) | 144 seeded expansions across 12 shapes, seeds $620317+j$, with cancellations and repeated factors. All axes, 432 dispatches per family including the extended and split searches. B performed 250 full applicable tests under its work budget. [319 orbit reductions](out/split-coverage.json) matched direct computation. A planted length is an upper bound. |
| [Forced branches](out/hard67.json) and [even case](out/hard8.json) | 104 additional random planted tensors per minimum weight 6, 7 and 8. The conditions were forced to hold so branches actually ran. All 118 tight anchors retained a possible basis. All planted odd stars and even cores survived. |
| [Known SAT models](controls.json) | Reconstructed by XOR and compared to independently generated tensor bits. MM234, MM235, MM244, MM333 and two distinct SS4 expansions have lengths 20, 25, 26, 23, 32, 32. All 18 axis cases per family survived. Models were drawn from the adjacent ASTRA Frontier fixture collection. |
| [Adversarial suite](out/attacks.json) | 7,764 invalid cases rejected, including 6,772 proper truncations, altered words and caps, rebound inputs, invalid transforms, missing allocations, singular and invertible false actions, incomplete cases and unjustified graph bounds. [Three late-stage mutations](semantic.py) bring the total to **7,767**. A separate 16 positive controls required live odd/even graphs. |
| [Independent checks](out/layer-cross.json) | NumPy agreed on 24 complete small graph runs, 15 live and 9 empty. Direct elimination checked 158,238 large incidences. The additional full bitset audits are in [audit0](out/audit0.json), [audit1](out/audit1.json) and [audit2](out/audit2.json). |

**Corrections.** I discarded an early shortcut involving padding and packed counts. The first odd pruning loop could lose a valid heavier partner after removing it as a minimum, which could give a false exclusion. The final rule in Section 3C retains that possibility. [Direct unordered enumeration](out/grid-check.json) matched on 1,800 generated profiles, 353 requiring several rounds, and on all three large mask graphs. I regenerated the affected proofs and repeated the oracle, planted, benchmark and tamper checks. The reported bounds were unchanged. Tests complement the proofs and cannot prove implementation correctness for arbitrary inputs.

## 7. Exact replay and trust boundary

Run inside the unpacked evidence directory. `PY` can select a Python interpreter with NumPy 2.x. The tested host used Python 3.14.7, NumPy 2.5.2, GCC 15.2, an AMD Ryzen 9 7950X3D and 12 OpenMP threads for the large graph step. Timings are local single observations excluding compilation and interpreter startup. The standalone first proof also replayed in 7.26 s. A clean extraction passed the 59 quick checks, all extras, the first independent graph audit and the standalone 502-byte proof (6.06 s). The [manifest](MANIFEST.sha256) covers the report, scripts, raw inputs, traces, proofs and archived events as packaged. Check it before rerunning, since timing logs change.

```bash
bash replay.sh quick
bash replay.sh main
bash replay.sh extra
bash replay.sh tensors/D10x10x16-0.json 30 proofs/D10x10x16-0-short.etg
bash moretests.sh audit0
bash moretests.sh audit1
bash moretests.sh audit2
```

`quick` replays 59 smaller certificates. `main` checks the three compact cap-30 proofs. `extra` reconstructs upper models, both field examples, 87 scalar and four residual witnesses. `remainder` replays the three earlier, larger cap-30 proofs. The standalone form takes an external tensor, the cap to exclude and canonical proof bytes. Set `ETG_NUMPY_ONLY=1` for slower Python/NumPy graph replay without C++. [The test driver](moretests.sh) also provides `tiny`, `splits`, `plants1` through `plants3`, `controls`, `heavy`, `forced6` through `forced8`, `attacks`, `semantic`, `graph`, `reference` and `lean`. Search tests use SciPy, with SymPy for rational witness discovery. No optimizer participates in proof acceptance.

[The verifier](verifier.py) checks the externally supplied tensor and cap and recomputes contractions, rank updates, coverage, spectra and graph pruning. `geom.py` uses unbounded integers. In `hull.py`, a transform of a rank indicator has magnitude at most its class size, hence each summed product is at most $2^{2k}$ in absolute value and intermediate inverse sums are at most $2^{3k}\le2^{48}$. Each packed deletion counter has 17 bits for at most 65,535 labels. The C++ worker checks its incidence total against the rank-shell formula. The trusted computing base includes these programs, NumPy and the local compiler/runtime. Build the helper from supplied source. The transport carries no trusted graph totals. Resource limits, unsupported inputs, timeouts, parse errors and unproved cases give **no exclusion**. In particular an inconclusive search never establishes SAT.

[Visualis records](experiments.json) contain 87 named runs, including 84 completed and three failed development runs retained for audit. The failed generator premise, Lean import/lint and missing axis metadata were corrected and rerun. Definitions and events were validated and archived from the requested isolated `/tmp/astra_etg_f2_vis` spool under `visualis/`. Central dashboard ingestion was not confirmed. The wrappers use the same spool when `visualis-protocol` is available. The archive includes the static rendering fixture. Both repositories were read-only throughout.

## 8. Lean 4 and proposed SDT v2 leaf

**What ran.** Lean 4.36 with mathlib checked [ten finite implications](Incidence.lean) and [four integer score computations](Scores.lean). These cover erasure, both shell identities, degree pruning, odd double counting, the allocation arithmetic and the three short-count inequalities. The printed dependencies in [the incidence log](out/Incidence.lean.log) and [score log](out/Scores.lean.log) use only `propext`, `Classical.choice` and `Quot.sound`. The scores use `decide +kernel`. There is no end-to-end Lean rank theorem yet.

**Remaining formalization.** Define a bounded decomposition over `Fin n` and linear masks into `Fin k → ZMod 2`. Prove the injective support embedding and erasure quotient. Derive (1) by finite character cancellation and identify the recurrence by coefficient extraction. Prove the rank update, free-corner formula and tight dual basis over matrices. Relate each computed list to the corresponding Finset, including the two orientations and the mask action cover. Then connect the checked counting lemmas to the three branches, reflect bitset enumeration with exact widths, and induct on the remaining minimum-weight cases. The target implication is `check T cap leaf = true → cap < tensorRank T`. Native graph output alone cannot discharge it.

**Wire proposal.** Current files are compact canonical ASCII arrays `["ETG1",key,n,z,plan]`. Tensor JSON contains `field="f2"`, three dimensions and row-major `bits` with least-significant output bit first. The binding is SHA-256 of `"sudriter-v2" || dims_u8[3] || cap_u64le || words_u32le`. These research files require their own reader.

For a future SDT v2 implementation retain the checksummed zstd frame, transport digest, tensor binding and global budgets of `crates/sudriter-cert/src/codec.rs`. Allocate a fresh leaf tag at integration time after checking the registry, which used tags through 40 on inspection. The payload would contain these fields in order.

| Field | Encoding and obligations |
|---|---|
| version, axis, rule | Three bytes. Version 1, axis 0–2, rule R/A/B/C. Pin the basis ordering of `geom.py`. R/A carry a score, B a cutoff and score. |
| C case vector | Shortest unsigned base-128 count, then typed stages for consecutive minima starting at the recomputed least rank. Require exactly one final `end` or `single`. |
| Stage arguments | `all/rect/end` take one score, `tail` a cutoff and score, `peel/odd/even` a demand and score. `basis` carries the threshold and a complete list of conditional ceilings and scores in increasing $u$. `split/separate` give side maps and one score or all scores in lexicographic profile order. `single` is empty. |
| Bounded integers | Encode signed scores by canonical ZigZag varints, with length inferred from the current code, or a dedicated dimension-contradiction flag. Include explicit lengths for lists and rows of side maps. Recompute every count and coverage obligation. |

Retain the prototype limits of 262,144 raw leaf bytes, dimensions 1–32, $k\le16$, $n\le52$, $|f_i|<2^{112}$, at most 33 stages and 64 supplied maps per stage. Use big integers for score products and precharge incidence and graph work. Reject extra bytes, unsupported kinds, incomplete coverage and non-strict contradictions. The mathematics is dimension independent. These are engineering limits of this replay profile. **Recommendation.** Keep the small scalar, parity, deletion and erasure checks available for research. Prioritize a verified implementation of the common-product graph step before integrating it into a production solver.
