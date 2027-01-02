# Two erased supports and anisotropic Krawtchouk over $\mathbb F_2$

**ETG-AK · Round 4 · 2 January 2027**

## 1. Decision

**No-go for the two requested frontier increases.** SS4 at 27 and all three dense $10\times10\times16$ inputs at 31 remain open. There is no proof here of 28 or 32 respectively, and no new upper decomposition. **Go for the projector and incidence checks.** They prove three increases from 22 to 23, and eliminate the specific two-minimum scenarios behind both frontier proposals.

| Input | Result of this round | What remains |
|---|---|---|
| SS4, cap 27 | In any shortest model under the cap, the output code has **at most one** word of weight four. All overlaps and all disjoint realizations of two such words are excluded. | Zero or one four. The previously reported interval stays $[27,32]$. |
| Dense $10\times10\times16$, seeds 17177–17179, cap 31 | **No word of weight six** in any shortest model under the cap. Also six specified patterns with tight weights seven or eight are excluded. | Minimum at least seven. If no sevens, each draw needs at least 168 eights, of which at least 44 have rank eight. The earlier lower bound stays 31. |
| Dense $8\times8\times12$, seeds 17137–17139 | **$R_{\mathbb F_2}\ge23$ on all three.** Each cap-22 refutation uses a root weight inequality and the compatible subsets of tight supports. | No claim at cap 23. |
| Dense $6^3$, seeds 17077–17079 | **$R_{\mathbb F_2}\ge13$ on all three.** At cap 12 the last two separate signed AK from every radial score with parity on all three individual axes. | Seed 17078 gains one over the earlier combined result. |

All bounds concern particular tensor bits. The mathematical rules apply to arbitrary binary tensors. Dimensions, branch weights and work limits restrict the implemented search. The verifier never recognizes a tensor name, seed, multiplication table or expected answer. I kept conditional conclusions in a separate executable. A surviving relaxation does not construct a code or a tensor decomposition. A slack word has weight strictly greater than its contraction rank.

**Evidence.** [Replay commands](#9-replay-and-provenance) · [benchmarks](BENCHMARKS.csv) · [rank checker](cert.py) · [conditional checker](condition.py) · [Lean lemmas](Two.lean) · [experiment index](experiments.json). Comparisons use the supplied [previous ETG report](../astra_etg_f2/ASTRA_ETG_F2_REPORT.md), especially Sections 3C–D and 5, [round-three derivations](../math_round3/UNIFIED_AND_ETG.md) and [SS4 report](../astra_ss4/ASTRA_SS4_REPORT.md). Those sibling paths are local context. All replay inputs are bundled.

## 2. Which drop is valid?

Fix a section on any axis. Take independent contraction images $M_{e_i}$ and write $M_h=\sum h_iM_{e_i}$ for $h\in H=\mathbb F_2^k$. Use a linear section of the contraction map. Write $d_h=\operatorname{rk}M_h$. If tensor rank is at most $n$, take a shortest decomposition and pad to $n$ positions with inactive columns. It induces

$$
  W_h=\{i:h\cdot a_i=1\},\quad M_h=\sum_{i\in W_h}P_i,\quad
  P_i=x_i y_i^T,\quad w_h=|W_h|\ge d_h .
$$

Here $a_i$ encodes evaluation of the third factor in the section. The support map is linear and injective since $d_h>0$ for $h\ne0$. Active products are linearly independent. A dependence lets us replace one product by a sum of the others and absorb its third factor into theirs, saving a term. In particular, active positions carry distinct products. This last assertion is used only for shortest models. Let $A_i$ count nonzero labels of weight $i$, with the code specified by context.

**Two erasures.** Take distinct nonzero $h,g$ of weights $w,u$, overlap $o$, $U=\langle h,g\rangle$ and $s=w+u-o$. Delete the union of the supports. The residual is a linear map on $H/U$, represented by a true linear complement in [pair.py](pair.py). For $x\notin U$ let $v_x$ be its outside weight. Then

$$
 4v_x=\sum_{z\in U}w_{x+z}-2s,\qquad
 v_x\ge \max\left(0,\left\lceil{\sum_{z\in U}\max(m,d_{x+z})-2s\over4}\right\rceil\right)
 \tag{1}
$$

whenever the four weights are at least $m$. Each erased position is present twice and each outside position zero or four times. After one erasure the analogous formula is $2v_x=w_x+w_{x+h}-w$.

**The dimension needs a proof.** The domain has dimension $k-2$. Its image can be smaller. The even $[4,3,2]$ code with generator columns $(1,2,4,7)$ has disjoint words of weight two covering every coordinate. Erasing them kills the third direction too. Diagonal matrix units as products realize the example as a tensor. When $s<2m$, (1) proves injectivity. This includes a strictly shortest first word with a second-shortest partner and $m=u$. Disjoint equal minima need a separate check. AK below remains valid without injectivity.

| Hypothesis | One erasure | Two erasures, length and domain dimension |
|---|---|---|
| SS4, $w=u=4$ | $23,15$ | $19+o,14$. Minimum four already forces $o\le2$. |
| Dense, $w=u=6$ | $25,15$ | $19+o,14$ with $o\le3$. Length 18 would require a larger union, for example disjoint weights six and seven. |

A binary $[19,14,\ge4]$ code would puncture to $[18,14,\ge3]$, contradicting $19\cdot2^{14}>2^{18}$. **The argument stops at length 19.** At length 20 take a parity-check matrix with 20 distinct columns $(1,x)$ spanning $\mathbb F_2^6$. Any three are independent. In addition, the original minimum four need not survive puncturing on a union. The proof in Section 6 counts short residual words explicitly.

## 3. AK, cut parity and the direct experiments

### The finite identity

For any linear support map with columns $a_i$, including a residual map, put

$$
 K_j(t;n)=\sum_{\ell=0}^j(-1)^\ell {t\choose\ell}{n-t\choose j-\ell}.
$$

Then for every $v\in H$ and $0\le j\le n$,

$$
 B_j(v)=2^{-k}\sum_{h\in H}(-1)^{h\cdot v}K_j(w_h;n)
 =\#\{J\subseteq[n]: |J|=j,\ \sum_{i\in J}a_i=v\}\ge0. \tag{2}
$$

Indeed $K_j(w_h;n)$ is the sum of the characters of the $j$-subsets. Swap the finite sums. A nontrivial character cancels by translation, and the trivial character sums to $2^k$. Also $w_h\bmod2=h\cdot\lambda$ with $\lambda=\sum_i a_i$.

A nonnegative integer array $\alpha_{v,j}$ gives $F_h(t)=\sum_{v,j}\alpha_{v,j}(-1)^{h\cdot v}K_j(t;n)$ with $\sum_h F_h(w_h)\ge0$. For fixed parity mask $\lambda$, maximize each $F_h$ independently on $D_h\le t\le n$ of that parity, with $w_0=0$ fixed. An empty set or a **strictly negative** sum excludes this parity. A menu must cover every parity. For even and odd maxima $E_h,O_h$, the doubled sum is

$$
 2F_0(0)+\sum_{h\ne0}(E_h+O_h)+
 \sum_{h\ne0}(-1)^{h\cdot\lambda}(E_h-O_h).
$$

[ak.py](ak.py) computes every value by the integer Walsh transform and separately masks infeasible parities. [spectral.py](spectral.py) also groups frequencies by the transforms of rank-class indicators and expands their complete sums. No symmetry assumption enters this grouping. Radial means $v=0$ only. The direct tests use $D_h=d_h$, without extra pencil constraints.

### Measured lower bounds

Single numbers apply to all three draws where relevant. Columns report achieved bounds. The bounded menu and frequency searches need not be optimal. All three axes entered the radial and parity sweep. Extra signed searches used selected sections. The last column is copied from the preceding ETG study for comparison.

| Input | Radial | Radial menu + parity | Best direct incl. signed AK | This round incl. incidence | Previous ETG |
|---|---:|---:|---:|---:|---:|
| $6^3$ | 12 | 13/12/12 | 13 | **13** | 13/12/13 |
| $7^3$ | 15 | 15 | 15 | 15 | 15 |
| $8^3$ | 18 | 18 | 18 | 18 | 18 |
| $9^3$ | 21/21/20 | 21 | 21 | 21 | 21 |
| $10^3$ | 23/24/23 | 24 | 24 | 24 | 24 |
| $8\times8\times12$ | 21 | 21 | 21 | **23** | 22 |
| $10\times10\times16$ | 29 | 29 | 29 | 29 plus conditional results | 31 |
| MM333 | 16 | 16 | 17 | 17 | 17 |
| MM444 | 28 | 28 | 30 | 30 | 30 |
| SS4 | 23 | 23 | 23 | 23 plus conditional result | 24 |

**A strict separation.** For $6^3$ at cap 12, [six rational witnesses](out/radial-cut-witnesses.json) give feasible weight distributions for every axis separately. The surviving parity masks are $(45,14,16)$ for seed 17078 and $(54,7,6)$ for 17079. Every per-label distribution has mass one, meets the floor and parity, and satisfies all $B_j(0)\ge0$ in expectation. Consequently **no** combination of radial inequalities and these independent label restrictions can reject that mask, even with separate scores for each parity. [Signed proof 1](proofs/D6x6x6-1-full.two) on axis 2 covers $55+7+1+1$ masks and [proof 2](proofs/D6x6x6-2-full.two) on axis 0 covers $62+1+1$. They take 835 and 1,234 bytes respectively. Axis choice matters. Seed 17078 also has a [full signed witness on axis 0](out/D6x6x6-1-12-ak0.json).

**A limit for direct AK.** At parity zero, [SS4 at 27](out/SS4-27-ak.json) and dense at 31 ([17177](out/D10x10x16-0-31-ak.json), [17178](out/D10x10x16-1-31-ak.json), [17179](out/D10x10x16-2-31-ak.json)) admit rational distributions on the output section satisfying **every** $v,j$. The masses even obey $w_h\ge\max(d_h,6)$ on SS4 and $\max(d_h,8)$ on the dense inputs for nonzero $h$. There is also a [MM444 cap-30 witness](out/MM444-30-ak.json). The checker expands class indicators, checks integer numerators, then uses $K_{n-j}(t)=(-1)^tK_j(t)$, shifting $v$ by $\lambda$ for the other half. These are barriers for the specified marginal LP on those sections. Coupled products, integrality, other sections and extra inequalities remain available.

## 4. Two-support tests and compatible subsets

### Two Sylvester rectangles

Suppose $h$ has weight $w$ and excess $e=w-d_h$. Write $R,C$ for the row and column spaces of $M_h$. The actual right and left factors extend them by $r,\ell$ dimensions with $r+\ell\le e$, by Sylvester applied to the two factor matrices with inner dimension $w$. For a matrix $G$ let $x,y$ be the increases of row and column rank over $R,C$, and $c$ the rank after quotienting both sides. Then

$$
 \mu(G)=\min_{D\in C\otimes R}\operatorname{rk}(G+D)=x+y-c .
$$

In bases adapted to $C,R$, the upper left block is free. Pivot on the fixed opposite block of rank $c$. The two remaining off-diagonal blocks force independent ranks $x-c,y-c$, and the free block can be chosen to contribute zero more. Removing the enlarged rectangle costs at most $r+\ell$ extra rank in total and at most the relevant increase on each side.

Thus for one common allocation $i=r\in[0,e]$ valid for **all** labels, a lower bound on outside weight is

$$
 L_h(G)=\max(0,x-i,y-(e-i),\mu(G)-e).
$$

Use an independent allocation for $g$ and sum both budgets on the sums of their original row and column spaces. Apply the one-erasure bound at $x,x+g$ for $h$, combining each rectangle bound with the two-weight identity. If the two resulting floors are $a,b$, then $v_x\ge\lceil(a+b-(u-o))/2\rceil$. Use the swapped bound as well, and maximize with (1) and the union rectangle. For a shortest word followed by a second-shortest word, $w_{h+g}\ge u$ also gives $2o\le w$. The profile routines restrict to this overlap range. A branch fixes the two allocations. A global exclusion must cover every possible allocation.

### Enforcing shared products

Every common product $P$ satisfies $\operatorname{rk}(M_h+P)\le w-1$ and the analogous test at $g$. For tight $h$, meaning $w=d_h$, factor $M_h=YZ^T$ with both sides of full column rank. A rank-one drop has exactly the form $(Ya)(Zb)^T$ with $a^Tb=1$. Necessity of membership in both spans follows by restoring one product to a rank-$(w-1)$ matrix. In these coordinates $I+ab^T$ has a one-dimensional kernel exactly when $a^Tb=1$. In a tight decomposition the two coordinate families are dual bases since their product is $I$. Thus a common family must be independent on each side and have identity cross-pairing in **both** factorizations.

For fixed supports, enumerate the $s$ distinct products in their union, indexed by $D$. Let $I_z$ be the inside support for $z\in U$. For $x\notin U$, any actual choice $I\subseteq D$ gives

$$
 v_x\ge \min_{I\subseteq D}\max\left(0,\operatorname{rk}\left(M_x+\sum_{i\in I}P_i\right),
 m-\min_{z\in U}|I\triangle I_z|\right). \tag{3}
$$

The two terms are the outside matrix rank and the strongest of the four weight constraints. Choices for different cosets may be incompatible. Minimizing separately relaxes this consistency. Run (2) and cut parity again at length $n-s$ with these floors.

**Measured ablation.** [First batch](out/totals-pairs.json) contains 30 rectangle branches (6 cut, 5 all-frequency fractional witnesses, 19 unresolved) and 19 fixed assignments (18 cut, 1 unresolved). [Common-product batch](out/totals-joint.json) contains 18 more fixed assignments (17 cut, 1 unresolved). An additional [one-frequency search](out/split-residual.json) on eight open rectangle profiles left all eight unresolved. These are selected tests, possibly overlapping, with local hypotheses. For example, on seed 17177, $(h,g,w,u,o)=(1628,13052,6,6,1)$ yields length 20 and floor histogram $(1,0,0,241,12388,3754)$. A [rational signed AK witness](out/D10x10x16-0-pairs.json) survives. Section 7 excludes the anchor itself using compatibility. On SS4, $(1,2,4,4,1)$ gains 10,157 higher floors over (1) but stays open under this rectangle search.

### Pricing short residual words

The exhaustive arguments use the **radial subset of AK** after imposing product consistency. They do not require a conjecture that a nonzero frequency will separate every branch.

For any injective code of length $N$ and dimension $K$, take $f(t)=\sum_j\alpha_j K_j(t;N)$ with $\alpha_j\ge0$. Let $G(i)=\max_{i\le t\le N} f(t)$, $b=G(T+1)$ and $p_i=G(i)-b$ for $1\le i\le T$, zero beyond $T$. Then

$$
 \sum_{i=1}^{T}p_i A_i\ \ge\ L=-f(0)-(2^K-1)b. \tag{4}
$$

This follows by bounding each nonzero summand in (2) by $b+p_i$. The prices are nonnegative and decreasing weakly. A lower weight floor therefore gives an upper bound on the contribution. After deleting impossible levels, divide by a common divisor and round the demand up. [tables.py](tables.py) independently recomputes the numbers from proof coefficients by multiplying $(1-X)^t(1+X)^{N-t}$.

### One tight support constrains every partner at once

Fix tight $h$ of weight $w$. In the coordinates above, each subset of $q$ true products has sum $YEZ^T$, where $E$ is a rank-$q$ idempotent, a sum of $q$ of the same dual-basis projectors. For each pair $\{x,x+h\}$ other than $\{0,h\}$, orient it so the inside size $q\le w/2$. When both original weights are at least $w$, its outside weight is at least

$$
 \max(w-q,\operatorname{rk}(M_x+YEZ^T)).
$$

Define $c(E)$ by summing the price of this floor over **all** $x\ne0,h$. Each actual pair contributes to a selected projector. Summing over the compatible projectors therefore bounds the total price from above, even though it allows unrelated labels. At $2q=w$ both orientations occur, so halve that layer. Equivalently take one projector per complementary pair since $c(E)=c(I+E)$ by $x\mapsto x+h$.

[project.cpp](project.cpp) enumerates a canonical basis $U_0$ of every $q$-space and each left inverse $L_0U_0=I$. Every idempotent occurs exactly once as $U_0L_0$. The count is the Gaussian coefficient $\genfrac{[}{]}{0pt}{}{w}{q}_2$ times $2^{q(w-q)}$. Eliminate $YU_0$ to leading unit vectors once and reuse the complementary row pivots for the rank updates. At $w=6$ there are 882,913 entries for $q=0,1,2,3$.

[proj.py](proj.py) bounds the maximum over true bases in three ways.

1. **Largest sums.** For each $q$ take the largest $\binom wq$ entries and apply the middle-layer factor. True subset projectors are distinct. Rounding down the halved sum is valid since the true contribution is integral.
2. **Charge to individual products.** Divide each charge among its $q$ products. A selected rank-one $P$ can occur only in projectors with $PE=EP=P$, and in exactly $\binom{w-1}{q-1}$ of them in that layer. Sum that many largest compatible prices per $P$ and take the largest $w$ totals. Add $c(0)$. For truncated lists the first omitted price bounds every missing entry. The common scale 12 suffices for $q\le3$ and the half factor.
3. **Exact six-product test.** A true basis has ten unordered splits into triples. For a split with triple projector $E$, use the score

$$
 2c(0)+2\sum_i c(P_i)+5\sum_{\{i,j\}\ {\rm together}}c(P_i+P_j)+20c(E).
$$

Every pair lies together four times. Averaging the scores therefore gives twice the full compatible price. If the price reaches $L$, one split scores at least $2L$. Enumerate the 357,120 complementary projector pairs. Each side has $|\mathrm{GL}_3(2)|/3!=28$ unordered dual bases. Maximize the internal terms independently to skip light splits. For every remaining pair of bases at threshold recompute the full price, including all cross pairs. This is exhaustive for the stated price condition.

## 5. Three unconditional cap-22 refutations

On the output sections of dimension 12, (4) after excluding weight four requires

$$
 73 A_5+32 A_6\ge2464 . \tag{5}
$$

The following demands apply to the code after erasing an anchor. Write $a_i$ for its weight counts.

| Anchor | Residual | Required by (4) |
|---|---|---|
| 4 | $[18,11]$ | $16a_2+6a_3+3a_4\ge45$ |
| 5 | $[17,11]$ | $10a_3+3a_4\ge148$ |
| 6 | $[16,11]$ | $63a_3+10a_4\ge1400$ |

Process weights in increasing order. For each weight, count **every** lower-rank label as still possible, including a label already excluded at a smaller weight. Count unexamined and unresolved tight labels too. In draw 1 a single rank-four label may have weight five. For an anchor of weight six, at most one pair then contains a shorter word. Its outside weight is at least $\lceil(5+6-6)/2\rceil=3$, so allow it 63 units and require only 1,337 from ordinary pairs. This also proves residual injectivity. All other cases here have minimum at least the anchor weight at the point of use.

| Seed and logs | Rank 4 excluded / candidates | Tight 5 excluded / candidates | Tight 6 excluded / candidates | 6 cuts by largest sums + charge | $(A_5,A_6)$ ceilings | Upper side of (5) |
|---|---:|---:|---:|---:|---:|---:|
| [17137](out/D8x8x12-0-tight.json) | 0/0 | 16/16 | 461/521 | 459 + 2 | (0,76) | 2432 |
| [17138](out/D8x8x12-1-tight.json) | 1/1 | 13/13 | 475/535 | 452 + 23 | (1,74) | 2441 |
| [17139](out/D8x8x12-2-tight.json) | 0/0 | 20/20 | 486/542 | 477 + 9 | (0,76) | 2432 |

Each ceiling contradicts (5). For example, the middle draw leaves $14+(535-475)=74$ possible sixes. The checker can stop once even giving the remaining labels full credit cannot reach the demand. This is a global rank argument from all partner labels at a tight anchor. The sampled two-erasure cuts alone would have left a coverage gap.

| Certificate | Bytes | Initial run (s) | Clean compiled replay (s) |
|---|---:|---:|---:|
| [17137](proofs/D8x8x12-0-tight.two) | 278 | 19.36 | 18.91 |
| [17138](proofs/D8x8x12-1-tight.two) | 344 | 18.52 | 18.02 |
| [17139](proofs/D8x8x12-2-tight.two) | 278 | 25.94 | 21.00 |

## 6. SS4 at 27 — every pair of fours is impossible

**Conditional theorem.** Every shortest model of length at most 27 has $A_4\le1$ on the output section. The previous SS4 calculation reported $A_4\le15$. The [1,177-byte proof](proofs/SS4-cond.two) and [full counts](out/SS4-cond.json) took 10.30 s initially and 10.17 s on a clean build.

**Coverage.** Minimum contraction rank is four and 226 masks have that rank. Any four is tight. [orbits.py](orbits.py) checks invertibility and the action of each supplied left and right map on every basis matrix of the section, then verifies bijectivity of the induced label map. Transposition is checked too. These maps preserve rank-one products and every section equation, which suffices for the necessary conditions. Breadth-first traversal using 12 checked generators and transposition covers all $\binom{226}2=25{,}425$ unordered pairs in 14 orbits. The checker derives the orbits. No table of presumed representatives is accepted.

**First dispose of all overlaps.** Positive overlap forces $d_{h+g}\le6$. For each such representative, at least one of the row and column sums has dimension at least seven. The corresponding intersection has dimension at most one, so two shared products are impossible by independence. For overlap one, [ocheck.py](ocheck.py) enumerates every simultaneous rank-one drop. This gives 16 representative jobs including the choice of common product. After removing that product, each side has rank three and exactly 28 unordered dual bases. This gives $16\cdot28^2=12{,}544$ assignments. Flipping either anchor normalizes the corresponding private subset to size at most one. Try both settings of the common bit and all four lifts of every nonzero coset. The output code after erasure is $[20,14]$ by (1).

**Count the outside products as well.** For an assignment and a coset, form the outside matrix for each admissible inside choice. Ignore choices of floor greater than four. If some choice has outside rank below four, give the coset the price of its cheapest weight floor among such choices. This dominates any rank-four option. All remaining cosets contributing at weight four must use four distinct actual outside products. Each must drop the rank of one of their possible rank-four matrices. List the 120 drops of each such matrix, taking a union per coset. For each product count distinct eligible cosets. If $D_1\ge D_2\ge\cdots$ are these degrees and $N$ positions remain, then the number of these tight residual fours is at most

$$
 \left\lfloor \frac{\sum_{i=1}^{N}D_i}{4}\right\rfloor .
$$

This follows by counting incidences with the actual outside positions. Pad the list with zeros. Granting the lower-rank choices their entire price separately can only increase the upper bound. [native.cpp](native.cpp) implements this step in `outside4`.

A profile $(b_2,b_3,b_4)$ counts the weight floors given credit, including the outside bound in the last bin. The profile bounds the corresponding **weighted sums**, even when a label with floor two is actually a three. The overlap branch has minimum residual weight at least one by (1), and the complete enumeration finds no floor one. Every profile must be able to meet both inequalities from (4)

$$
 7b_2+b_3+b_4\ge84,\qquad 8b_2+2b_3+b_4\ge100 .
$$

For example, $(h,g,P)=(1,2,2050)$ has a maximal profile $(3,13,40)$ whose first score is 74. At least one demand fails on every componentwise maximal profile. This finishes overlap one.

**Now dispose of disjoint supports.** Since overlaps have just been excluded globally, any other four is disjoint from both. Normalize the two private subset sizes to $a,b\le2$. A nonempty inside choice touching an anchor requires total weight at least five. For an empty choice and outside weight at most three even the original minimum fails. Hence for $v_x\le3$ the floor is at least $\max(\operatorname{rk}(M_x+E+F),5-a-b)\ge1$, where $E,F$ are the two private subset sums. This closes the possible extra kernel. The residual is $[19,14]$. At weight four an empty choice can contribute at most $\lfloor19/4\rfloor=4$ additional disjoint words. Credit all four.

A tight rank-four block has $|\mathrm{GL}_4(2)|/4!=840$ unordered bases. Its normalized subset sums range over $1+120+280=401$ choices, retaining one of each complementary rank-two pair by flipping the anchor. Each actual basis uses eight choices. [disjoint.py](disjoint.py) checks $14\cdot840^2=9{,}878{,}400$ assignments. Rank changes of at most the update rank justify the early skips. As in the overlap search take all label lifts. No assignment has a floor one.

**Syndrome filter.** If the actual residual has $i$ weight-two words, its 19 check columns in $\mathbb F_2^5$ are nonzero and have at least $19-i$ distinct values. Each repeated value of multiplicity $r$ costs $\binom r2\ge r-1$ twos. Choose $m=19-i$ distinct values for small $i$. Let $l$ be the maximum size outside a linear hyperplane, and $T$ the number of unordered zero-sum triples in this set. Then

$$
 T\ge(m-l)\max(0,l-8),\qquad
 192T\ge m^3+(m-2l)(32m-m^2).
$$

For the first inequality translate the $l$ outer points by each nonzero inner point. Two sets of size $l$ in a coset of size 16 meet in at least $2l-16$ points. Divide by two for unordered pairs. For the second, the sum of cubes of the indicator's Walsh coefficients is $32\cdot6T$. Every nonprincipal coefficient is at least $m-2l$, and their squared sum is $32m-m^2$. Minimizing the two bounds jointly over $l\le16$ gives at least $24,16,8,0$ triples for $m=19,18,17,16$ respectively.

For floors two and three with counts $b_2,b_3$, some $i\le b_2$ must satisfy $b_3+b_2-i\ge T_{\min}(19-i)$, taking zero for $i\ge3$. Exactly 16,375 assignments survive this necessary test. [last.py](last.py) then reapplies the outside-degree bound, checks the lower bins against the first pass, and allows four extra empty choices. The two remaining demands are

$$
 5b_2+b_3+b_4\ge153,\qquad 23b_2+3b_3+3b_4\ge491 .
$$

Every surviving profile violates at least one. This proves the theorem.

**Where to stop.** A lone four leaves $[23,15]$ with minimum at least three, requiring at least 13 residual threes or fours by (4). [The single-support test](ssone.py) leaves all 840 bases at each of the three representative anchors $1,2,33825$ at this threshold. Zero fours is also possible in the relaxations. The preceding SS4 study exhibits an abstract $[27,16,5]$ code surviving its aggregate tests. A useful next test would force the same products and additive labels across several weight-five or weight-six partners, including words whose rank is below their weight.

## 7. Dense at 31 — exclusions and remaining demand

**Minimum theorem.** Each output section has dimension 16 and minimum rank six. A word of weight six would be tight and its residual would have parameters $[25,15,\ge3]$. Equation (4) requires

$$
 448a_3+192a_4+65a_5+15a_6\ge4720 .
$$

The complete six-product split test of Section 4 checks 357,120 splits **per anchor**. This covers the [earlier scalar examples](../astra_etg_f2/out/limits.json) at masks 1628, 19141 and 49453. Draw 2 has just one candidate for weight six even before imposing compatibility.

| Seed | All rank-six masks | Basis pairs reaching split threshold 9440 | Largest full price among them |
|---|---|---:|---:|
| [17177](out/D10x10x16-0-cond.json) | 1628, 13052, 23807, 51104 | 1080 | 3127 |
| [17178](out/D10x10x16-1-cond.json) | 19141, 25904, 56601 | 495 | 3295 |
| [17179](out/D10x10x16-2-cond.json) | 49453 | 0 | No candidate |

The split argument guarantees that every basis reaching 4,720 would appear among the threshold hits. There are none reaching that full price. Thus every shortest model under the cap has output minimum at least seven. This statement also removes both weight-six anchors of the proposed pair strategy.

**Two-support exclusions at the next weights.** The listed pairs have equal tight weights $4+q$ with overlap $q$, so the sum has weight eight. [common.py](common.py) enumerates all possible shared sums by taking each $q$-space in the common column space, fixing its echelon basis and taking all row directions jointly dual to it under both inverse pairings. A change of column basis accompanied by its inverse transpose on the right preserves the sum and the two identity pairings. This covers the true sum without enumerating every basis of it.

The remaining two blocks have rank four. For each common sum enumerate the $840^2$ private bases. Permit arbitrary changes within the shared rectangle, a relaxation of the shared subset. For private sizes $a,b$ use the maximum of the completed rank $\mu$, (1), and

$$
 7-\max_{0\le p\le q}\min(a+b+p,\ 4-a+b+q-p,\ 4-b+a+q-p,\ 8-a-b+p).
$$

Here $p$ counts shared positions. These are the four inside weights before minimization. Private complements are legitimate since the common block can change and all lifts are tried. [pencils.py](pencils.py) takes the minimum floor per coset and private subset pair and sums the prices over each basis pair. Counting a coset several times overestimates the price. With $q=3$ the $[20,14]$ price vector is $(88,37,12,3)$ and demand 340. With $q=4$ the $[19,14]$ prices are $(27,13,2)$ and demand 29. Both residuals are injective by (1).

| Seed and logs | $q=3$ masks | Sums, max price | $q=4$ masks | Sums, max price | Clean replay incl. minimum (s) |
|---|---|---|---|---|---:|
| [17177](out/D10x10x16-0-pattern.json) | 573, 6660 | 1, 15 | 1, 64 | 14, 2 | 16.20 |
| [17178](out/D10x10x16-1-pattern.json) | 440, 1257 | 1, 15 | 3, 120 | 8, 4 | 11.15 |
| [17179](out/D10x10x16-2-pattern.json) | 77, 228 | 1, 39 | 2, 284 | 14, 4 | 14.59 |

These are six complete **individual** exclusions. The proof does not cover every pair of sevens or eights. Pairs with larger private blocks, slack labels, and different overlaps remain.

**Remaining incidence demand.** Let $t=A_7$, $J$ count tight eights, $H_0=\{h:0<d_h<8\}$, and $r(z)$ count unordered pairs of distinct members of $H_0$ summing to $z$. The [root and residual scores](out/frontier.json) give

$$
 377094144t+155975680A_8\ge26195656704 .
$$

For every eight, including a slack eight, one erasure leaves $[23,15,\ge3]$ and requires at least 13 pairs of residual weight three or four. At most $t$ pairs contain a seven. Every remaining such pair must be two eights, since their weights sum to at most 16. For a slack anchor $h$, at most $r(h)$ pairs use two slack eights. Therefore

$$
 \sum_{h\ {\rm slack\ eight}}\max(0,13-t-r(h))
 \ \le\ 2\sum_{j\ {\rm tight\ eight}} r(j)+\binom J2 .
$$

A line with two slack eights and one tight eight is charged at most twice. Two tight eights determine a unique possible slack anchor. [frontier.py](frontier.py) minimizes the left side with the largest available $r(h)$ and maximizes the right with the largest $J$ values for rank-eight labels. For $t=0$ this forces $A_8\ge168$ and $J\ge44$ on each draw. These are necessary counts. A practical next exclusion would bound the number of tight eights that can coexist with the required pairs, with separate accounting for $t>0$.

## 8. Verification and trust boundary

**Observed false UNSAT count is zero.** These are proofs conditional on the correctness of the small checking algorithms and their implementation. Testing cannot prove universal software correctness. The checker recomputes from external tensor bits, external cap and witness bytes. It trusts no search result, optimality claim, cached profile, orbit size, hit count, integer margin or previous bound. The input generator and benchmark dispatch know the examples. The inference rules do not.

| Check | Coverage and outcome |
|---|---|
| [Exhaustive BFS](out/check-tiny.json) | Two path/distance implementations enumerated all 256 and 4,096 states by XOR with every nonzero rank-one tensor. Rank histograms from rank zero were $(1,27,162,66)$ and $(1,63,1050,2982)$. Reconstructed a shortest model of every state. All axes, caps 0 through 4 gave 65,280 queries, 34,974 checked cuts and 30,306 feasible cases. Every feasible case survived. Checked 25,160 realized joint and fixed-support profiles, including kernel collapse. |
| [144 planted tensors, group 1](out/check-0.json) · [group 2](out/check-1.json) · [group 3](out/check-2.json) | Seeds $620317+j$, 12 shapes through $10\times10\times16$, repeats and cancellations included. Rebuilt every tensor, checked all $v,j$ at the realized lengths for 432 orientations, actual parity, mixed signed scores, replay challenges, and 200 small searches. Complete paired profiles for small sections and sampled coset checks for large ones. Planted lengths are upper bounds. |
| [Known models](out/check-known.json) | Two distinct SS4 expansions of length 32, MM333 of length 23 and MM244 of length 26. Rebuilt by XOR against separate tensor generation on all 12 orientations. All 6,289,152 realized AK cells passed. This checks existence at those lengths. |
| [Component](out/audit-forced.json) [checks](out/audit-large.json) | Independent Python elimination for 11,813 projector prices, four planted dual bases, a planted full subset family and 784 live splits. [240 independently minimized cosets](out/audit-profile.json) used 364,800 direct rank checks. [576 common rectangle identities](out/audit-pairs.json) and planted shared and disjoint branches passed. The native overlap profiles matched the separately enumerated drop tables. |
| [Adversarial suite](out/tamper.json) | All 11,041 invalid cases rejected, including 10,104 proper truncations, cap or input substitutions, noncanonical frames, type confusion, invalid parity coverage, false invertible actions, missing or inflated incidence profiles, altered rational masses and a third erased kernel direction. Valid shorter covers remain acceptable. |

The small BFS dimensions cannot exercise the entire rank-six or codimension-five search. The planted component checks exercise those paths separately. During development a deletion originally classified as tampering turned out to leave a valid parity cover. The final suite explicitly accepts the valid subcover and rejects the deletions that leave gaps. Failed pilot, dispatch, Lean and test-harness runs remain visible in the experiment index.

**Arithmetic.** GF(2) elimination is XOR. The simplex in [lp.py](lp.py) uses a common integer denominator and exact ratio tests. It only proposes data. The signed transforms and certificates use Python integers or explicit common rational denominators. No numerical tolerance participates in a verdict. The native kernels use fixed-width integers for bounded counts, ranks and masks. At most $65{,}535$ prices below $32{,}768$ fit the signed 32-bit projector accumulator. The split path requires individual entries below $10^6$ and threshold below $10^8$. Its scores and pair counts fit signed 32 bits. Larger reductions use 64-bit or Python integers. The realized AK control transforms are bounded by $2^{40+16}$. Timings are approximate wall times.

**Limits.** Inputs have three positive dimensions at most 32 with row-major unsigned output masks. Section generation uses up to 16 independent echelon images in insertion order, with highest-set-bit pivots. These are linear combinations of the input slices. Mask IDs in this report refer to that basis. Caps are 0–40. The projector path uses factor dimensions at most 12 and weights at most six. Packed matrix paths require at most 128 entries, with the outside-four table also requiring $a+b\le21$. The paired-four proof requires a checked transpose action and residual codimension five. Hit buffers have explicit rejection limits. Unsupported sizes, incomplete covers, overflows, errors, budget exhaustion and equality at a strict cut yield no rank claim. This research verifier uses Python, NumPy, ctypes and compiled C++ as its trusted computing base. It is not a hardened untrusted-file service.

## 9. Replay and provenance

The evidence ZIP contains all 36 research proofs, 25 input tensors, controls, sources, result tables and Visualis records. No shared library is shipped. Extract into a clean directory and run from its root. Verify the manifest **before** replay since benchmark and audit commands regenerate some tables. The current directory must be writable. [go](go) sets the isolated spool and local temporary directory. `PY` can select a Python with NumPy 2.x. A local environment is auto-selected if available. Use a Linux machine with a C++20 compiler supporting OpenMP and 128-bit integers. Install `visualis-protocol` on the command path for instrumented replays.

```bash
sha256sum --quiet -c MANIFEST.sha256
bash build
bash replay.sh quick
bash go "Recompute reported inequalities" tables.py
bash replay.sh tight 0
bash replay.sh tight 1
bash replay.sh tight 2
bash replay.sh one
bash replay.sh dense 0
bash replay.sh dense 1
bash replay.sh dense 2
bash replay.sh pairs
bash replay.sh controls
bash replay.sh audit
bash replay.sh lean
bash replay.sh archive
```

- `quick` replays the 26 direct proofs over 24 benchmarks and checks six signed and six radial fractional witnesses. Its tight columns are read from logs. Use the three `tight` commands for the actual cap-22 refutations.
- `one` and `dense` emit conditional conclusions only. Each dense command includes the minimum calculation. The three smaller `-cond.two` files can also be checked separately. `pairs` replays every certified local profile and reports the unresolved counts.
- `controls` reruns BFS, known expansions, the 144 plants and tampering. `audit` checks independent kernels and the remaining demand. `lean` uses Lean 4.36.0 with compiled mathlib. Set `LEAN_BIN` to the executable and `MATH_PACKAGES` to the directory containing the built mathlib package and dependencies if the local defaults differ. These paths are read-only.
- `archive` validates and moves any new records from `/tmp/astra_etg_two_vis` into `visualis/` and removes that spool. On hosts without the Visualis executable the launcher can run offline and emits no Visualis files.

Examples for external input and standalone proof replay follow. The checker binds the external tensor contents and cap, then derives the section from the encoded axis. Only a successful rank checker can print `VERIFIED rank >=`.

```bash
bash replay.sh tensors/D8x8x12-0.json 22 proofs/D8x8x12-0-tight.two
bash go "Check dense minimum independently" condition.py \
  tensors/D10x10x16-0.json 31 proofs/D10x10x16-0-cond.two
bash replay.sh archive
```

[inputs.py](inputs.py) uses `Random(17017 + 10*c + j).getrandbits(c)` once per row-major input pair, $j=0,1,2$. SS4 uses the upper-triangular row-major coordinates of two symmetric four-by-four matrices and all 16 outputs. Tensor files and controls are from the preceding ETG fixtures. The action proposals come from the earlier SS4 study. No prior proof is required for the new conclusions. [exact6.py](exact6.py) implements the adaptive parity search. [summary.py](summary.py) reads final proof bytes, so an earlier bounded search marked open in an exploratory log can coexist with a later certificate.

**Run environment.** Linux x86-64, Ryzen 9 7950X3D, Python 3.14.7, NumPy 2.5.2, GCC 15.2, 12 OpenMP workers in the native kernels. All 36 proof files replayed after a source-only rebuild. Timing entries are individual observations, excluding compiler time. Direct checks in [the CSV](BENCHMARKS.csv) took about 0.25 ms to 391 ms. The two MM signed sum proofs took 245 and 420 bytes with doubled maxima $-602112$ and $-277453209600$.

**Telemetry.** [116 Visualis experiment records](experiments.json) include 107 completed and 9 failed runs. All definitions and start/end records were layout-validated, archived in [visualis/](visualis/) and removed from the temporary spool. Central ingestion was not confirmed. The [static example](out/static.json) and [instrumentation comparison](out/overhead.json) are bundled. Four batches of 60 short replays with recording off, on, on, off took 85.1, 84.0, 84.3 and 84.1 ms excluding the final flush. This is a local overhead check only.

The initial Sudriter revision was `6f9ee12421feb5940c85b29f1c256bace8dad237`. Its head changed during the study to `8b51d7feea8b14131d98991fbd28e1d03d118ab5`, which I used for the wire comparison. Nodus was `2541d7c363b5608022743290662ab6a8241d5567`. Both repositories were read-only throughout my work. No commits or pushes. The experiment definitions identify the starting reference and scratch source hash.

## 10. Lean 4 status and proof plan

[Two.lean](Two.lean) compiled with warnings as errors. The [axiom log](out/Two.lean.log) for eight results lists only `propext`, `Classical.choice` and `Quot.sound` or subsets, with no `sorry`. It proves finite cancellation and anisotropic summation given the character expansion and sign pairing, the strict cut implication, the four-weight identity given the one-step partitions, the positive-kernel guard, outside incidence counting, the split average implication, the final middle-draw arithmetic and the finite syndrome implication. The combinatorial and matrix hypotheses in those statements are explicit.

**The whole checker has not been formalized.** The target is `verify T n bytes = true → ¬ HasExpansion T n` with padded expansions allowed. For conditional nodes the target instead quantifies over shortest models under the cap.

1. Define sections with `Matrix` and `ZMod 2`. Carry row combinations through elimination. Prove independent products for shortest models, the drop characterization and the block-rank completion formula by change of basis.
2. Represent supports by functions to `Fin n → ZMod 2`. Instantiate character expansion using fixed-cardinality subsets and translation by a differing coordinate. Prove (1), the complement construction, the Walsh recursion and the suffix maxima lemma.
3. Prove the bijection between idempotents and image bases with left inverses, and the complement symmetry. Use finite double counting to certify the sorted-prefix, equal-share and ten-split upper bounds. Reflect the enumeration with explicit work bounds.
4. Prove coverage under verified group actions, canonical private subsets, distinct-product degrees and the syndrome cube identity. Certify the integer profile comparison by deriving a contradiction for every actual case. Check each exception allowance in the induction on weight.
5. Connect a bounded decoder to external input equality and these finite rules. Reflect a simple specification with `Nat` and `Int`. A fast implementation needs a refinement proof or separately checkable enumeration traces. Native output alone cannot provide a Lean theorem.

## 11. SDT v2 proposal

**Use the existing AK interface where possible.** In the inspected `crates/sudriter-cert/src/codec.rs` and `anisotropic_krawtchouk.rs`, opcode **43** already handles cut parity and a sparse anisotropic dual with optional pencils. Its limits include axis dimension 12, cap 128, 131,072 witness bytes, 4,096 dual terms and 1,024 pencils, with checked signed 512-bit arithmetic. A single compatible score may use that route after matching coordinates. These output sections reach dimension 16 and the new proofs can use several independent parity scores. The bundled files have no claim of acceptance by the repository codec.

**Current research format.** Each `.two` is a canonical, whitespace-free ASCII JSON array `["TWO1",digest,cap,axis,kind,data]`, maximum 524,288 bytes. The external F2 tensor and cap are authoritative. The hex SHA-256 binds `b"sudriter-v2"`, three dimension bytes, little-endian `u64` cap and row-major little-endian `u32` masks. A decoder round trip checks the header and exact byte string. Score entries are bounded nonnegative integers below $2^{2048}$, with coefficient zero at degree zero. `AK`, `sums` and `tight` are rank rules. `minimum`, `patterns` and `multiplicity` have a separate conditional entry point. The rank checker refuses all three conditional kinds.

**Proposed binary extension, pending tag allocation.** Keep the SDT v2 input binding, checksummed zstd frame, SHA-256 trailer and existing limits of 16 MiB, depth 48 and 262,144 expanded objects. Use a fresh registered step tag for an unconditional elimination. Preserve opcode 43 semantics. Encode the oriented axis and a length-prefixed payload using the existing codec. The following payload fields are in order.

| Field | Encoding and validation |
|---|---|
| Prefix | ASCII `ET2`, version byte 1, mode byte, section budget byte in 1–16. Derive the echelon section deterministically. Reject unknown flags or trailing bytes. |
| Score vector | Degree fixed by the local length. Encode nonzero entries in strictly increasing degree order with a count byte, degree byte and a minimal unsigned integer. Use a bounded byte length and little-endian magnitude. Enforce the production arithmetic budget before evaluation. |
| Mode 0, parity cover | 1–128 scores, each 1–32 distinct increasing `u16` frequencies with one vector each. Recompute the entire coverage bitmap. A class-sum variant derives the ordered Walsh classes from the input. |
| Mode 1, tight exclusion | Root vector, then a short list of consecutive weight levels starting at the computed minimum rank. Each carries cutoff and residual vector. Recompute all ceilings with conservative slack credit, requiring a final strict contradiction. |
| Conditional subrecords | Encode a minimum score, or verified action generators and the two residual score menus, or a list of `(h,g,q,T,score)` with `u16` labels and byte sizes. The enclosing checker must prove the indicated hypotheses, exhaust all complementary branches and derive a root contradiction. A standalone subrecord cannot close a rank goal. |
| Resource checks | Charge every expanded object, bound projector and hit counts before use, check dimensions and shift widths, reject arithmetic overflow and incomplete enumeration. A 512-bit backend must reject oversized coefficients or intermediates, even when the research reader allows them. |

**Recommendation.** Prioritize an independent implementation of the projector rule and parity menus. The next frontier experiments should tie the remaining slack words to a common set of products. Repeating the same independent weight optimization on the output sections is blocked by the explicit signed witnesses in Section 3.
