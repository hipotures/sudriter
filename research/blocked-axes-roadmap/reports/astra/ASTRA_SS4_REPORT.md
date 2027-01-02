# ASTRA SS4 | Exact binary coding bounds

**NO-GO at cap 27. Cap 28 also stays open.** The prototype excludes cap 26 and verifies two distinct 32-term fixtures, giving **27 ≤ R ≤ 32** from the evidence here. No 31-term expansion was used. The four-family PSD calculation does not improve the SS4 lower bound.

There is a concrete reason to stop optimizing this relaxation. A binary **[27,16,5]** code survives the tensor rank histogram, the two-pass aggregate prices, the coordinate caps and the tested split and higher-order code conditions. Realizing that code would require a linear assignment of words to tensor contractions and one shared set of rank-one products. Neither has been established. **OPEN carries no SAT claim.**

**GO for two reusable components.** The exact checker rejects a spurious spectrum in the supplied notes and a tensor-derived coordinate inequality rejects a real code that passes the aggregate tests. Full-degree pricing also excludes cap 28 on all three dense 10×10×16 samples, where the degree-six search stopped at cap 27. I would keep these as research tools and defer an SS4-driven production opcode.

## Main results

Let $A_i$ count weight-$i$ activation words. Here $F=A_4,\ G=A_5,\ S=A_6,\ X=2F+G,\ Y=X+S$. Bounds were recomputed separately at each length. A positive signed margin excludes the cap. A tight six is a rank-six contraction whose activation word has weight six. Times are single wall-clock measurements in seconds, including parsing, tensor enumeration, projections, basis pricing and integer verification, excluding interpreter startup and telemetry.

| Cap | F ≤ | X ≤ | Y ≤ | Tight sixes ≤ | Degree-six margin | Replay | Four-family replay | Result |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 26 | 13 | 26 | 266 | 123 | +53,440 | 2.177 | 2.260 | **UNSAT** |
| 27 | 15 | 44 | 325 | 132 | −3,111,744 | 2.118 | 2.173 | **OPEN** |
| 28 | 56 | 152 | 436 | 141 | −122,513,152 | 2.207 | 2.188 | OPEN |
| 31 | 66 | 180 | 488 | 172 | −508,410,112 | 2.203 | 2.309 | OPEN |
| 32 | 67 | 182 | 501 | 184 | −3,082,351,872 | 2.196 | 2.253 | OPEN, two verified expansions |

The compact leaves are 755 bytes each. The four-family leaves have 10,379 / 11,179 / 12,011 / 14,699 / 15,659 bytes in table order. In these leaves the four extra test vectors have entries $1_{i=4}-1_{i=6}$, at block orders $k=1,2,1,2$ respectively, with a common radial scale of 4,096. At unit scale these directions lost the cap-26 proof. The scaled version tests the full dual machinery and retains the existing proof. The radial part supplies the separation. I did not optimize a continuous SDP over every matrix entry. Explicit primal codes certify feasibility of the stated relaxation at 27 and 28 independently of any optimization method.

The full-degree scalar replays at caps 26 / 27 / 28 took 2.160 / 2.136 / 2.116 s and used 915 / 923 / 931 bytes. Signed numerators were +1,470,194,680,733,012 / −8,671,966,704 / −1,095,571,656 with independently scaled prices. See `out/ss*.json`, `out/all*.json` and `out/four*.json` for exact numerators, bounds and raw sizes. Magnitudes across scalings are incomparable.

## Exact theorem and trust boundary

Let $T$ be any binary $a\times b\times m$ tensor concise in the chosen last mode, with contractions $M_h$. Suppose a decomposition into at most $n$ products exists. Discard zero terms and pad with zero coordinates. Then
$$
 c(h)_i=\langle h,z_i\rangle,\qquad
 M_h=\sum_{i:c(h)_i=1} x_i y_i^t,\qquad
 |c(h)|\ge\operatorname{rk}M_h .
$$
Thus $C=c(\mathbb F_2^m)$ has length $n$, size $M=2^m$ and dimension $m$. The codimension-$m$ code of `ds02.rap` is **the dual** $D=C^\perp$. In particular there is no minimum-distance-ten premise on the SS4 dual.

**Refutation rule.** From the tensor compute upper bounds on the weight counts and forbidden weight triples by the lemmas below. Form any integer radial certificate and any list of PSD block multipliers as specified below. Let $U$ be the resulting vector of integer upper prices for the nonnegative expression, with constant subtracted $b_*$. For the nonzero masks independently assign a weight $w_h\in[\operatorname{rk}M_h,n]$, subject to the proved aggregate caps. If
$$
 U_0+\max\sum_{h\ne0} U_{w_h}< b_*,
$$
then $R_{\mathbb F_2}(T)>n$. Indeed the weights of an actual expansion participate in this maximum and make the left side at least $b_*$. The assignment relaxation deliberately forgets linearity at this last maximization. The checker uses only necessary implications.

The verifier binds the tensor, cap and every scalar to the raw bytes. It ignores solver statuses, cached rank tables, numerical tolerances and claimed minima. Unsupported dimensions, nonconciseness, missing rank gaps, failed structure checks, invalid actions, nonexact divisions, bad pivots, malformed wire data and non-strict inequalities cannot certify UNSAT. The Python prototype handles $1\le a,b,m\le16,\ \max(6,m)\le n\le32$. Its optional pricing branch needs $a+b\le21,\ \min(a,b)\ge6$, all nonzero ranks at least four, no rank five, small closed support groups and bounded enumeration sizes. The underlying implications are dimension independent. Tensor dimensions, special masks and substitutions are never recognized by an SS4 branch.

### Tensor-derived weight and split constraints

The baseline arguments follow the local `research/ss4-rank27/README.md` and `crates/sudriter-cert/src/higher/`. The Python port discovers changes of basis from low-rank incidence, verifies invertibility and every transformed basis contraction, and checks transpose invariance before reusing a side. There are 12 verified substitutions and seven outer rank-six orbits. The rank census at 4 / 6 / 7 / 8 / 9 / 10 is 226 / 4,145 / 6,160 / 24,892 / 20,320 / 9,792.

1. For a rank-$k$ matrix represented in $w$ products, let the two span dimensions be $k+e_L,k+e_R$. Sylvester gives $e_L+e_R\le w-k$. A four is fully supported on both sides, a five on at least one. A weight-six word of rank four either has both excesses at most one or is fully supported on one side.
2. Group equal rank-four supports on one side, verify closure with zero, and let $D_0$ be the mask dimension. For a support $U$ let $t$ count real factors in it, $d$ be the dimension of masks confined to those positions, $J_d$ the least joint opposite dimension on a $d$-space, and $L$ the lower bound after projecting out $U$. Then $J_d\le t\le n-L-D_0+d$. Outside restrictions impose $D_0-d$ independent relations on the projected products. A basis of those products still represents the projected tensor.
3. For each quotient line $e$, the additional dimension $j_e$ confined to its preimage obeys $J_{d+j_e}+j_e\le n-E$, with $E$ a lower bound for all line extensions. The extra independent relations on opposite factors follow by projection onto that line. Outside images have disjoint position supports, so $\sum j_e\le D_0-d$. The number with excess at most one is $2^d(1+\sum_e(2^{j_e}-1))-1$. Two small integer knapsacks maximize this count and the fully supported count under $\sum_U t_U\le\mu n$, where $\mu$ is the maximum membership of a nonzero factor. If the two full bounds are $l,r$ and the two excess bounds are $u,v$, use $X\le l+r,\ Y\le\min(u+r,v+l)+T_6$, where $T_6$ counts tight rank-six words. This accounts for a four twice.
4. **Shortening improvement.** If the confined subcode uses $s$ positions, its nonzero words have total weight $2^{d-1}s$. For $s>4$ this caps its fours by $\lfloor(2^{d-1}-1)s/(s-4)\rfloor$, maximized at the smallest allowed $s$. When $F=0$ discard dimensions with $2^{d-1}(n-L-D_0+d)<5(2^d-1)$. Each used position sees $2^{d-1}$ words from that subcode. The zero subcode contributes zero. Thus per coordinate $p$,
$$
 2F_p+G_p\le \nu=\sum_{\rm sides}\mu\max_d 2^{d-1},
 \qquad 8F+5G\le n\nu.
$$
   At 27 this gives $\nu=8$, or 4 if $F=0$. The raw refutation uses the sum and the separate bound for $F=0$. The explicit-code screen tests each position. The shortened count lowers the cap-27 limit on $F$ from 22 to 15. Also $L_{444}=0$ when the direct support check succeeds. Two fours overlapping twice require two independent common factors on both sides.
5. For tight bases, write a rank-$k$ matrix as $YZ^t$ with independent columns. A possible pair is $(Ya,Zb)$ with $a^tb=1$. Mutual cross pairings vanish for distinct members of a shortest decomposition. For fixed product $p$, charge each compatible partner $q$ the floor of $2^{24}$ divided by the number of labels offering both. Minimize over compatible $(k-1)$-cliques per label. The affordable sorted prefix with budget $(n-1)2^{24}$ bounds labels through $p$. Reprice $p$ by this bound and repeat with $k$-cliques and budget $n2^{24}$. Unrefined products retain the raw incidence bound. Each actual position pays at most one budget unit per pass. Integer DFS only prunes on nonnegative sorted lower bounds.

For SS4 the regular profile is $J=(0,4,7,9,10)$, 15 groups and one singleton, $\mu=2,\ L=18,\ E=15$. For the projection at length 17, parity-check bins give $3(2A_3+A_4)\ge368$. Indeed with $q=2^{n-m}-1$ nonzero bins, apply $\binom{x}{2}\ge jx-\binom{j+1}2$ to pair counts, using $j-2$ in the $n$ distinct singleton bins and $j$ elsewhere. The singleton-bin population is $3A_3$ and pair collisions total $3A_4$. The singleton correction costs $2\cdot3A_3$, giving the factor of two. At $n=17,m=12,j=5$ the right side is $j\binom n2+(2j-1)n-q\binom{j+1}2=368$. Weight-three words are fully supported on both sides. Weight-four words of rank three are fully supported on at least one side. Each side allows 36 fully supported labels by the joint-dimension knapsack, using $J_d+L\le n$ and the basic projection bound. Pricing allows 39 tight words of rank four. Hence $3(36+36+39)=333<368$.

For the basic projection bound with minimum rank $d$, test increasing lengths from $m+d-1$. If $d\ge3$, puncturing $d-3$ positions requires $n-d+4\le 2^{n-d+3-m}$ by radius-one packing. For $d\ge2$, balancing $n$ nonzero parity columns among $q$ bins forces at least $h n-q\binom{h+1}2$ twos for $h=\lfloor n/q\rfloor$. This cannot exceed the number of rank-two masks. Twice the forced number of twos cannot exceed $n$ times the maximum number of rank-two masks offering any one product. These tests also bound the line projections.

The 40 cheapest projection labels cost 290,432,212 against 285,212,672. At 26 the 124 cheapest outer labels cost 439,285,854 against 436,207,616. At 27 the 133 cheapest cost 455,587,692 against 452,984,832.

### Triple and split systems

These conventions make the direction and normalization of the transforms explicit. Let $K_t(i;n)=[z^t](1+z)^{n-i}(1-z)^i$. For a coordinate set $P$ of size $s$, count splits $A_{ab}$ inside and outside $P$. The dual table is
$$
 B_{uv}=M^{-1}\sum_{a,b}A_{ab}K_u(a;s)K_v(b;n-s).
$$
The shortened code has enumerator $A_{0b}$. Its dual is the punctured dual, with counts $\sum_u B_{ub}/\sum_u B_{u0}$. This quotient removes the projection kernel. Check both orientations, powers of two, exact divisions, and the translated enumerator
$$
 \#\{c:|c+1_P|=w\}=|D|^{-1}\sum_{u,v}(-1)^u B_{uv}K_w(u+v;n).
$$
Retain individual supports. Averaging over all supports replaces the signed multiplier by a single Krawtchouk polynomial.

Let $L_{ij\ell}$ count **ordered** pairs $x,y\in C$ of weights $i,j$ and sum weight $\ell$. Linearity implies symmetry in all three indices. Set $t=(i+j-\ell)/2$. The unnormalized partial Fourier map $\mathcal P$ sends an entry to indices $(u+v,i,i+v-u)$ with coefficient $K_u(t;i)K_v(j-t;n-i)$, summed over sources. This transforms the second word and swaps the two. Character orthogonality gives $L^D=\mathcal P^2L/M^2$. The audit checks both directions, entry counts, orbit capacities and the support enumerator of ordered pairs over an alphabet of size four. Each independent binary plane contributes six bases at support $(i+j+\ell)/2$. Walsh convolution enumerates pairs on the smaller side. Its absolute product sum is bounded by the cube of that side's size by Parseval and the maximum Fourier coefficient. This fits signed 64 bits for size at most 65,536. Large polynomial and PSD operations use unbounded integers.

For subsets $X,Y$ with those three weights, let
$$
 R_{XY}=L_{ij\ell}/\left[\binom ni\binom it\binom{n-i}{j-t}\right],\qquad
 R^0_{XY}=A_\ell/\binom n\ell-R_{XY}.
$$
The first matrix averages $1_C1_C^t$ over coordinate permutations. The second averages the sum of the same outer products over the other cosets, without dividing by the coset count. This proves PSD, also for $R^\perp,R^{0,\perp}$ formed on $D$.

For each family $H$, weight layers $k\le i,j\le n-k$, form $\mathcal B_k(H)_{ij}=\sum_t\beta^t_{ijk}H_{ij}^{t}$, where $H_{ij}^{t}$ denotes its entry at intersection $t$, and
$$
 \beta^t_{ijk}=\sum_{u=\max(t,k)}^{\min(i,j)}
 (-1)^{u-t}\binom ut\binom{n-2k}{u-k}
 \binom{n-k-u}{i-u}\binom{n-k-u}{j-u}.
$$
A direct proof compresses $H$ to vectors on each layer with entries $\prod_{r=1}^k(1_{2r-1\in X}-1_{2r\in X})$. Count common $u$-subsets first. Signs cancel unless the subset fixes one member of each pair. Binomial inversion then gives $2^k\mathcal B_k$, enough for necessity. Scale by $n!$ to clear orbit denominators. In `partition.py` the two sets of coordinates have independent intersection parameters, product coefficients and scale $s!(n-s)!$.

### Exact dual verifier

1. **Bareiss.** Check symmetry. Start the divisor at 1. Reject a negative pivot. For a zero pivot require the entire remaining row to vanish, skip it and preserve the divisor. For a positive pivot $p=A_{hh}$, update each trailing upper entry to $(p A_{ij}-A_{hi}A_{hj})/\mathrm{prev}$ with exact remainder zero, then set the divisor to $p$. This is a positive multiple of a Schur complement. It handles singular blocks without an epsilon or square root.
2. **Radial term.** Extend the signed prices $b_i$ by zeros. Set $B_j'=\sum_i b_i K_i(j;n)$ and $G_{i\ell}=\sum_{j=1}^n B'_jK_j(i;n)K_j(\ell;n)$. Check $G\succeq0$ by Bareiss and, for every $d=|z|$, check
$$
 \sum_v G_{|v|,|v+z|}=2^n(2^n b_d-B'_0)
$$
   using $\binom dt\binom{n-d}u$ terms at indices $(t+u,d-t+u)$. Pairing $G$ with $\mathcal B_0(R+R^0)$ therefore gives $2^{n-m}\sum_i b_i A_i\ge B'_0$.
3. **Additional blocks.** Check each integer multiplier by Bareiss. Pair it with its $n!\mathcal B_k$, counting off-diagonals twice. Pull dual coefficients back by $(\mathcal P^t)^2$ and multiply primal coefficients by $M^2$. The sum has the form $\sum c_{ij\ell}L_{ij\ell}\ge0$. For an upper bound on six times this sum set $E_0=6c_{000}$ and, for possible positive weights,
$$
 E_i=6(c_{0ii}+c_{i0i}+c_{ii0})+
 (M-2)\max_{j,\ell>0}\sum_{\pi\in S_3}c_{\pi(i,j,\ell)}.
$$
   Use all six permutations with repetitions. Enforce the rank floor, triangle, parity, union size and any proved ban on 444. Use zero for an empty maximum. The bound follows from $\sum_{j,\ell>0}L_{ij\ell}=(M-2)A_i$. It loses pair information and can be loose.
4. **Combine.** With blocks set $f=6M^2 n!$, otherwise set $f=1,\ E=0$. For a positive integer scale $a_0$ use $U_i=a_0 f 2^{n-m}b_i+E_i,\ b_*=a_0f B'_0$. Use suffix maxima at each rank. In the enhanced case sweep integral $F,G$ under the caps and $F+G\le N_4$, where $N_i$ counts rank-$i$ masks. Allow $0\le S\le\min(N_4+N_6-F-G,Y_{\max}-2F-G)$. The objective is affine in $S$ so choose the better endpoint, placing the remaining low-rank masks at their best weight at least seven. Only a **strict** deficit certifies UNSAT. The split audits on explicit codes and the fixed-spectrum refutation below are separate from the raw leaf.

Discovery enumerates integer polynomials with three pairs of consecutive roots in `discover_w.py`. Optional full-degree search in `optimize.py` uses SciPy for suggestions, rounds to integers and raises $b_0$ to repair any negative nonconstant spectral coefficients. Neither floating-point discovery nor a PSD solver is required for replay.

**Worked certificate.** At 26 the seven prices are $(1254,446,234,101,47,15,5)$. The Gram matrix has rank 20 and maximum stored Bareiss entry size 752 bits. The tensor caps imply
$$
 47F+15G+5S=17F+10X+5Y\le1811,\qquad
 1024(1254+1811)=3{,}138{,}560<3{,}192{,}000.
$$
The corresponding cap-27 prices $(978,276,170,64,37,10,5)$ give an upper price of 6,303,744 against 3,192,000, so no contradiction.

## Why cap 27 survives

The following parity-check columns, encoded as 11-bit integers, make `split27.json` independently reproducible.

```text
1 2 4 8 16 32 64 128 256 512 1024 1626 1518 1699 471
1855 1173 425 47 617 754 286 572 2021 920 1458 381
```

The identity prefix gives check rank 11. Enumerating its kernel yields 65,536 words, minimum weight five, $X=10,\ Y=214$. Sorting the word weights and tensor ranks gives componentwise domination. A bijection meeting the scalar floors therefore exists. With no fours, the 10 fives are independent and can be split into two classes of at most two hits per position per class (mask 154 in the stored span order). Even imposing at most one common position for fives within a class as an additional diagnostic, `color27.json` survives with mask 23. This last test is outside the refutation rule.

| Code | $F,G,S$ | Max $2F_p+G_p$ / bound | Aggregate and local screen | Ordinary PSD blocks | Audit s | All pair/triple splits s | Selected 2-split PSD s, sizes 2 / 3 |
|---|---|---|---|---:|---:|---:|---:|
| code26 | 8,20,400 | 20 / 4 | fails both | 56 | 0.133 | 1.000 | — |
| robust27 | 4,17,129 | 10 / 8 | fails local only | 56 | 0.162 | 0.312 | 1.113 / 2.534 |
| split27 | 0,10,204 | 4 / 4 | passes | 56 | 0.181 | 1.110 | 1.293 / 2.796 |
| color27 | 0,7,223 | 3 / 4 | passes | 56 | 0.164 | 1.166 | 1.263 / 2.597 |
| code28 | 0,4,86 | 2 / 32 | passes | 60 | 0.168 | 0.357 | 1.546 / 3.258 |
| upper1 | 8,19,18 | — | actual expansion | 68 | 0.414 | — | — |
| upper2 | 8,18,18 | — | actual expansion | 68 | 0.390 | — | — |

The ordinary audit checks both spectra, biweights, cosets, selected shortenings and all four PSD families. For `split27` there are 2,780 primal and 1,918 dual occupied triple bins. The largest stored Bareiss entry after common-factor removal has 790 bits. `every_split.py` separately checks both split transforms, both shortening/puncturing directions and signed cosets on all 2,925 / 3,276 / 3,654 pair and triple supports at lengths 26 / 27 / 28 per code. The more expensive 2-split PSD tests use **one** support of each size cut from a minimum word per indicated code. At 27 these check 104 / 104 blocks of maximum order 78 / 100 and at 28 they check 112 / 104 blocks of maximum order 81 / 104. Regardless of sampling, a genuine code satisfies every valid code-only PSD and integrality condition.

**Correction to `ds02.rap`, “Exact Combinatorial Syndrome-Collision Identities and Multiplicity Buckets.”** Write $m_j(s)$ for the number of weight-$j$ errors with syndrome $s$. For distance at least four,
$$
 \sum_s\binom{m_2(s)}2=3A_4,\quad
 \sum_s m_2(s)m_3(s)=10A_5,\quad
 \sum_s\binom{m_3(s)}2=10A_6+3(n-4)A_4.
$$
Distinct triples can share one position outside the four-word they generate. This accounts for the second term. At distance five the sum for $10A_6$ must still include syndromes with a weight-two leader. In `split27` syndrome 1697 has pair (1,13) and triples (3,16,22), (7,15,21), using zero-based indices. Five such syndromes give **2,035** collisions confined to leader-three bins versus **2,040** overall. The leader-only equality would reject this real code. See `out/check_split27.json`.

**Positive separation on the notes' fixed spectrum.** At length 24 take $A_0,A_{10},A_{12},A_{14},A_{16}=1,136,12,72,35$, all other entries zero. The ordinary dual is nonnegative integral. `fixed_proof.py` uses 20 sorted positive triple variables, exactly 15 equality pivots from $\sum_\ell L_{ij\ell}=A_iA_j$ and vanishing split counts on absent dual shells. The nonnegative rows 33, 34, 134, 149, 294 with coefficients 14, 16, 1, 2, 2 reduce over rationals to the constant **−819,200**. Rows are zero-based, first the 20 variables, then the split transforms ordered by occupied positive $i$, even $u$, and $v$. This excludes that spectrum alone. Fixing the marginal counts is essential to those linear equalities.

**Next mathematical target.** For `split27` at least $204-132=72$ sixes must come from rank-four masks, and for `color27` at least 91. A stronger rule should link those sixes to actual rank-four supports, preserve addition of labels, and require the same left and right factors at shared positions. These code examples certify a limit of the aggregate relaxation. They do not prove that either assignment extends to SS4.

## Controls and replay measurements

Both supplied repository models `tests/ss4-model.json` and `tests/ss4-model-2.json` contain 32 products. `bench.py actual` reconstructs all 100 binary 16-bit cells for each and checks all 65,536 **labelled** contraction inequalities. The verifier stays OPEN at that SAT cap. There is no verified 31-term witness in this study.

| Family | Instances | Caps excluded | Caps open | Median replay ms |
|---|---:|---|---|---:|
| Dense 8×8×12, degree six | 3 | 19, 20 | 21, 22 | 1.309 |
| Same, full / full plus four blocks | 3 | 19, 20 | 21, 22 | 3.733 / 15.494 |
| Dense 10×10×16, degree six | 3 | 26, 27 | 28 | 20.654 |
| Same, full / full plus four blocks | 3 | 26–28 | — | 31.239 / 59.719 |
| Constant nonzero contraction rank 5, 5³ | 1 | 10, 11 | 12 | 0.457 |
| Constant nonzero contraction rank 6, 6³ | 1 | 12, 13 | 14 | 0.722 |
| Constant nonzero contraction rank 8, 8³ | 1 | 16–19 | 20 | 1.816 |

Dense seeds were 17137–17139 and 17177–17179. The three structured inputs use shift-and-reduce multiplication with polynomial bitmasks 37, 67, 285. All ranks were checked directly. Every member of a row gave the displayed results. All 74 non-SS raw leaves were replayed against the saved tensors. The per-instance times, coefficients, margins, sizes and ranks are in `out/{dense,fulldense,dense_four,constant}.json`. Timings are local single observations with in-process caches and carry no speedup claim.

- **0 false UNSAT in 160 planted tensors, 260 decisions.** Seeds 972214–972313 cycle through ten shape/cap combinations in `bench.py`, from 3×4×4 at 7 to 10×10×16 at 26, 27 and 28. Only concise draws were retained. All 100 passed scalar and four-block replay plus 3,800 primal/dual PSD checks. Total times were 0.782 / 2.046 / 4.750 s for scalar / extended / code audit. The largest signed margins were −440 and −3,491,160,192. An additional 60 cases at seeds 63782–63841 selected 7×9 or 8×8, last dimension 2–4, length 14–20, minimum rank at least four, no rank five and some rank six. Eleven contained rank four. All passed the enhanced branch with four blocks in 2.191 s total. `bundle_check.py` reconstructed the tensors from terms and recomputed every margin. A planted length is an upper bound.
- **1,003 / 1,003 malicious inputs rejected in 0.554 s.** This includes all 755 proper truncations, 200 changes to bound tensor bytes, header, cap, shape, action, trailing data and length errors, forged prices, zero scale, roles and orders, negative pivots, null couplings, indefinite Schur complements, late negative pivots in every family and rebinding the 26 price to 27 and 32. See `out/attacks.json`. The acceptance criterion is proof validity, so a different valid proof may pass.
- **Independent component comparisons.** Checked 625 small clique minima against exhaustive search, 120 PSD decisions against all principal minors, 72 direct pair tables, 40 Fourier adjoints, 40 four-trace bounds and 65,536 ranks against scalar elimination. An exploratory DFS used an unsafe price prune and estimated 121 tight sixes at 26. The corrected bound is 123. All reported proofs use the corrected implementation. Tests support the implementation and do not replace the theorem.

## Lean 4 proof plan

The target is `verify T n bytes = true → ¬ HasExpansion T n` with `HasExpansion` allowing padding. No Lean compilation or kernel proof is claimed.

1. Model contractions as matrices over `ZMod 2` on finite indices. Prove injectivity, the rank floor and Sylvester's bound. Reflect mask elimination by showing each XOR row step preserves the span.
2. Prove the support, shortening, projection and line lemmas on submodules. Reflect closed groups, joint dimensions, checked automorphisms, weighted cliques and knapsacks. The clique recursion must cover every feasible extension or prove a lower price for the omitted branch. Prove the two sorted-prefix bounds by double counting incidences with actual positions.
3. Prove the character sum over a subspace by pairing terms with a translating word. Group by weights for split and biweight transforms. Prove PSD of the four permutation sums over rationals, compress by the signed layer vectors and prove binomial inversion by finite double counting.
4. Implement `bareissOK` over `Int`. For soundness only, prove a successful step is a positive rational Schur scaling or a null direct summand. Prove nonnegative trace pairing by the resulting rational decomposition into positive multiples of outer products. Exact division failure can simply reject.
5. Verify the radial convolution and adjoint identities, the sixfold symmetry estimate, and domination by the integer sweep. Prove decoding binds the actual tensor and cap before evaluating. Reflect only the resulting finite checker. No assumptions about the search program, archived tables or feasibility of an LP are needed.

## Proposed SDT v2 wire format

The local codec has `SimultaneousLifts` at 37. Subject to checking allocation at merge time, use opcode **38**, followed by axis `u8` in 0–2 and the existing length-prefixed byte-list encoding. Rotate the chosen axis to last, preserving the other axes in order. Keep the existing SDT input binding, checksummed zstd frame, object limits and SHA-256 trailer. The files here are **raw research payloads** for the last axis. Production decoding has not been changed.

| Field in byte order | Encoding and checks |
|---|---|
| Magic and version | ASCII `AS4` and byte `01` |
| Binding | `a,b,m,n` as four bytes, then `a*b` row-major `u16` tensor masks, checked against input |
| Options | One flag byte, bit 0 geometry, bit 1 full degree, all higher bits zero |
| Actions | Count `u8` ≤ 16, zero without geometry. Each carries `a+b` nonzero in-range `u16` basis images, left then right |
| Prices | 7 or `n+1` signed `i64`, followed by a positive `i64` radial scale |
| PSD list | Count `u8` ≤ 16. Each has family `u8` in $R,R^0,R^\perp,R^{0,\perp}$ order from 0, order `k:u8` ≤ ⌊n/2⌋, then upper triangle row-major signed `i64` for side `n−2k+1` |

All fixed-width multibyte integers are little-endian. Require exact EOF and at most 262,144 payload bytes, checked allocation and arbitrary-precision arithmetic after decoding. A production verifier should also bound work spent on clique enumeration, failing closed on exhaustion. The prototype is a research verifier, without an adversarial CPU-time guarantee.

## Reproduction and provenance

The supplied `deep_research/ds02.rap` and its PDF table backup informed the coding systems. The Python verifier is self-contained with NumPy. The archive includes the supplied tensor as `input.json` and the two 32-term controls. Sudriter was inspected read-only, starting at `57f246e02efb6f9156c72f1dbb6b5856e348c488`. HEAD later read `1ea2d191926b0f4f9a1cf3230684cda687c08607`. There were no repository writes, commits or pushes by this task.

- Input SHA-256 is `5b31e9465666d7642de29f8845e6b742425d6d315877c4e617c1c9acecadf2d3`.
- `out/leaf26.raw` SHA-256 is `a40481a0b951f1c51cc7cffaa1f9dab49d68a4128b3023b073864f2423e6c4e0`.
- The environment used Python 3.14.7, NumPy 2.5.2 and optionally SciPy 1.17.1. From the extracted evidence directory, the following commands replay the main decisions and obstruction. The wrapper uses the local `~/.local/bin/visualis-protocol`. For a standalone decision without the wrapper, `replay.py` takes the same three arguments.

```bash
export VISUALIS_SPOOL=/tmp/astra_ss4_vis PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 TMPDIR="$PWD"
PY=/home/user/DEV/squares/packing/.venv/bin/python
for n in 26 27 28 31 32
do
  "$PY" run.py "SS4 scalar replay $n" replay.py input.json "$n" "out/leaf$n.raw"
  "$PY" run.py "SS4 four-family replay $n" replay.py input.json "$n" "out/four$n.raw"
done
"$PY" run.py "Verify cap-32 products" bench.py actual
"$PY" run.py "Verify code obstructions" obstruction.py
"$PY" run.py "Audit all small supports" every_split.py split27 color27 code28
"$PY" run.py "Audit selected partition blocks" partition.py split27 2 3
"$PY" run.py "Check fixed spectrum" fixed_proof.py
"$PY" run.py "Attack raw certificates" attacks.py
"$PY" run.py "Compare independent components" validate.py
"$PY" run.py "Replay controls and planted cases" bundle_check.py
```

`out/all26.raw` through `out/all28.raw` use the same replay entry point. `audit_codes.py` accepts the root code names without extensions. Audits that write `out/` replace their respective timing logs, so use a working copy to retain the original measurements. `stats.py` formats the archived numbers. `MANIFEST.sha256` covers the report, scripts, inputs, replay data and archived telemetry.

The isolated Visualis spool was protocol-checked and moved into `visualis/` before temporary-directory cleanup. It contains 90 completed runs, three failed exploratory attempts and one definition without measurements. The failed attempts concerned discovery bounds, an initial radial normalization and an unbounded search formulation. They were superseded. The archive preserves pending events and does not establish central ingestion.
