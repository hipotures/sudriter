# ASTRA Frontier | Exact binary tensor rank

**GO for MM(2,4,4). The rank over $\mathbb F_2$ is 26.** A moving pair of annihilating spaces turns the four surviving skew cases into the same contradiction. They require a space of coordinatewise products of dimension at most nine. Its tangent map forces dimension at least ten. The supplied 26 products reconstruct the tensor exactly.

**GO for excluding `split27` and `color27`. NO-GO for unrestricted SS4 at 27 with this test.** Shared factors force at least 187 of 204 sixes in the first code and 217 of 223 in the second to have rank four. Their quadratic spans alone exceed the tensor's allowance. Two other length-27 codes survive the test, even with partial common products on selected sixes. The prior SS4 interval $27\le R\le32$ stands.

Both rules apply to arbitrary binary tensors satisfying their checked premises. The proof of the first result is given below. Each decision rederives its finite premises from bits. Neither a search result nor a numerical tolerance enters a decision. Lean checked several substantive lemmas, input identities and all seven packed expansions. **There is no end-to-end Lean theorem for the lower bounds yet.** The mathematical arguments and correctness of the executable checks remain review obligations.

## 1. Results from a clean build

The table gives the strongest cap excluded by this run of the moving-space checker. Each next cap returned OPEN. An upper witness is a separate verified expansion. All times are elapsed, with the input and witness read afresh, median of seven checks. Discovery, compilation and interpreter startup are excluded.

| Tensor | Excluded cap | First open | Verified upper | Reason | Bytes | Replay |
|---|---:|---:|---:|---|---:|---:|
| MM244 | **25** | 26 | 26 | Both skew tests and moving equivalence | 216 | 0.732 ms |
| MM236 | 29 | 30 | 30 | Two displacements | 229 | 7.513 ms |
| MM235 | 24 | 25 | 25 | Two displacements | 217 | 1.823 ms |
| MM245 | 30 | 31 | — | Three displacements | 226 | 2.361 ms |
| MM333 | 17 | 18 | 23 | Quadratic curve | 244 | 1.169 ms |
| MM234 | 19 | 20 | 20 | Two displacements | 207 | 0.530 ms |

MM245 was generated in the same row-major convention as the rectangular fixtures. There was no specified cap for this case. I tested the transition at 30/31. The cube result here is weaker than the earlier independent bound 21. This checker gives no improvement on caps 21 or 22. The 23-term cube control stayed open.

The key files are `kernel.py`, `proofs/MM244-25.sdt`, `inputs/sudriter-MM244.json` and `inputs/rect.json`. The SS4 check uses `coupled.py`, `neighbor.cpp` and `proofs/codes-27.sdt`. `verified.json` records raw times, decisions and intermediate dimensions.

## 2. Moving skew theorem

Let $T:A\times B\to C$ be binary in any chosen order of the axes. Write $d=\dim\langle T(A,B)\rangle$. Use $K=\mathbb F_2(t)$ with ordinary formal derivative, denoted by a dot. The indeterminate is essential. There is no differentiation of identities known only at a particular finite-field element.

Supply polynomial columns $a_1,\ldots,a_n$ in $A_K$ and $b_1,\ldots,b_m$ in $B_K$, independent within each list, with $n,m\ge2$. Check both premises below.

* $T(a_i,b_j)=0$ identically for every pair.
* For every binary $0\ne y\in B$, the $T(a_i,y)$ are independent over $K$, or the entire transposed condition holds.

Define the tangent array
$$
D_{ij}=T(\dot a_i,b_j)=T(a_i,\dot b_j).
$$
The equality follows by differentiating zero in characteristic two. Let $D$ be a lower bound for the dimension spanned by these entries. Let $l$ bound the rank across $j$ of $\sum_i c_i D_{ij}$ for every $c\in K^n$. Use the analogous $l'$ on transposition. Always $l\le m$ and $l'\le n$ if using the trivial bounds.

**Finite rule.** For a proposed cap $r$ set $k=n-1$, $h=r-d-m$, $g=\max(0,D-l)$. Retain nonnegative integers satisfying
$$
\begin{aligned}
 k&\le q\le\min(km,h),\qquad \min(k,m)\le\rho\le\min(m,q),\\
 p&\le\min(kq,\tbinom{k}{2}m),\qquad g+p\le q+kh,\\
 p&\ge(k-1)\rho+\left\lceil (k-2)(q-\rho)/2\right\rceil\quad(k\ge2).
\end{aligned}
$$
For $k=2$ also require $p\le\min(m,2q)$ and $2p-q\ge\min(2,m-p)$. Repeat with $n,m$ exchanged and $l'$ replacing $l$. If either list is empty, the cap fails.

**New implication.** Suppose $n=m\ge4$, $\delta=m^2-D<m-3$, and every surviving tuple on both sides has $\rho<m$. Then a decomposition within the cap must have length
$$
\boxed{\quad s\ \ge\ d+\binom{m+1}{2}-\delta.\quad}
$$
A strict violation excludes the cap. No coordinate symmetry of the tensor or of a putative decomposition is assumed.

### 2.1 Evaluation spaces and the skew inequalities

Take an arbitrary decomposition of length $s\le r$. Let $\alpha,\beta$ evaluate its binary first and second forms, and let $W:K^s\to C_K$ have its output factors as columns. Write products of vectors coordinatewise, so $T(x,y)=W(\alpha(x)\beta(y))$. Let $U,V$ be the evaluations of the two supplied spaces, $H=\ker W$ and $E=\langle UV\rangle\subseteq H$. We have $\dim H\le s-d$.

The product of two nonzero inputs from the two spaces cannot vanish. For the forward freeness premise, a nonzero $K$-input on the second side has a nonzero binary component $y$ in an expansion in a binary basis of its finite coefficient span. The support of $\beta(y)$ lies in that of the original evaluation, since the forms are binary. A vanishing product would give $T(\sum c_i a_i,y)=0$ with $c\ne0$. The reverse premise works by exchanging sides. This proves injectivity on both spaces and the no-zero-divisor assertion. Retain the coordinates where both evaluation functionals are nonzero when reasoning about products. Omitted coordinates also contribute zero to products with a differentiated input. Keep $W,H$ on all $s$ positions.

Choose any $L\in U$ nonvanishing on the retained coordinates, possible over the infinite field $K$. Complete to a basis $L,u_1,\ldots,u_k$. Put $J=LV$ and $S_i=\operatorname{diag}(u_i/L)$, extending by zero on unused coordinates. Multiplication by $S_i$ sends $J$ into $H$. Let $F_i:J\to H/J$ be these maps modulo $J$. Then $q=\dim(E/J)$ is their combined image dimension, and $\rho$ is the maximum rank of a linear combination. The true dimension of $H/J$ is at most $h$. Replacing it by $h$ only relaxes the inequalities.

For any nonzero subspace $P\le J$, the span of $P,S_1P,\ldots,S_kP$ has dimension at least $\dim P+k$. Choose $v\in P$ with least possible last nonzero coordinate. The $k+1$ multiples of $v$ are independent by the product property. Their span meets $P$ only on $Kv$, by cancelling that last coordinate. This gives $q\ge k$. A nonzero $u\in U$ can be chosen to vanish on $\min(k,m)$ independent coordinate tests of $V$. Its product $uV$ has dimension $m$ and intersects $LV$ in dimension at most $m-\min(k,m)$. This gives the bound on $\rho$.

Let $p$ be the rank of the map from alternating arrays $v_{ij}\in J$ to $(\sum_j F_jv_{ij})_i$. In characteristic two these arrays are symmetric with zero diagonal. In particular $p$ is bounded by the domain dimension and by $kq$. The map $(H/J)^k\to C_K$ given by $(z_i)\mapsto\sum_i WS_i z_i$ is well defined and kills that image by commutation. Write $Z=\dot L$ in evaluations, and $v=\beta(b)$ for each supplied column. Then $\xi=L\dot v+Zv\in H$ and
$$
 W(u_i\dot v)=WS_i\xi+W\operatorname{diag}(Z/L)S_i(Lv).
$$
Modulo $W(ZV)$ the second part factors through $E/J$. The first part spans at most $kh-p$ dimensions. The $L$ row disappears, and the remaining tangent entries span at least $D-l$ modulo that row. In a basis change the ordinary bilinear transformation of the array is the only surviving part, since derivatives of the scalar coefficients multiply zero contractions. Thus $g+p\le q+kh$.

For the lower bound on $p$, first change displacement basis to attain rank $\rho$ in $F_1$. Alternating matrices transform by invertible congruence, preserving $p$. Order subsequent maps greedily by the largest new image dimension modulo the preceding images. The increments $z_i$ are nonincreasing with $z_1=\rho$ and sum $q$. The slots $(i,j)$, $j>i$, add at least $(k-i)z_i$ dimensions at step $i$, as seen in the distinct outputs $j$ modulo earlier images. Pairing the decreasing increments for $i\ge2$ with decreasing weights gives at least $(k-2)(q-\rho)/2$ beyond the first step.

For $k=2$, $N=\ker F_1\cap\ker F_2$ has dimension $m-p$. The map $v\mapsto(S_2v,S_1v)$ on $N$ lands in the horizontal kernel, where $N^2$ has codimension $2p-q$. Its preimage has codimension at most that much in $N$. If nonzero, its growth by the two multipliers stays inside $N$ and costs at least two dimensions. This proves the last filter.

### 2.2 From reciprocal bases to one projective equivalence

Assume the new implication's hypotheses. Work on the active positions from now on. In the gluing proof $h,g$ will denote vectors, independent of the earlier integer parameters. For every $L$ nonvanishing on the active positions and every $u\ne0$ in $U$, $\dim(LV+uV)<2m$. Consequently
$$
uV\cap gV\ne0 \quad (u,g\ne0).
$$
For arbitrary $g$, this follows by polynomial continuation of the maximal minors from the complement of finitely many hyperplanes. The same holds in reverse. Every $m$-position basis for $V$ is a basis for $U$, since otherwise a multiplier vanishing there would yield rank $m$ modulo $LV$. Conversely use the reverse test. In particular independent coordinate subsets coincide by extension to bases.

Pick $h\in U$ dual to one member of a common coordinate basis. It vanishes on the other $m-1$ members. Let $v_h\in V$ be its corresponding dual vector. For $g$ nonzero at those $m-1$ positions, any nonzero element of $hV\cap gV$ must be a multiple of $g v_h$. Varying $g$ gives
$$
 hV=Uv_h,\qquad h P_h(g)=g v_h
$$
for a unique linear isomorphism $P_h:U\to V$. Here injectivity on either side gives dimension $m$. The zero sets of $h$ and $v_h$ agree, as seen by evaluating this equality of spaces at each active coordinate. Thus $P_h$ matches the evaluation functionals projectively on the support of $h$.

**The missing positions.** Take any active position $b$ with $h_b=0$. Choose a common basis with $b$ among $m-1$ independent zeros of $h$ by basis extension within that hyperplane. This does not change $P_h$ except possibly by scalar. Let $k_0\in U,v_k\in V$ be dual to $b$ there. We also have $k_0 V=Uv_k$.

For generic $g$ the intersection $hV\cap gV$ is a line, so
$$
 k_0P_h(g)\in hV+gV.
$$
Indeed, the matrix $[(h+\epsilon k_0)V,\ gV]$ has dependent columns identically and rank $2m-1$ at zero. Fix a nonzero minor of order $2m-1$, normalize the remaining kernel coordinate to one and solve by that minor. This gives a kernel vector regular at zero, proportional there to $(P_h(g),v_h)$. Its linear coefficient proves the inclusion. All calculations here can be made with minors and the coefficient of $\epsilon$.

In the $gV$ term, evaluation at the $m-1$ basis zeros forces the $V$ vector to equal $(P_h(g))_b v_k/g_b$ modulo $Kv_h$. Since $g v_h\in hV$, clearing denominators gives the polynomial identity
$$
 g_b\, [k_0P_h(g)]=(P_h(g))_b\, [g v_k]\quad\bmod hV
$$
for **all** $g$. If the two linear forms $g_b$ and $(P_h(g))_b$ are not proportional, then $g v_k\in hV$ throughout $\ker(g\mapsto g_b)$. First take the points where the second form is nonzero, then use linearity. Therefore
$$
 \dim(hV+k_0 V)=m+1.
$$
The sum is at most this large because $k_0V=Uv_k$. The product $k_0v_k$ is nonzero at $b$, giving equality.

### 2.3 The exceptional pencil cannot cause a mismatch

Write $\Omega$ for positions where $(h_i,(k_0)_i)\ne(0,0)$ and $N$ for the number of distinct projective ratios $[h_i:(k_0)_i]$ on $\Omega$. Under the last dimension equality the relation space
$$
 \mathcal R=\{(a,b')\in V^2: h a+k_0 b'=0\}
$$
has dimension $m-1$. For any $[x:y]$, the map $(a,b')\mapsto xa+yb'$ on $\mathcal R$ is injective. Otherwise there is a nonzero relation with proportional components, contrary to absence of zero divisors for $UV$.

Take a basis of $\mathcal R$ and form the $(m-1)\times m$ matrix of these images in a basis of $V$. Its maximal minors form a nonzero vector of homogeneous polynomials of degree $m-1$ representing the annihilating functional. At each position in $\Omega$ the $V$ evaluation is precisely that projective point at the indicated ratio. Any $m$ distinct ratios give independent functionals. Otherwise a nonzero linear combination of the minor polynomials vanishes at $m$ distinct projective arguments, hence identically. That would annihilate every evaluation on $\Omega$, impossible because multiplication by $h$ on $V$ is injective.

There must be enough distinct ratios. Stack the columns for
$$
 hV,\quad k_0V,\quad h\dot V,\quad k_0\dot V
$$
where dots differentiate a chosen basis. The rank is at least $(m+1)+(2m-\delta)$. The first two blocks lie in $H$ when padded by zeros. The images of the last two under $W$ have rank at least $2m-\delta$ by restricting the tangent map to two independent rows. Within one ratio class both the pair and the $V$ evaluation row are scalar multiples of fixed rows. Differentiating the latter adds just one more row direction. Explicitly, with pair $c_i p$ and evaluation $d_i f$, the combined row is
$$
 c_i d_i(p\otimes f,\ p\otimes\dot f)+c_i\dot d_i(0,\ p\otimes f).
$$
All rows outside $\Omega$ vanish. Thus
$$
 2N\ge3m+1-\delta>2m+4.
$$

At least $m+1$ directions remain after removing $[1:0]$ and $[0:1]$. On this overlap $P_h$ and $P_{k_0}$ match the same functionals projectively. Choose $m+1$ of their $V$ functionals. The first $m$ form a basis, and the last has every coefficient nonzero in it. The comparison on duals is diagonal in this basis and the last point forces it to be scalar. Hence $P_h$ agrees projectively with $P_{k_0}$ even at $b$, contradicting the assumed mismatch.

This proves that **one** $K$-linear isomorphism $P$ matches all positions. There is a coordinatewise nonzero vector $\lambda$ on active positions with $P(u)=\lambda u$ there. All subsequent uses of this equality are on the active positions.

### 2.4 Differentiation gives the extra dimension

Choose a basis $u_i$ of $U$, put $v_i=P(u_i)$ and set $\ell=\dot\lambda/\lambda$ on the active positions. On products, $W$ can be restricted to those positions. Then
$$
 W(\ell u_i v_j)=W(u_i\dot v_j)+W(\dot u_jv_i)=D_{ij}+D_{ji}
$$
in the new bases. This map on $E$ has rank at least $\binom m2-\delta$, since the symmetric off-diagonal tensors are independent before applying the tangent array. Its kernel contains the $m$ independent vectors $\lambda u_i^2$, by characteristic two. Their independence can be seen by choosing the $u_i$ dual to an evaluation basis. Hence
$$
 s-d\ \ge\ \dim E\ \ge\ m+\binom m2-\delta.
$$
This proves the implication. It uses no assumption about a decomposition's pattern of repeated terms.

### 2.5 Specialization and boundary check

Orient the supplied MM244 input by `[0,2,1]`. Its contraction in these coordinates is $(x_0,x_1),(y_0,y_1)\mapsto x_0\otimes y_0+x_1\otimes y_1$. Take
$$
 a_i=(e_i,t e_i),\qquad b_j=(t e_j,e_j).
$$
The mixed contractions vanish and $D_{ij}=e_i\otimes e_j$. Freeness follows immediately for any nonzero binary pair $y$ because $y_0+t y_1\ne0$. Thus $n=m=4,\ d=D=16,\ \delta=0,\ g=12$. At cap 25, $h\le5$. The inequalities $2p\ge3\rho+q$ and $12+p\le q+3h$ leave precisely
$$
 h=5,\quad \rho=3,\quad (q,p)\in\{(3,6),(4,7),(5,7),(5,8)\}
$$
in both orders. The exceptional pencil would require $2N\ge5+8=13$, enough for five overlap points. The resulting equivalence gives $\dim E\ge10>25-16$. This excludes **all** lengths through 25. Direct expansion of `rect.json` gives the matching upper bound.

As a check on the logical boundary, `boundary.py` uses polynomial elimination on those 26 actual terms. It gets $\dim E=10$. The evaluation ranks on zero-based positions `[0,1,2,4]` are $(4,3)$, and on `[0,1,4,17]` they are $(3,4)$. Neither direction of basis reciprocity can be imposed unconditionally at 26.

### 2.6 Replay algorithm

`kernel.py` checks the ordered axes, polynomial lengths, coefficient ranges and constant-column ranks. It convolves coefficients to verify all zero products. For each nonzero binary input it suffices to find independence on specialization at zero, at one, or in the common leading block. A successful minor certifies generic independence. Failure gives no proof. Only one side needs to pass on **every** input.

The checker takes $D$ at $t=0$. To bound $l$, concatenate all coefficient vectors of $D_{ij}$ over $i$ and powers of $t$ for each $j$ and take binary column rank. Every constant relation survives arbitrary row combination over $K$. Transpose for $l'$. The checker enumerates the integer filters, then tests the strict moving bound. These steps require XOR, exact binary ranks and small integers. `audit.py` independently reconstructs the polynomial tangent entries and computes their rational-function rank. It agrees with $D$ in all six rows of the table.

## 3. SS4 at 27 — a conditional obstruction using shared factors

Let the chosen contraction axis be concise with dimension $c$, all nonzero ranks at least four and no rank five. Let $M_h$ be the contraction at label $h$. A length-$s$ expansion gives a linear injection into binary words, with
$$
 w_h=(\langle h,z_i\rangle)_i,\qquad M_h=\sum_{i\in w_h}x_i y_i^t.
$$
Use zero padding if necessary. Supports of words are identified with subsets of positions.

**Theorem.** For a weight-six word $w$, let $b(w)$ be the dimension modulo $w$ of the span of $w$ and all weight-six words meeting it in exactly three positions. Compute a tensor constant $b_*$ as follows.

1. For each rank-six label $h$, fix a rank factorization $M_h=L R^t$ with six independent columns on both sides.
2. Enumerate unordered bases of $\mathbb F_2^6$. Any shortest expression for $M_h$ has left factors $L$ times one such basis and right factors $R$ times its dual, up to simultaneous reordering. This follows by left and right inversion of the rank factorization.
3. For each of the ten unordered splits of a basis into triples, let $P$ project onto the first triple's span along the other. The actual three products in that half sum to $A=L P R^t$. Form
$$
 Y_P=\{g\ne0,h:\ \operatorname{rk}M_g,\operatorname{rk}M_{h+g}\le6,\
                  \operatorname{rk}(M_g+A)\le3\}.
$$
4. Take the rank of the **union** of these ten sets together with $h$, minus one. Maximize over bases and labels to obtain $b_*$. With no rank-six labels take $-1$.

A six is tight when its contraction has rank six. If $w=w_h$ is tight then $b(w)\le b_*$. Indeed every neighbor uses three of **these same products**. Removing them leaves three terms. Its sum with $w$ is another six. Choosing the opposite half just changes $g$ by $h$ modulo the anchor. All ten splits must come from the same basis. Taking the rank of their union preserves a consequence of label addition even though some individual candidates may be mutually incompatible.

It follows that each six with $b(w)>b_*$ has rank four. So do all words of weights four and five. Let $J$ be this forced set. A second necessary condition is
$$
 \dim\langle w w^t : w\in J\rangle\le
 \dim\langle h h^t : \operatorname{rk}M_h=4\rangle.
$$
An injective linear map induces an injective map on these matrices by congruence, using a left inverse. Generator coefficients or actual words give the same answer. This is a test of the actual tensor label set, invariant under an unknown linear assignment. It involves no distance-distribution optimization.

### 3.1 Exact finite calculation

Reconstruct all 65,536 contractions. The nonzero counts at ranks 4, 6, 7, 8, 9, 10 are 226, 4,145, 6,160, 24,892, 20,320, 9,792. Twelve substitutions from `inputs/gens.json` are checked for invertibility and on every basis contraction, including the induced map on labels. Their orbits cover all rank-six labels. They act on the tensor, without any symmetry premise on the expansion.

For each representative there are 1,395 three-spaces, 357,120 unordered complementary pairs and 27,998,208 unordered bases. `neighbor.cpp` enumerates every increasing independent six-tuple and looks up its ten projector lists. A projection is live if its list is nonempty.

| Label | Orbit | Live projections | Maximum dimension modulo anchor |
|---:|---:|---:|---:|
| 18 | 1,680 | 12,882 | 7 |
| 20 | 1,260 | 11,896 | 6 |
| 33 | 560 | 14,460 | 7 |
| 72 | 210 | 10,500 | 3 |
| 1057 | 120 | 7,584 | **8** |
| 4680 | 210 | 0 | 0 |
| 5160 | 105 | 4,304 | 4 |

For a candidate $g$ of rank six, a valid rank-three half must have both its supports inside those of $M_g$, by equality in the rank sum. The fast check uses this filter. A second replay removed the filter and computed every residual rank. All orbit summaries, incidence totals, maxima and code decisions matched. The tensor's quadratic limit is **101**.

| Actual code | Fours / fives / sixes | Sixes forced to rank four | Quadratic rank of those sixes | With fours and fives | Decision |
|---|---:|---:|---:|---:|---|
| `split27` | 0 / 10 / 204 | **187** | **118** | 128 | Excluded |
| `color27` | 0 / 7 / 223 | **217** | **120** | 127 | Excluded |
| `partial14174` | 6 / 7 / 136 | 0 | 0 | 13 | Open |
| `partial350` | 6 / 6 / 137 | 0 | 0 | 12 | Open |
| First 32-term model | 8 / 19 / 18 | 0 | 0 | 27 | Open |
| Second 32-term model | 8 / 18 / 18 | 0 | 0 | 26 | Open |

The old requirement of at least $204-132=72$ applies to `split27`. The 187 now follow without using the previous two-pass bound. The two exclusions hold for any relabeling of positions and any generator basis. `audit.py` checks the supplied parity columns, all contraction ranks by a second elimination, and the quadratic dimensions directly in the 27 word positions.

### 3.2 A concrete limit of the rule

The last two length-27 codes are genuine binary $[27,16,4]$ codes. The maximum position counts $2F_i+G_i$ are 8 and 6. Both pass sorted rank domination. Even imposing the prior ceiling of 132 tight sixes as a separate stress test requires only four or five sixes to be assigned rank four in these examples.

`partial14174.json` and `partial350.json` each supply an invertible linear assignment from code coefficients to labels. All fours, all fives and the selected four or five sixes map to actual rank-four masks. On those selected sixes the files also give single common pairs $(x_i,y_i)$ at every used position, obtained by matching supports in a supplied upper witness. `partial_check.py` checks the product identities on their full spans. The first uses 18 positions with six shared, the second 20 with eight shared.

**Exact scope of the no-go.** The new neighborhood and quadratic inequalities, even together with those partial requirements, admit these examples. They cannot by themselves prove the unrestricted lower bound 28. The partial assignments fail 1,390 and 1,278 individual rank floors respectively when extended to all words. They supply no 27-term expansion. Product equations for the remaining labels were never imposed in the partial relaxation. There is no exhaustive cover of length-27 codes. The next constraint suggested by the failures is to impose the rank floors simultaneously on the sums of the assigned low words. In each example these words already span 16 dimensions, so fixing their images determines all the other ranks.

## 4. Verification record

Clean replay on the AMD Ryzen 9 7950X3D took **1.919 s** including seven repetitions at each of the twelve rectangular/cube decision points. The four length-27 code checks shared a new tensor census and took 0.841 s together. A fresh census and the two 32-term code checks took 0.792 s. All seven upper reconstructions and the moving-rule checks at their applicable upper lengths took 13.1 ms together. A separate unfiltered SS4 pass took 2.808 s. An isolated source-only rebuild reproduced every non-timing field in `verified.json`. The two SS4 paths use the same basis enumerator. Their agreement tests the support pruning specifically.

**Zero false exclusions in 196 planted controls** with seed 830673 per suite. Each expansion was reconstructed twice, including a direct coefficient loop. Supplied length is an upper bound.

* 64 random matched-block tensors with additional arbitrary first-axis slices and random basis changes had admissible polynomial witnesses. Their supplied lengths all stayed open.
* 16 random invertible changes of basis of the tight rectangular witness all excluded 25 and kept 26 open.
* 64 further unconstrained random expansions in dimensions 2 through 6 passed flattening and discovery. No admissible curve was found for these, so they exercise abstention.
* 52 independent randomized positive trials with actual shared triples exercised the conditional rule. In 39 the two neighbors had rank four, in 13 they had rank six. The bound was one modulo the anchor and no code was excluded.

On 12 independent dense arrays, three each at $4\times4\times8$, $8\times8\times16$, $9\times9\times9$ and $10\times10\times16$, the grid proposer found no verified moving curve. Six met the conditional census prerequisites and gave $b_*=0$. None supplied a candidate code for exclusion. No generic dense improvement is claimed. See `plants.json`, `plantsB.json` and `dense.json`.

**431/431 negative tests rejected** in 1.793 s. These include all 128 single coefficient-bit edits to the MM244 curves, one bit in each of 128 tensor words with a fresh binding, a rebound certificate at 26, malformed and duplicate keys, type substitutions, absent freeness, bad scope, changed code basis, singular and invertible-but-invalid substitutions, inadequate orbit coverage within the budget, incomplete partial assignments, and damaged upper models. See `attacks.py` and `attacks.json`. These tests complement the soundness argument. They cannot establish it by sampling.

## 5. Lean 4 status and proof plan

`Gluing.lean` proves the hyperplane implication after clearing denominators, the scalar comparison on a projective frame and the passage to coordinate scaling. `Tangent.lean` proves linear independence of the upper-triangular products over a field given the coordinate scaling, derivative identity, normalized evaluation pivots and linear tests extracting the individual tangent coordinates. Those tests exist in the full-rank case by extending an independent family to a basis. Off-diagonal dual tests use the logarithmic derivative, and diagonal tests read the normalized pivots.

`Fixtures.lean` checks the seven expansions, four exact affine block tables, the surviving tuples and conditional arithmetic using `decide +kernel` or `omega`. Lean 4.36.0 checked all three files in 2.32 s with warnings treated as errors. `#print axioms` reports at most `propext`, `Classical.choice` and `Quot.sound`. There is no added axiom, `sorry` or native decision shortcut.

A full kernel proof still requires four steps.

1. Interpret packed coefficients and rank witnesses over `ZMod 2`. Use `RatFunc (ZMod 2)` for scalar extension, with the derivation induced by polynomial differentiation. Prove the generic minor test by evaluation and the leading-coefficient test by the determinant expansion.
2. Model the evaluation maps on `Fin s → K` and use finite-dimensional quotients for $H/J$. Formalize the alternating array map, its congruence, the rank bounds and the no-zero-divisor support argument. Relate the two integer lists to any hypothetical expansion.
3. Prove the rank-$2m-1$ perturbation by cofactors in $K[\epsilon]$. Connect its coefficient to `hyperplane_loss`. For the exceptional pencil use homogeneous minors and the univariate root bound with the point at infinity separated. Finish the overlap argument with `frame_scalar`, then use `tangent_independence` and rank-nullity for the full-rank target.
4. For SS4, prove the dual-basis description of a shortest decomposition. Enumerate independent tuples by increasing binary labels and prove that each complementary triple pair appears once up to order. Prove the residual test, the induced action on labels and injectivity of $H\mapsto P H P^t$ for injective $P$. The conclusion must retain the specified-code hypothesis.

## 6. SDT v2 proposal

Use the existing checksummed zstd envelope, skippable transport digest, depth and object limits. Keep the narrow binding `SHA256("sudriter-v2" || dims_u8[3] || cap_u64le || words_u32le)` from `crates/sudriter-cert/src/codec.rs`. Allocate new names in the outer reason registry. No opcode number is assumed here. The standalone `.sdt` files in this directory use canonical JSON research frames with that binding. Production integration would require the compressed stream format.

| Proposed reason | Payload after an explicit schema version | Valid conclusion |
|---|---|---|
| `MovingSkew` | Axis permutation, $n,m$, two polynomial lengths, coefficient masks in increasing power order, one vector at a time | Unrestricted exclusion on a strict bound |
| `ConditionalNeighbors` | Length, ordered generator rows for each externally specified activation code and a list of pairs of invertible factor maps | Exclusion of only the named code branches |

Use minimal unsigned varints for counts and masks, bounded before allocation. The prototype restricts both moving input axes to 16, output to 32, polynomial lengths to 2–9, columns per list to 2–16. The conditional checker limits all tensor axes to 16, code length to 64, generator pairs to 24, representatives to 16 and sixes per code to 2,048. Recompute the rank census, coverage, residuals, dimensions and inequalities. No serialized score or orbit claim is authoritative. Reject trailing bytes, unknown fields, wrong scopes or invalid premises. Exhaustion, missing coverage or checker failure must never yield a refutation. Only a separate verified exhaustive cover may convert conditional exclusions to a global one.

## 7. Replay and provenance

Run in a working copy of the evidence directory. `core` rebuilds the C++ checker. The other modes reuse it. They refresh logs in that directory. The supplied wrapper uses the installed Visualis validator and the isolated spool. `PY` can override the interpreter, and `MATH_PACKAGES` can locate the existing read-only Mathlib package tree. This run used Python 3.14.7, NumPy 2.5.2, GCC 15.2 with C++20 and eight OpenMP threads.

```bash
bash recheck.sh core
bash recheck.sh audit
bash recheck.sh plants
bash recheck.sh attacks
bash recheck.sh lean
```

For the primary decision alone, `kernel.replay(raw_tensor_bytes, 25, raw_frame_bytes)` is standard-library only. The caller supplies the tensor and cap independently. `scout.py` proposes witnesses. No discovery, prior executable, optimizer, SAT solver, downloaded lower bound or repository build is needed for either decision.

The starting points were Section 4 of `astra_mm333/ASTRA_MM333_REPORT.md` with `skew.py` and `frontier.py`, and the cap-27 discussion in `astra_ss4/ASTRA_SS4_REPORT.md`. Here the parameter is a formal variable, and the proof adds the projective matching and tangent arguments. The SS4 check starts from the original tensor and code generators. It does not rerun aggregate coding or PSD relaxations. The old ceiling 132 is used only to size the optional partial examples.

* MM244 tensor SHA-256 `595de64d568f458392fb05ba6238245d52576edabbc1b4a3d7dced7a9adea1ae`
* Primary proof SHA-256 `f1bf3a2edb2748f969fce751bbef5c857b4ee2a74a816b337b1af310aac9d0a4`
* SS4 tensor SHA-256 `5b31e9465666d7642de29f8845e6b742425d6d315877c4e617c1c9acecadf2d3`

The local Sudriter checkout read `e6bceb51` at the start and `6b99e5fa` later. I made no edits, builds, commits or pushes in either repository. The evidence includes copies of the input bits, `rect.json`, `controls.json` and both `tests/ss4-model*.json` files.

Visualis used `/tmp/astra_frontier_vis`. The 54 validated local definitions and 108 measurements are archived in `visualis/`, with an index in `experiments.json`. Central ingestion is unconfirmed because the configured collector uses another spool. The archive retains one failed exploratory summary caused by reading a single-row table as a scalar. The other 53 runs completed, including the corrected summary and both clean verification paths. The spool was moved intact and no matching temporary directory remains.

**Recommendation.** Review the moving equivalence proof first, especially the perturbation and exceptional pencil in Sections 2.2–2.3. Keep the SS4 result as a conditional branch test until there is a complete cover or a code-independent implication.

