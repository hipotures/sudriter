# ASTRA Moving Gen | Rectangular gluing, jets and output tests over $\mathbb F_2$

**GO for a universal proof rule.** The checker excludes length **31 on MM245**, **25 on MM334**, **30 on MM344** and **35 on MM444**. It also recovers **exact ranks 35, 40 and 45 on MM237, MM238 and MM239**. The argument for these last three uses binary coefficients in an essential way. All lower decisions take the original tensor and cap independently and recompute the finite premises.

**NO-GO for declaring MM245 exact or improving the best MM333 result with this method.** The MM245 interval here is **32–33**. Mixed jets improve individual charts, but this checker reaches only 20 on MM333. Section 1 separates local, external and newly replayed results.

**Main theorem in one case.** For any binary tensor of output span $d$, four moving left vectors, $m\ge4$ moving right vectors, identically zero pairings and one full ordinary derivative of rank $4m$ imply rank **at least $d+2m+2$**. Rectangular gluing and the residual three-map argument give this even without output transfers. The block consequences include $R(2,4,M)\ge6M+2$, $R(3,3,M)\ge6M+2$ for $M\ge4$, and $R(n,n,n)\ge2n^2+n$ for $n\ge4$.

**Status.** These are mathematical proofs with executable certificate checks. Lean checked numerical implications, two algebraic reductions and 28 packed upper expansions. The general lower-bound theorem, finite arithmetic implementation and decoder still require an end-to-end formal bridge. I recommend independent review of Sections 4, 5 and 7 before promoting this to a trusted opcode.

## 1. Decisions and comparison

`MMabc` denotes multiplication with parameters $a,b,c$, in any axis order. The table shows lower bounds. A bound $b$ means that the checker excluded every length through $b-1$ and returned OPEN at $b$ for the supplied certificate. Upper lengths are actual checked expansions, sometimes deliberately simple ones. The first column of numbers uses just the skew inequalities on the listed chart, including simultaneous lifts. Geometry adds the conductor and pencil arguments. Final adds transfers and projected children. Bytes and times are for the excluded cap.

| Tensor | Skew | Geometry | Final | Upper | Bytes | Replay ms |
|---|---:|---:|---:|---:|---:|---:|
| MM245 | 31 | 32 | **32** | 33 | 304 | 0.234 |
| MM255 | 37 | 38 | **38** | 40 | 319 | 0.290 |
| MM334 | 25 | 25 | **26** | 29 | 544 | 0.692 |
| MM344 | 30 | 31 | **31** | 38 | 394 | 0.349 |
| MM444 | 34 | 35 | **36** | 47 and 49 | 713 | 2.733 |
| MM333 | 19 | 19 | **20** | 23 | 511 | 0.554 |
| MM237 | 34 | 34 | **35** | 35 | 314 | 0.234 |
| MM238 | 39 | 39 | **40** | 40 | 328 | 0.266 |
| MM239 | 44 | 44 | **45** | 45 | 343 | 0.295 |
| MM244 | 25 | 26 | **26** | 26 | 294 | 0.195 |
| MM246 | 37 | 38 | **38** | 40 | 316 | 0.273 |
| MM247 | 43 | 44 | **44** | 46 | 328 | 0.311 |
| MM248 | 49 | 50 | **50** | 52 | 342 | 0.349 |
| MM335 | 31 | 31 | **32** | 36 | 581 | 0.823 |
| MM345 | 37 | 38 | **38** | 47 | 421 | 0.416 |
| MM355 | 43 | 44 | **44** | 58 | 452 | 0.521 |
| MM445 | 42 | 43 | **44** | 63 | 774 | 3.326 |
| MM455 | 48 | 49 | **50** | 76 | 950 | 15.666 |
| MM555 | 53 | 54 | **55** | 96 | 1,194 | 23.407 |

The other six paired checks recover 7, 11, 15, 20, 25 and 30 exactly for MM222, MM223 and MM233–236. The two SS4 length-32 models expand correctly. Discovery abstains on SS4. No SS4 lower bound follows here.

* The starting `astra_frontier/ASTRA_FRONTIER_REPORT.md` gave 31 for MM245 and 26 for MM244. Sudriter's `research/general-reducers/general-reducers-v1.md` documents 24, 26 and 34 for MM334, MM344 and MM444. These comparisons use recorded runs. I did not rebuild the repositories or claim those historical runs exhaust current search.
* The [all-field project](https://github.com/Justus42/matmul-rank-n2m/tree/1b40159cfdfad9308a8846a4c681a8365b2fa6b7) already reports the 32 lower bound for MM245, the two-inner-dimension family, related multiblock bounds and several exact rectangles. Its 32-term upper proof requires $2\ne0$. Its [stage 18 record](https://github.com/Justus42/matmul-rank-n2m/blob/1b40159cfdfad9308a8846a4c681a8365b2fa6b7/STATUS.md) also discusses rank 45. I used the [overview](https://github.com/Justus42/matmul-rank-n2m/blob/1b40159cfdfad9308a8846a4c681a8365b2fa6b7/lean/palomarPlusOne/OVERVIEW.md), especially the prior skew, star and two-kernel bounds, for comparison and proof development. No external lower theorem or rank table is an input to replay. No priority claim is intended.
* The local OutputTransfer route reaches 21 on MM333 and the separate `astra_mm333_22` report reaches 22. [Tomar, Rousseau and Rudich](https://arxiv.org/abs/2612.19539) report the exact binary value 23 using a different proof. I did not replay their lower proof. 

**What remains open in the relaxation.** The first surviving $(q,\rho,p)$ at the next cap is $(4,4,9)$ for MM245, MM344 and MM444, $(5,5,15)$ for MM255, and $(3,3,3)$ for MM333 and MM334. For example, on MM245 at 32 the relaxation allows $z=0$, a dual conductor of dimension eight and a product with it of dimension nine. This tuple is a survivor of necessary conditions. It supplies no decomposition. A useful next test would force structure simultaneously on the first and second factors of that growth-one case.

## 2. Universal rule and balanced jets

Take an arbitrary binary bilinear map $T:A\times B\to C$ in a chosen order, $b=\dim B$, $d=\dim\langle T(A,B)\rangle$. Work over $K=\mathbb F_2(t_1,\ldots,t_v)$. Give polynomial columns $a_i,b_j$ independent within their lists, of lengths $n,m\ge2$, and check $T(a_i,b_j)=0$ identically.

Select $w$ distinct nonzero multi-indices $\eta$. For the Hasse coefficient $D^\eta f=[u^\eta]f(t+u)$ check, coefficient by coefficient,
$$
 T(D^\eta a_i,b_j)=T(a_i,D^\eta b_j).
$$
Call the common array $D_\eta$. This is automatic for ordinary partials. For a mixed index $12$ the additional sum $T(\partial_1 a_i,\partial_2 b_j)+T(\partial_2 a_i,\partial_1 b_j)$ must vanish. For $D^{(2)}$ the cross term is $T(\dot a_i,\dot b_j)$. The checker compares the two sides directly. It never differentiates a finite-field coincidence.

Stack the arrays as a map $K^n\otimes K^m\to(C_K)^w$. Let $G$ be a certified lower rank and let $\delta$ be an upper bound on the kernel dimension of the stack of **ordinary** partials alone. Let $\ell\le m$ bound the rank on any one row direction of the whole stack. The origin gives both rank certificates. For $\ell$ one may take $m$, or take binary column rank after stacking all row, probe and coefficient indices. Every constant relation then persists under arbitrary row combinations.

Suppose a decomposition of length $s\le r$ exists. Drop zero terms. Let $\alpha,\beta$ be first and second factor evaluations into $K^s$ and $W:K^s\to C_K$ the output columns. Let $U,V$ be the evaluations of the two supplied lists. Word products are coordinatewise. We require that no two nonzero input coefficient vectors give zero product.

* When $\delta=0$, if $uv=0$, then $(\partial u)v=0$ on every coordinate. Applying $W$ kills derivatives of the row coefficients because the original products vanish. The ordinary stack therefore kills the simple tensor of coefficients, impossible.
* Otherwise it suffices that $T(a_i,y)$ be independent for every nonzero **binary** $y\in B$. A nonzero binary component of a $K$-input, in a binary basis for its coefficient span, has evaluation support contained in that of the input. This proves the assertion. Replay can use the origin or the lexicographically leading coefficient on each input. A second sufficient test uses the constant range in Section 6 with $nt$ independent entries and trivial common binary kernel of all coefficient maps.

In particular both spaces inject, even after retaining just positions active for both. For products in $UV$ and their supports we may project to those common active positions. A derivative or Hasse coefficient of an identically zero evaluation is zero as well. Keep the whole word space for $W$, its kernel and all dual arguments. In particular a position with a nonzero first tuple and a zero second tuple is retained in Section 6.

**Decision principle.** On a putative expansion the following integers necessarily exist. Put $k=n-1$, $h=r-d-m$, $q=\dim UV-m$, where juxtaposition of spaces means span of products. For an empty feasible list reject the cap. A surviving list means OPEN. All rank tests on the input use binary operations. No sample point chosen by the prover or guessed rank of a hidden space is trusted.

Choose a generic basis $L,u_1,\ldots,u_k$ of $U$, with $L$ nonzero wherever the first tuple is nonzero. Generic choices throughout mean simultaneous nonvanishing of finitely many nonzero minors and coordinate tests, possible over the infinite field. In particular maximize the rank of the pair $LV+u_1V$ over **both** arguments. Set $H=\ker W$, $J=LV$, $S_i=u_i/L$ (set to zero where $L=0$), $F_i:J\to H/J$ multiplication by $S_i$ modulo $J$. Write $\rho=\operatorname{rk} F_1$, $z=\dim\bigcap\ker F_i$. Let $p$ be the rank of
$$
  (v_{ij})\mapsto (\textstyle\sum_j F_jv_{ij})_i
$$
on alternating arrays in $J$ (symmetric, zero diagonal). With $\sigma=\dim\sum_{j>1} F_j(\ker F_1)$ the filters are
$$
\begin{aligned}
 k&\le q\le\min(km,h),\qquad \min(k,m)\le\rho\le\min(m,q),\\
 p&\le\min(kq,\tbinom{k}{2}m),\qquad G\le\ell+q+w(kh-p),\\
 p&\ge(k-1)\rho+\sigma+\lceil (k-2)(q-\rho)/2\rceil\quad(k\ge2),\\
 0&\le m-\rho-z\le(k-1)\sigma .
\end{aligned}
$$
For $k=1$ use $q=\rho$ and $z=m-\rho$. For $k=2$ also use $p=m-z\le\min(m,2q)$ and $2p-q\ge\min(2,z)$.

**Proof.** Multiplication by any nonzero word from either list is injective on the other. For a nonzero subspace $P\subset V$, $\dim UP\ge \dim P+k$. Choose $x\in P$ with least possible last active index. The span $Ux$ intersects $LP$ in exactly $K Lx$ by cancellation at that position. This proves $q\ge k$. Make a nonzero first word vanish on $\min(k,m)$ independent coordinate tests of $V$. Its product space has dimension $m$ and the products with a second generic word fill those missing positions, giving the lower bound on the generic pair rank. The simple upper bounds count domains and images.

The skew map has the same rank under invertible changes of displacement basis by alternating congruence. Pivot at $F_1$ and order remaining maps greedily by new image dimension. The first $k-1$ pairs give $(k-1)\rho$ independent dimensions in output rows $2,\ldots,k$ and an extra $\sigma$ in row 1 alone. Modulo the first image, the new increments $z_i$ for $i\ge2$ are decreasing with sum $q-\rho$. Pairs $(i,j)$ with $j>i$ give at least $(k-i)z_i$ more dimensions by projection to row $j$ modulo previous images. Pairing decreasing sequences gives the displayed average. The kernel bound counts the $k-1$ maps on $\ker F_1$.

The map $(H/J)^k\to C_K$, $(x_i)\mapsto\sum_i WS_i x_i$, kills the skew image by commutation. Lift each changed row by the same linear combinations of its selected jets, holding the change-of-basis scalars fixed. Write $Z_\eta$ for the lift of $L$, and $v_\eta$ for the lift of $v\in V$. Then $\xi_\eta=Lv_\eta+Z_\eta v\in H$ and
$$
 W(u_i v_\eta)=WS_i\xi_\eta + W(Z_\eta/L)S_i(Lv).
$$
Here a word following $W$ acts diagonally. Modulo the stacked $L$ row, the second term factors **jointly** through $UV/J$ at cost $q$. The first costs at most $w(kh-p)$. This proves the jet bound.

For $k=2$, write $N_0=\bigcap\ker F_i$. The map $x\mapsto(S_2x,S_1x)$ on $N_0$ lands in the kernel of the horizontal pair. Modulo $N_0^2$ that kernel has dimension $2p-q$. The preimage of zero therefore has dimension at least $z-(2p-q)$. If nonzero its span with its two multiples lies in $N_0$ and must grow by at least two. This yields the stated filter.

## 3. The conductor and its quadrics

Use the unnormalized conductor $Z=(V:U)=\{x:xU\subset V\}$ on active positions. Multiplying by $L^2$ identifies it with $\bigcap\ker F_i\subset LV$, so $\dim Z=z$. For $0\ne x\in Z$ multiplication by $x$ on $U$ is injective. Indeed $xL\ne0$ and $u(xL)=0$ would violate the product property. Any basis $u_i$ thus has $n$ independent projected coordinate tests on the support of $x$.

**Quadratic bound, including defects.** Write $c_n=n(n+1)/2$. For $z>0$,
$$
 \dim U^2Z\ \ge\ c_n-\delta+z-1,\qquad U^2Z\subset UV .
$$
For any ordinary partial, the map on $xU^2$ given by $W\operatorname{diag}(\partial x/x)$, extended by zero off the support, sends $xu_i u_j$ to
$$
 D_\partial(u_i,xu_j)+D_\partial(u_j,xu_i).
$$
This follows from the product rule and $W(UV)=0$, which removes coefficient derivatives in both moving bases. Before applying the stack, the off-diagonal symmetric tensors are independent. The diagonal maps to zero and the $n$ squares $xu_i^2$ are independent by using a basis dual to coordinate tests. Thus each $xU^2$ has rank at least $c_n-\delta$. Choose $x$ vanishing on $z-1$ independent coordinate tests of $Z$. The subspace $L^2Z$ supplies those additional dimensions.

At $\delta=0$, no nonzero formal quadric vanishes on the support of any nonzero $x\in Z$. Consequently for independent $x,y\in Z$, $\dim(xU\cap yU)\le1$. Otherwise $xa=yb$ and $xc=yd$ with two independent pairs give $x(ad+bc)=0$. Unique factorization of linear forms forces $b=\lambda a,d=\lambda c$, violating injectivity of multiplication by $a$ on $Z$. For any $Z'\subset Z$ of dimension $j\ge2$, take two independent vectors vanishing on $j-2$ independent tests of $Z'$ and add back the missing positions using $LZ'$. Thus
$$
 \dim UZ'\ge j+2n-3 .
$$
For $j=1$ the dimension is $n$. These imply $m-z\ge 2k-1$ for $z\ge2$ and $m-z\ge k$ for $z=1$.

For $k=2$, the preimage in the last paragraph of Section 2 identifies, after powers of $L$ are removed, with $Z_2=(Z:U)$ of dimension at least $z-(2p-q)$. To apply the pair bound to $Z_2$, multiply it by $L$ into $Z$. Since $UZ_2\subset Z$, $z\ge4$ implies $2p-q\ge3$. This is the second-conductor test.

## 4. Rectangular gluing

**Theorem.** Assume $3\le n\le m$, $\rho=k$ and $m-1-\delta>w$. In the square case $\dim UV\ge c_n-\delta$. In the strict rectangle the product $UV$ already has dimension $m+n-1$, even without the inequality on $\delta$. With that inequality also $z\ge m-n+1$, so a strict rectangle is impossible if
$$
  2\delta<(n-1)(n-2).
$$
In particular a full ordinary stack forces $\rho\ge n$ whenever $m>n$ and $m-1>w$.

**Step 1. Minimal growth in the rectangle.** The generic pair assumption gives $\dim(hV+gV)\le m+k$ for every $h,g\in U$ by the minor identities. Every $n$ positions independent on $V$ are independent on $U$, since otherwise a nonzero $h$ vanishing on them violates that bound with a nonvanishing $g$. Fix an $m$-position basis for $V$ with duals $v_i$. Take any $k$ of those positions $S$ and $0\ne h\in U$ vanishing there. For generic $g$,
$$
 gV\cap hV=g V_{\bar S},\qquad hV=U V_{\bar S},
 \qquad V_{\bar S}=\langle v_i:i\notin S\rangle .
$$
The first equality follows from the dimension lower bound $m-k$ and evaluation on $S$. Extend the inclusion to all $g$ by linearity and use the growth bound for the second equality.

The subspace of $Uv_i$ zero on the whole coordinate basis has dimension $k$. For all $i\notin S$ these subspaces agree, because the kernel of evaluation of $UV_{\bar S}$ there has dimension $m-(m-k)=k$. If $m>n$, every pair occurs together. The common kernel plus one vector per basis position spans $UV$, giving $q=k$.

**Step 2. Compare inside an $n$-space.** Fix an $n$-subset $I$ of the basis, put $V_I=\langle v_i:i\in I\rangle$ and let $h_i$ be the $U$ duals on $I$. Step 1 gives isomorphisms
$$
   P_i:U\longrightarrow V_I,\qquad h_i P_i(g)=g v_i.
$$
Indeed $h_i$ is nonzero on the other $m-n$ basis positions so the solution vanishes there. Each $P_i$ matches evaluations projectively wherever $h_i$ and evaluation on $V_I$ are both nonzero. We must also account for zeros of $h_i$.

**Step 3. Count directions in a small pencil.** Suppose $h,k_0$ are independent and $\dim(hV+k_0V)=m+1$. On positions where their pair is nonzero let $N$ count distinct ratios $[h:k_0]$. The relation space
$$
 \mathcal R=\{(a,b')\in V^2:ha+k_0b'=0\}
$$
has dimension $m-1$. For any $[s:t]$, $(a,b')\mapsto sa+tb'$ injects on $\mathcal R$ by the product property. Its maximal minors form homogeneous degree $m-1$ coordinates of the unique annihilating functional. At each observed ratio this is the $V$ evaluation up to scale. Any $m$ distinct ratios give independent functionals. Otherwise a nonzero combination of the minor polynomials has $m$ distinct projective roots, so vanishes identically, contradicting injectivity of $h$ on $V$.

The sharper count uses the **relations themselves**. In each ratio class the row pair and $V$ evaluation have the form $c_i p,d_i f$. The words for the first two blocks $hV,k_0V$ lie in the $N$-space of vectors having within each class the fixed scale $c_i d_i$. For a relation among the blocks, differentiate the $V$ basis alone, keeping relation coefficients fixed. The terms in $\partial d_i$ vanish by the relation, leaving the same class scale. The map $W$ kills the original $m+1$ dimensions in this $N$-space. Hence on $\mathcal R$ the stacked tangent contributes at most $w(N-m-1)$ dimensions. Its rank is at least $m-1-\delta$ by restriction to the two independent rows. Thus
$$
            m-1-\delta\le w(N-m-1),\qquad N\ge m+3.
$$

For $m>n$ any pair $h_i,h_j$ has a small pencil. The $n-2$ common basis zeros cost that many independent evaluations in $UV$ of dimension $m+n-1$. The sum contains $h_iV$ and an extra direction at $j$. Remove the two endpoint ratios and the $m-n$ ratios of the omitted basis positions. The latter are distinct because their $V$ tests are independent. At least $n+1$ overlap ratios remain. Any $n$ give independent tests on $V_I$ by augmenting with the omitted tests. The two isomorphisms agree projectively on this frame. A transformation diagonal on a basis and fixing a further line with all coefficients nonzero is scalar. Thus all $P_i$ agree up to scale. At each active coordinate at least one $h_i$ is nonzero. Where the $V_I$ test vanishes take multiplier zero. This proves $V_I=x_I U$ for one word $x_I\in Z$.

Fix $n-1$ indices and vary the last one. Evaluation on the variable positions separates the resulting $m-n+1$ multipliers. Now apply Section 3 to get $m+k\ge c_n-\delta+m-n$, proving the strict-rectangle assertion.

**Step 4. Square completion.** Here is the perturbation needed when $m=n$ and $q$ need not be $k$. The $V$ basis is a $U$ basis. For a dual $h$ let $v_h$ be the matching dual, so $hV=Uv_h$ and their supports agree. For any missing position $b$ with $h_b=0$, include $b$ in a basis of the $m-1$ zero tests of $h$ and complete. All these $V$ tests belong to the same hyperplane by the support equality. $P_h$ changes at most by scale. Let $k_0,v_k$ be the corresponding duals at $b$.

For generic $g$, $hV\cap gV$ is a line. The array $[(h+\epsilon k_0)V,gV]$ has dependent columns and rank $2m-1$ at zero. Normalize the remaining kernel coordinate using a nonvanishing minor of that size. The linear coefficient of the regular solution gives $k_0P_h(g)\in hV+gV$. Evaluating at the $m-1$ basis zeros of $h$ determines the $gV$ term modulo $g v_h\in hV$. Clearing the denominator yields for every $g$
$$
 g_b[k_0 P_h(g)]=P_h(g)_b[g v_k]\pmod {hV}.
$$
If the two functionals on $g$ differ projectively, $g v_k\in hV$ throughout $\ker(g\mapsto g_b)$ by linearity. Since $k_0V=Uv_k$, the pencil has dimension $m+1$. Step 3 gives $m+1$ overlap directions after removing the endpoints. Hence $P_h$ and $P_{k_0}$ agree up to scale on the frame and $P_{k_0}$ matches at $b$, a contradiction. So $z\ge1$ and Section 3 proves the square bound. This uses only the one-sided generic pair rank.

## 5. The residual three-map case

Take $k=3$, full ordinary rank. Work in the quotient by $LV$ and write $F_i(v)=[u_i v]$ on $V$. Let $I=\operatorname{im} F_1$, $G_2,G_3$ be $F_2,F_3$ modulo $I$, $\tau$ their vertical rank, $M=\ker(G_2,G_3)$, $a=2\tau-(q-\rho)$ and $b_0=\rho-\tau$. The following checks are used by `star`.
$$
\begin{gathered}
 0\le a,\quad b_0\ge\min(3,z),\quad
 p\ge2\rho+\tau+\lceil(m-\rho-z)/2\rceil,\\
 z>0\ \Longrightarrow\ m-z-\tau+2a\ge
 \begin{cases}3&z=1,\\5&z\ge2,\end{cases}\\
 z>0,\ a=0\ \Longrightarrow\
 c=\max(3,10+z-1-m)\le\rho,\qquad q\le 3\rho-2c .
\end{gathered}
$$

To prove these, maximality of $F_1$ gives $F_j\ker F_1\subset I$ by the order-one minors of $F_1+\epsilon F_j$ in pivot coordinates. Thus $\ker F_1\subset M$ and $\dim F_1M=b_0$. The skew slots $12,13$ give $2\rho+\sigma$ by the pivot argument. Slot $23$ contributes $\tau$ more modulo $I$ in rows 2 and 3. The horizontal image of $G_2,G_3$ has dimension $q-\rho$ and their induced horizontal kernel on $(V/M)^2$ has dimension $a$.

For $x\in Z$, $u_1 x\in M$ since $F_j(u_1x)=F_1(u_jx)$. Therefore $F_1M$ contains the image of $u_1^2 Z$ modulo $LV$. Its generic dimension is at least $\min(3,z)$. Specialize $L$ to vanish on that many independent tests of $Z$ and $u_1$ to be nonzero there. $LV$ still has dimension $m$, so a nonzero minor proves the generic bound. Moreover $(u_3 x,u_2 x)$ maps to the horizontal kernel just described. Therefore $UZ$ contributes at most $2a$ modulo $M$ and lies in a space of dimension $m-\tau+2a$. Apply Section 3.

If $a=0$, all $u_i Z$ lie in $M$, as does $LZ$. Thus $U^2 Z$ modulo $LV$ lies in $I$. This fixed subspace for fixed generic $L$ has dimension at least $10+z-1-m$ and at least three. For the latter bound choose $0\ne x\in Z$, kill three independent $U$ evaluations on its support with $L$ and use the squares there. This is again a generic minor argument. For fixed generic $L$, varying the generic pivot gives this same common subspace in each of three generic images. They together span the quotient, proving the bound on $q$.

**Why MM245 advances.** More generally let $m\ge4$, $n=4$, one full derivative, $r=d+2m+1$. Then $q\le m+1$ and $p-q\le3$. Section 4 excludes $\rho=3$ including the square, so $\rho\ge4$. The star bounds give
$$
 b_0+\sigma+a\le3,\qquad m-z\le\rho+2\sigma,\qquad
 3\rho-2b_0-a=q\le m+1.
$$
If $z\ge2$, then $5\le m-z-\tau+2a\le b_0+2\sigma+2a\le6-b_0\le4$. If $z=0$, combining the inequalities gives $2\rho\le7-a$, impossible. If $z=1$ the same comparison gives $2\rho\le8-a$, forcing $\rho=4,a=0$. Now $q\le6$ and $10-m\le4$. Also $q=12-2b_0$ forces $b_0\ge3$, so $\sigma=0$ and $m\le5$. This proves $s\ge d+2m+2$.

At $m=5$ the seven rows of the initial relaxation consist of six with $\rho=3$ and the single $(q,\rho,p)=(6,4,9)$. The last one requires $z=1$, yet the common image must have dimension at least five inside a four-space.

## 6. Output transfer and coupled substitution in the same budget

For this extension require $d=\dim C$ and that the coefficients of the $a_i$ span $A$. Thus every term has a nonzero first evaluation tuple. Put $N=\operatorname{im}\gamma$, $\gamma=W^*$, $D_N=(N:U)$, $E_N=UD_N$, $f=\dim D_N$, $e=\dim E_N$. Write $t=b-m$. Require that the tuples $(T(a_i,y))_i$ span a constant binary-defined $t$-space in $C^n$ after extension. Here and below a constant space is the extension of a binary space. In a binary basis let $X:B_K\to K^t$ be its surjective coordinate map. For each output test $c$, let $H(c)$ be the $n\times t$ matrix of the corresponding tuple of linear forms on this space. Thus the original forms on $B$ are $H(c)X$.

Supply $\nu>0$ transfer families $q_{\lambda i}$ in $A$. Their tuples must have the form $H(c)X_\lambda$ with the **same** $H$. Require all $\nu+1$ maps from tests to tuples of forms to be jointly injective on the direct sum of their domains. The verifier checks the common range by taking the span of every coefficient tuple and the transferred tuples, and joint rank at the origin by concatenating the contractions. These are sufficient finite conditions.

**Transfer budget.**
$$
  \boxed{d-kh+p\le f\le e\le d,\qquad
  d+\nu e\le m+q+n(b-m).}
$$
To see the first bound, multiplication by $L$ identifies $D_N$ with the vectors in $N$ whose $S_i$ multiples remain in $N$. Equivalently their output tests annihilate the combined image of $WS_i(H)$, of dimension at most $kh-p$. Multiplication by $L$ is injective here.

Define $\Pi(x)(u,y)=\langle x,u\beta(y)\rangle$. Its rank equals $\dim U\beta(B_K)$, at most $m+q+n(b-m)$ by first taking the supplied $m$-space and then a complement. On $N$ this map gives the original tests. For $x\in D_N$, write $\gamma(c_i)=u_i x$ using a basis of all of $U$. Then row $j$ of $H(c_i)$ agrees with row $i$ of $H(c_j)$, by commuting the two factors and using surjectivity of $X$. Testing $\Pi(\alpha(q_{\lambda j})x)$ against row $i$ gives row $j$ of $H(c_i)X_\lambda$, hence row $i$ of $H(c_j)X_\lambda$. This supplies $e$ dimensions per transfer disjointly. This argument uses the original row basis associated with the transfers. The rank estimate from Section 2 is basis invariant. Charging to $\operatorname{rank}\Pi$ in place of its ambient dimension is useful when $q<h$.

**Binary restrictions.** For a binary $j$-plane $P\le\mathbb F_2^n$, let $G$ be the first labels whose polynomial evaluations land in $P_K$. The annihilator $G^\perp$ is the span of all coefficients of the row combinations in $P^\perp$. Restrict there. Let $L_G$ be a checked lower bound on its tensor rank and $s_G$ the drop in output dimension. Let $t_G$ count positions in $G$ and let $\delta_G$ be the dimension of output tests supported there. With minimum nonzero binary contraction rank $r_0$,
$$
  t_G\le r-L_G-s_G+\delta_G,\qquad
  t_G\ge r_0+\delta_G-1\quad(\delta_G>0).
$$
Outside $G$ the $s_G$ annihilating tests yield $s_G-\delta_G$ independent relations on the projected rank-one products. A basis of those products suffices for the projected tensor by changing output coefficients. Thus $L_G\le s-t_G-(s_G-\delta_G)$ even when some outside projected products are dependent for additional reasons. Inside $G$ kill $\delta_G-1$ positions on the supported binary test space and apply the rank floor. Support conditions descend to binary linear equations. The implemented floor is the number of listed monomials. For each row group every nonzero binary combination of its coefficient slices must have image equal to the joint image of that group. Any nonzero test detects one such group, on which the induced row forms are independent.

If all these restrictions give $r<L_G+s_G+r_0-1$, every nonzero $x\in D_N$ satisfies $\dim Ux\ge j+1$. Here is why the binary cover suffices. On the support of $x$ let $P_x$ span the first evaluation tuples over $K$. Write $\gamma(c_u)=ux$. The joint column span of $H(c_u)$ is exactly $P_x$. In fact $H(c_u)X$ is a sum of first tuples on that support times second-factor forms. For the reverse inclusion let a row combination $v$ annihilate all those columns. Swapping $v$ and $u$ in the compressed contraction gives $H(c_v)=0$, whence $vx=0$. The whole space of tests supported there has a binary basis, and all its compressed columns lie in $P_x$ by the contraction formula. Its joint span therefore equals $P_x$ and is defined over the binary field. If its dimension is at most $j$ a covered plane contains it. This contradicts zero supported tests. Shortening $D_N$ on $f-1$ independent positions now gives **$e\ge f+j$ when $f>0$**.

When $f=e$, multiplication by the ratios preserves $LD_N$. Polynomial interpolation in the diagonal entries splits this space by projective point. In the case $d=nt,\ b=(\nu+1)t$, the joint map $(X,X_1,\ldots,X_\nu)$ is an isomorphism by the rank hypothesis. For a point $P$, tests supported there compress to $p\otimes g$. Their joint right support has dimension at least $(\nu+1)\delta_G$ by the original and transferred rows. Thus
$$
 f\le \sum_{P\in\mathbb P^{n-1}(\mathbb F_2)}
 \max(0,\lfloor (r-L_G-s_G)/\nu\rfloor).
$$
Indeed the row supports of $gX,gX_1,\ldots,gX_\nu$ lie in the span of the second labels at that point because their tests are supported there. Their dimensions add under the isomorphism. Consequently $t_G\ge(\nu+1)\delta_G$, giving the bound by substitution. The same binary-span argument ensures every occupied conductor point is on this list. The executable shares a child only after testing **all** planes and obtaining identical compressed bits, keeping the first independent second columns and expressing outputs in the first independent basis.

**A further width check.** Assume the isomorphism above. For $y\in Z$ put $B_y(u)=(X_\lambda(\beta^{-1}(uy)))_{\lambda=1}^\nu$ as a $t\times\nu$ matrix on the moving input space. The inverse denotes recovery of its unique supplied coefficient vector, with zero padding where needed. Its original $X$ component is zero. Then $H(c)B_y$ is symmetric in its row and argument for all $\gamma(c)\in E_N$. Indeed, pairing $ux$ with $vy$ against a transfer mask gives $H(c_u)B_y(v)=H(c_v)B_y(u)$. Combining this swap with the row reciprocity for $c_u$ gives the assertion.

If $e>t+1$ and $z>\nu(t-2)$, the columns of the $B_y(u)$ at fixed nonzero $u$ span at least $t-1$ dimensions by injectivity in $y$. At least two independent matrices in the compressed $E_N$ vanish on the left at $u$. By symmetry their rows annihilate these columns. Hence they have a common right factor and independent left factors. Symmetry forces that right factor to annihilate all $B_y(v)$ for all $v$, since the induced form would have to be proportional to both left factors. Therefore $\dim UZ\le\nu(t-1)$. Compare with Section 3.

## 7. A binary consequence of equality

**Theorem.** Suppose $n=3$ and the chart is affine in a single variable. Require full ordinary rank, $d=3m$, $b=2m$, and the derivative rows as a checked transfer. If the lower bound on $f$ reaches $m+q$, then
$$
                              m+q\ge6z .
$$
This test uses no named tensor identity. It is the last step for MM237–239.

**Descent.** In the given basis write each position as $\alpha_i=p_i+t q_i$ and $\beta_i=b_i+t c_i$ with binary column vectors of lengths three and $m$. Let $\mathcal P=\langle\alpha_i\beta_i^\top\rangle$, of dimension $m+q$ by transposition of the product map. At equality $f=e=m+q$. Identify output tests with $3\times m$ matrices through the full derivative array. Their image on $E_N$ lies in $\mathcal P$ by the transfer calculation restricted to $V$, so equals $\mathcal P$. The point splitting of Section 6 gives $E_N$ a binary basis as a sum of entire binary supported test spaces. Explicitly, on a point every supported test belongs to $LD_N$ after dividing its word by $L$ and multiplying back. The derivative array is constant because $T(a_{i1},b_{j1})=0$. Thus $\mathcal P$ is binary-defined.

The conductor identifies with matrices $A:K^3\to K^m$ such that $P A$ is symmetric for all $P\in\mathcal P$. Indeed this says $\beta_i^\top A$ is proportional to $\alpha_i^\top$ at each position. The proportionality word gives the multiplier, unique because the first tuples are nonzero. We use binary parameters $y$ in a binary basis of this solution space, with corresponding matrices $A_y$. Every nonzero $A_y$ is injective by Section 3.

**No rank-two relation.** Define $B(u\otimes y)=A_y u$. A position with independent $p_i,q_i$ has
$$
 b_i^\top A_y=l_i(y)p_i^\top,\qquad c_i^\top A_y=l_i(y)q_i^\top
$$
for a single binary linear form $l_i$. This follows by comparing coefficients of proportional affine tuples. Its multiplier is constant. At a rank-one first tuple the two forms can be different, both multiplying the same binary direction $p$.

For fixed binary $y\ne0$, the logarithmic identity of Section 3 gives all three independent alternating matrix coordinates after applying output tests to $W(\dot x_y\,u_i u_j)$. More explicitly, the three off-diagonal vectors are independent because $D$ and $A_y$ inject, while the diagonal is zero. Only rank-one positions contribute. Consequently the span of $pp^\top$ over contributing directions must contain the entire alternating space. The directions must span three dimensions, because otherwise the joint column support of those alternatings would be smaller than three. Their diagonals span three as well. Hence at least six of the seven directions contribute.

A binary relation $\sum_{j=1}^3 A_{y_j} e_j=0$ of rank two defines a rank-two map $p\mapsto\sum_j p_j y_j$. Two distinct nonzero $p$ give the same nonzero $y$. Evaluating the relation at either direction shows both coefficient forms there vanish on $y$. This loses two directions, impossible. Rank one was already excluded by injectivity. In particular
$$
 (u\wedge v)\otimes y\longmapsto
 u\otimes A_y v+v\otimes A_y u
$$
is injective. A kernel vector would give a relation with at most two nonzero rows in each of the three output slots. Any nonzero component gives a forbidden relation. All of these maps are binary, so injectivity persists over $K$.

**Polarization.** Applying the injective derivative $D$ to this last map shows that the forms $(q_i\wedge p_i)\otimes l_i$ from independent first pairs span the full dual of $\bigwedge^2 K^3\otimes K^z$. Rank-one pairs contribute zero here. Map $\mathcal P$ into the space of symmetric $3\times3$ matrices with entries in $(K^z)^*$ by $P\mapsto(y\mapsto PA_y)$. It contains
$$
     p_i p_i^\top l_i,\quad q_i q_i^\top l_i,\quad
     (p_i+q_i)(p_i+q_i)^\top l_i
$$
for every independent pair. Indeed coefficient extraction on $\alpha_i\beta_i^\top$ stays in $\mathcal P$ since its defining equations are binary. If the image were proper, a nonzero binary linear functional annihilating it would give a nonzero vector-valued homogeneous quadratic $Q$ by evaluation on $pp^\top$. Each $l_i$ kills $Q$ at all three indicated arguments. Its polar is alternating and is therefore zero by the spanning assertion. Over $\mathbb F_2$ a square-only quadratic acts linearly on binary points. For any binary linear form $g$, the alternating map $g(p)Q(q)+g(q)Q(p)$ is likewise killed on all tested pairs and hence vanishes. Separating any nonzero $q$ from an independent $p$ gives $Q(q)=0$. This forces all coefficients zero. Surjectivity proves the theorem.

**Actual boundary.** Independent polynomial elimination on the supplied lengths 35, 40 and 45 gives $(\dim UV,z)=(14,2),(16,2),(18,3)$. The last one attains $6z$ exactly. The 33-term MM245 control has $(13,0)$ and the 26-term MM244 control has $(10,0)$. See `boundary.json`.


## 8. Families obtained from the same rule

This section supplies examples of premises. None of the formulas here enter the checker. The mathematical statements have no size limit. The current wire and exhaustive child enumeration cover bounded instances.

Write $R(n,P,M)$ for the binary rank of $(x,y)\mapsto\sum_{\lambda=0}^{P-1}x_\lambda\otimes y_\lambda$, with lengths $n,M$ per block. Permuting the three axes of the associated trilinear form and transposing matrices permutes the parameters. Take $w=P-1$ and
$$
 a_i=e_{i0}+\sum_{\lambda=1}^w t_\lambda e_{i\lambda},
 \qquad b_{\lambda j}=e_{\lambda j}+t_\lambda e_{0j},
 \qquad q_{\lambda i}=e_{i\lambda}.
$$
Cancellation holds term by term. The ordinary partial in direction $\lambda$ returns the $ij$ basis element on block $\lambda$ and zero on the others. Thus $m=wM$, $d=nM$, $G=nm$, $\delta=0$, $b=PM$. The maps $X,X_\lambda$ read $y_0+\sum t_\lambda y_\lambda,y_\lambda$, with $t=M$ in Section 6 and $\nu=w$. Each nonzero output matrix gives $P$ diagonal copies of a matrix of rank at least one, so $r_0=P$ suffices. The restriction by a $j$-plane reduces the first length to $n-j$ by choosing a basis, dropping $jM$ output dimensions. In particular
$$
 h=r-(n+w)M,\qquad q\le h,\quad kwM\le q+w(kh-p),\quad
 nM-kh+p\le f\le e\le M+\lfloor q/w\rfloor.
$$

**Two by two.** For $P=n=2$, $M\ge2$, the jet budget yields $M\le2h$, so $R(2,2,M)\ge\lceil7M/2\rceil$. The seven-term expansion in `inputs/expansions.json` on each pair of columns and four products on one leftover column attain this for every $M$. The singleton case alone has rank four by flattening. There are also exact examples with additional arbitrary slices. Adjoin $a$ new first coordinates, each multiplied by any nonzero binary form on the second input and written to its own fresh output. The original chart still works, $d$ increases by $a$, and the same jet inequality forces an increase of $a$ in rank. The appended products give equality. This argument makes no general assumption of rank additivity.

**Two by three.** For $P=2,n=3,M\ge3$,
$$
 R(3,2,M)\ge\left\lceil(24M+2)/5\right\rceil,\qquad
 R(3,2,M)=5M\quad (3\le M\le9).
$$
For $h<M$, $2M\le q+2h-p$ gives $p\le q-2$ and $z=M-p\ge3$. Then $2p-q\ge2$ gives $5h\ge4M+2$. The alternative $h\ge M$ already suffices.

For the exact range take $r=5M-1$. We have $f\ge M+2+p$, $e\le M+q$, $q\le M-1$. If $z=3$ then $q=M-1$ and $f=e=M+q$. If $z\ge4$, Section 3 gives $p+2\le q\le2p-3$. Hence $5\le p\le M-4\le5$, forcing $M=9,p=5,q=7$, again equality. Section 7 would give $18\le6z\le M+q\le17$. The checked lengths 15, 20 and 25 on widths 3, 4 and 5 concatenate for all remaining widths in the range.

**Two by a larger number.** For $P=2,\ 4\le n\le M$,
$$
                 R(n,2,M)\ge(n+2)M+n-2 .
$$
This gives $6M+2$ on the four-row family. The case $n=4$ is Section 5. For $k=n-1\ge4$, take $h=M+k-2$ at the excluded cap. Section 4 forces $\rho\ge k+1$, since even in the square $m+q\le3n-3<c_n$. Section 2 now yields
$$
 p-q\ge (k-2)\rho+(k-4)(q-\rho)/2>k(k-2),
$$
contradicting the jet budget.

**Three by three.** For $P=n=3,\ M\ge4$,
$$
                        R(3,3,M)\ge6M+2 .
$$
At $r=6M+1$, $h=M+1$ and $p\ge\rho\ge3$ by rectangular gluing. Since $M-2+p\le f\le e\le M+\lfloor q/2\rfloor$, $p\le2+\lfloor(M+1)/2\rfloor$ and $z=2M-p\ge4$. Hence $2p-q\ge3$. Integrality forces $e=f\ge M+1$. Every point has child lower bound $L=\lceil(24M+2)/5\rceil$ from the two-by-three case. Point capacity gives
$$
 2(M+1)\le2f\le7(6M+1-L-M)\le7(M+3)/5 ,
$$
impossible for $M\ge4$. At $M=4$ the executable uses the exact child 20 and checks all seven points. They support no tests at cap 25.

For $M=3$ use $r=19$ and child 15. Since $19<15+3+3-1$, we have $e\ge f+1$. Here $3\le\rho\le q\le4$ and $p+1\le f$, $e\le3+\lfloor q/2\rfloor$. This forces $p=3,q=4,f=4,e=5,z=3$. The width test implies $\dim UZ\le4$, while the two-vector bound requires at least six. This gives 20.

**Larger blocks.** The following bounds use $P\ge3,\ 4\le n\le M$.
$$
 \begin{array}{ll}
 R(n,P,M)\ge(n+P)M+n-1 & \text{in this range},\\
 R(n,P,M)\ge(n+P)M+n & \text{if also }n\le P\le M .
 \end{array}
$$
Indeed $m=wM>n$ and Section 4 forces $\rho\ge n$. In Section 2 one has
$$
             p\ge k^2+\lceil (k-2)(q-n)/2\rceil .
$$
At $\rho=n=k+1$ the base term is $k^2-1$ and $\sigma$ must be positive. Otherwise $z=m-\rho\ge2$ and $m-z=n<2k-1$, impossible. Raising $\rho$ by one adds $k/2$ before rounding, which suffices for all larger $\rho$. At $h=M+k-1$ this gives $f\ge M+k+\lceil(k-2)(q-n)/2\rceil$ and $e-f\le n/2-k<0$.

For the stronger claim take $h=M+k$. Then $f\ge M+\lceil(k-2)(q-n)/2\rceil>0$ and $e-f\le\lfloor n/w\rfloor\le1$. Every binary two-plane has child rank at least
$$
 L=\begin{cases}
 (P+2)M+P-2 & n=4,\\
 (P+3)M+P-1 & n=5,\\
 (n-2+P)M+n-3 & n\ge6 .
 \end{cases}
$$
The first case uses the two-block result. The second applies the weaker bound with first length $P$ and three blocks. The last applies it directly to the child. In each case $r<L+2M+P-1$. Thus $e\ge f+2$, a contradiction. On MM444 this is $35<26+8+3$ and all 35 planes have the same compressed child. On MM555 replay checks 155 planes.

## 9. What mixed and higher jets actually bought

The curve uses $t,t^2,\ldots,t^w$. The surface uses $t_1,t_2,t_1t_2$. The first columns take ordinary partials only. The next columns add all corresponding Hasse orders, including $(1,1)$ for the surface. The independent-variable column uses the chart of Section 8. Transfers and children are disabled through that column. The final column is full replay. A dash means that the three-monomial surface was outside this comparison.

| Input | Curve first | Curve jets | Surface first | Surface mixed | Independent variables | Full |
|---|---:|---:|---:|---:|---:|---:|
| MM333 | 18 | 19 | — | — | 19 | 20 |
| MM334 | 24 | 25 | — | — | 25 | 26 |
| MM344 | 29 | 30 | — | — | 31 | 31 |
| MM444 | 32 | 34 | 33 | 34 | 35 | 36 |
| MM445 | 40 | 42 | 41 | 42 | 43 | 44 |
| MM555 | 51 | 53 | — | — | 54 | 55 |

For MM444 the surface mixed term lifts the certified stack rank from 32 to 48. Its ordinary stack still has certified rank 32. The curve has ordinary rank 16. The gain from the independent variables comes from certification of full ordinary rank in the geometric arguments. The ordinary logarithmic identity cannot simply be reused at Hasse order two. The mixed experiment is a strict within-chart improvement, with no advantage over the best independent-variable certificate here. The paired files are in `variants/` and the computed premises in `jets.json`.

## 10. Replay and falsification

**Measurement.** Warm CPython 3.14.4, GCC 15.2.0 build, Linux x86-64 on a Ryzen 9 7950X3D. Section 1 uses the median of nine `perf_counter_ns` measurements per frame. Each includes opening and reading both files, decoding, binding, polynomial checks, integer enumeration and any child proof. Discovery, Python startup, upper verification and Visualis publication are outside the timer. Filesystem caches were warm. These are small-instance measurements, with no speedup claim against a native checker. `verified.json` records every time and decision. `fresh.py` copied only sources, inputs and proof frames into a separate directory and regenerated the results. All non-timing fields agreed for all 25 pairs. Ten additional CLI invocations checked both exits on MM245, MM239, MM444, MM334 and MM344 (`clean.json`).

**Proof boundary.** `linear.py`, `chart.py` and `verifier.py` plus the standard library suffice for refutation. `discover.py` is untrusted. It tries all axis orders, groups coordinate slices by equality of their kernel and image spaces, matches the nonzero blocks, and proposes compatible lists. This heuristic can miss even a change of basis of a known chart. Passing transformed lists separately tests the verifier. Names in the benchmark driver select input files. No name, known answer, expected rank or row count for a particular input is consulted in a decision.

To check one cap directly with Python 3.11 or later, from the extracted evidence directory run

```sh
python3 -B cli.py inputs/sudriter-MM245.json 31 proofs/MM245-31.sdt
```

An exclusion exits 0. A valid but inconclusive frame exits 1 with `OPEN`. Invalid input or a failed premise exits 2. Only explicit `UNSAT` on the requested tensor and cap is a refutation. For example the same command with cap 32 and `proofs/MM245-32.sdt` yields OPEN. The independent tensor and cap must come from the caller.

Use `bash recheck.sh core` in a working copy to regenerate the paired results and cross-checks, `bash recheck.sh tests` for the controls and mutations, and `bash recheck.sh lean` for the Lean checks. Optional modes `sources` and `discover` regenerate fixtures and search proposals. The suite wrapper expects the local Visualis protocol validator and Linux. It sets the isolated spool and keeps scratch files in the working copy. A direct CLI replay has no service dependency. The Lean runner reads a local Lean 4.36.0 toolchain and compiled packages at `$MATH_PACKAGES`, defaulting to the Sudriter Lean dependencies.

**Positive and adversarial controls.** All counts below are from stored inputs. No case with a verified expansion was excluded at its supplied length. This evidence exercises the proof and implementation. Testing alone cannot establish soundness.

| Set | Cases | Result |
|---|---:|---|
| Random alternating block coefficients | 80 | 80 valid charts, 46 gains of one over stacked skew |
| Matched blocks with extra arbitrary slices | 80 | 80 valid charts, 28 gains of one |
| Random quotients with ordinary defects | 32 | 32 valid charts, 32 gains of one |
| Independent invertible changes on three axes | 48 | Four per fixture on 12 inputs, all original bounds reproduced |
| Unrestricted random planted expansions | 128 | All expansions pass, no chart discovered |
| Unstructured dense tensors | 20 | No chart discovered |
| Packed upper controls | 28 | All expansions pass in Python and Lean |
| Negative mutations | 6,769 | All fail to certify the changed claim |

The **240 active cases** were checked at their planted lengths, their excluded caps and their first open caps, including reconstruction from the saved terms in `check_record.py`. The first 160 alone are independent randomized constructions. The alternating construction uses free random upper-triangle output labels with a rank condition on the first strip, reflected across the diagonal. It needs no matched product grid. For the other 80 cases the additional first slices are unrestricted, followed by random basis changes. The seed is 26010371. The unrestricted suite restarts that generator. See `plants.json`, `other.json` and `record.json`. The gains use the same supplied chart and change only the filters.

The 32 quotients, seed 9321047, use eight independent output maps for each $(n,m,\delta)$ followed by independent input and output basis changes. The following results held for every sample in each group (`projected.json`).

| $(n,m,\delta)$ | Skew | Final | Planted length |
|---|---:|---:|---:|
| $(4,5,2)$ | 28 | 29 | 40 |
| $(4,6,2)$ | 34 | 35 | 48 |
| $(5,5,1)$ | 36 | 37 | 50 |
| $(5,6,1)$ | 43 | 44 | 60 |

The successful upper controls include MM234 at 20, MM235 at 25, MM236 at 30, MM244 at 26, MM333 at 23, MM444 at **both** 47 and 49, and two SS4 models at 32. The 49 is a tensor square. The lower checker stayed open at every tested upper with an applicable chart. SS4 is recorded as abstention. Arbitrary dense instances currently need a better proposer.

`attacks.py` includes 2,734 strict truncations, 1,548 changed chart coefficients, 578 one-bit tensor mutations with recomputed bindings, 1,091 upper term deletions, wrong or malformed caps, duplicate keys, extra rank claims, noncanonical suffixes, corrupted transfers, children and lower-bound claims, a singular chart and a vanishing polynomial with an unbalanced second jet. See `attacks.json` for every subtotal. Rebinding exercises the mathematical checks even with a valid digest. Different valid charts for the same statement need not be rejected.

**Independent checks and their limits.** `audit.py` uses direct binomial coefficients and explicit shifted polynomial convolution, another orientation loop and another binary rank implementation. It checked the outer chart identities, origin ranks and bindings of all 106 saved frames, 50 primary and 56 variants. A separately written, partly relaxed integer enumeration reproduced all 25 primary exclusions given the transfer and growth premises. That first audit took the restriction and isomorphism conclusions from metadata. A second pass (`transfer_audit.py` using the elementary operations in `audit.py`) then derived all the premises for the 25 primary exclusions from the inputs and frames alone. It uses the stronger affine isomorphism hypotheses, enumerates independent generators and deduplicates by their nonzero span, checks the plane count by the Gaussian binomial formula, and chooses independent annihilator rows by exhaustive orthogonality. It recovered all 25 exclusions including the recursive child proofs and 401 parent restrictions (`transfer_audit.json`). This is a separate mathematical check of the stored affine cases. Format and resource enforcement belong to the main verifier. `boundary.py` uses polynomial elimination to compute actual affine product dimensions on planted factors. None of these diagnostics enter acceptance.

## 11. Lean 4 status and proof plan

The local run used `-DwarningAsError=true`. The final `.lean.log` files list the axiom dependencies. They include only subsets of `propext`, `Classical.choice` and `Quot.sound`.

* `Counts.lean` proves six consequences of the stated integer hypotheses with `omega` and elementary monotonicity. `threeMaps` closes the residual case, `directions` gives the frame count, `stationaryCost` and `twoShifts` handle the three-block point argument, `threeRows` handles the range through nine and `threeParam` handles the final four-row, three-shift inequality.
* `Polar.lean` proves cancellation of the individual derivative scale in a ratio class and the last polarization implication given the two separating tests and linear separation. The spanning premises in Section 7 still need formal proofs.
* `Fixtures.lean` contains 28 closed checks by `decide +kernel`, including the term bounds, lengths and equality of packed XOR expansions with literal packed inputs. `leanfixtures.py` generates the literals. The correspondence between an external byte stream and those literals remains outside these Lean proofs.

A suitable final specification is the implication below. Names here describe proposed definitions.

```lean
theorem movingProducts_sound (T : BinaryTensor) (r : Nat) (w : Chart) :
    checkMovingProducts T r w = true →
    ∀ s ≤ r, ∀ terms : Fin s → BinaryTerm T, expand terms ≠ T
```

1. Give masks an extensional interpretation as functions to `ZMod 2`. Prove XOR, bit tests and pivot elimination preserve span, then rank and canonical restriction correctness. Use explicit lists of echelon rows and a covering lemma for binary planes.
2. Interpret a sparse list in `MvPolynomial (Fin v) (ZMod 2)` and pass to its fraction field. Derive Hasse coefficients from substitution into a second polynomial ring. It suffices to formalize ordinary derivations on the fraction field for the geometric steps. Higher jets are finite polynomial equalities only.
3. Represent each code by a submodule of `Fin s → K`. Use linear maps for diagonal multiplication and the alternating array operator. Prove the generic choices by nonvanishing of a finite product of minors over an infinite field. The square perturbation needs only the constant and linear coefficients of the normalized kernel relation, obtained by clearing a nonzero minor.
4. Isolate the projective-frame lemma, the minor polynomial for a pencil, the support-shortening bound, descent of supported tests and the binary polar argument as separate theorems. Use the checked arithmetic lemmas after translating finite dimensions to integers. This avoids truncated natural subtraction in the budget.
5. Extract an integer tuple from any alleged decomposition and show that the enumeration contains it. Prove rejection sound by induction on the child depth. Keep discovery out of the trusted target. Finally connect the verified byte decoder to this statement and prove the rank-one expansion semantics for the upper checker.

The open formalization work is substantial. In particular neither the projective gluing argument nor the map from a hidden decomposition to a surviving tuple is currently kernel-checked.


## 12. SDT v2 proposal

Reserve a fresh step name `MovingProducts` after MovingSkew, subject to allocation. Leave 35 and 37–41 unchanged. This generalizes the lifted relation argument behind 37 and 40, uses the pencil of 35 geometrically and reuses the transfer and child idea of 39. There is no dependency on a hyperedge oracle or a solver. A future generalization could accept other proved child steps, including 38. The replay here allows only the same rule recursively.

**What is implemented.** The `.sdt` fixtures are canonical, sorted, separator-free JSON research frames. The outer fields are `version=2`, `op="moving-products"`, `cap`, `bind` and `body`. The binding is the lowercase hex SHA-256 of the concatenation of ASCII `sudriter-v2`, three one-byte unpermuted dimensions, the cap as little-endian u64, and row-major input output-masks as little-endian u32. This matches the narrow input binding in `crates/sudriter-cert/src/codec.rs`. The implementation uses the independently supplied tensor for all identities, even after checking the digest. The sizes in Section 1 refer to these JSON files. They require the accompanying checker.

**Proposed production encoding.** Keep the existing SDT v2 header, checksummed zstd frame, transport trailer, canonical unsigned base-128 integers and global resource accounting. Follow the permutation-index convention of 39 and 40. Use a byte tag and permutation index, then the length-prefixed metadata below, then exactly one nested node if a child is specified. Arrays run in the stated row-major order.

| Field | Encoding and meaning |
|---|---|
| `schema n m v L w nu j` | Eight bytes, schema 1, two list lengths, variables, monomials, selected probes, transfers, plane dimension |
| `powers` | $L v$ exponent bytes, zero vector first, distinct tuples |
| `left right` | $(n+m)L$ unsigned mask varints, each bounded by the appropriate oriented input axis |
| `probes` | $w$ distinct nonzero monomial indices as bytes |
| `transfers` | $\nu n$ first-axis mask varints |
| `lower` | One positive varint if $j>0$, followed outside the metadata by a single node at cap `lower - 1` |

The research profile requires dimensions 1–32, cap 0–65,535, list lengths 2–28 within their axes, $1\le v\le7$, $2\le L\le14$, exponents 0–8 and $1\le w<L$. Allow up to eight transfers. Zero child dimension means no child. Otherwise require transfers, $j=1$ or $2$, $j<n$, $L\le7$, $n\le7$ for points and $n\le6$ for two-planes. Depth starts at zero and ends at two. Exhaustive binary freeness uses $b\le12$ when needed. Both research JSON documents are individually limited to 1 MiB at parse time. Production should bound the read and allocations too, use checked dimension products and signed budgets, and charge expanded restrictions to the work limit. A budget exit must leave the cap open.

The child is bound to the reconstructed restriction. For every annihilator basis in reduced row echelon order, form the first slices in row-then-monomial order, retain the first independent subsequence of second columns, and write entries in the first independent output basis. Require all resulting tensors identical. Compute their output drop directly. Never transmit a rank, defect, reason, child multiplicity, generic pivot, conductor, or claim of symmetry as trusted metadata. Refuse noncanonical lengths, high mask bits, duplicate indices and leftover bytes. Failures to establish a premise, including a failed child, cannot certify an exclusion.

## 13. Provenance and recommendation

The baseline for Visualis was Sudriter `a834ec5c5253bf0d0963a57de8f1286861bdc761`. A later read showed `0da2a78709b7d4f657f376afe9737ef06fea0630`. Nodus was `2541d7c363b5608022743290662ab6a8241d5567`. Both repositories were read-only throughout my work. No build, commit or push was performed in either one. `linear.py` adapts small binary and input routines from the earlier ASTRA Frontier kernel. Its controls, SS4 input and models, and rectangular term lists were retained under `inputs/`. The latter record the upstream [MM236](https://github.com/Justus42/matmul-rank-n2m/blob/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/YangBounds/Upper3x2x6.lean) and [MM244](https://github.com/Justus42/matmul-rank-n2m/blob/53e9608398bbeaaa7b9306d5b732f23ff6997171/lean/YangBounds/Upper4x2x4.lean) sources.

Additional positives, including 33 products for MM245 and 47 for MM444, use [AlphaTensor binary factorizations](https://github.com/google-deepmind/alphatensor/blob/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms/factorizations_f2.npz), © 2022 DeepMind Technologies Limited, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The included archive has Git blob `74ca8d8d9db45e59d01a2db8cd974896b6497587`. `prepare.py` reads byte blocks without executing pickle objects, reduces modulo two, transposes the output indexing and packs masks. Some further upper controls are concatenations, reorientations or tensor products. All results are compared with literal binary tensors.

**Integration decision.** Start with the one-variable rectangular and residual tests. They already suffice for the four-row bound and require no child search. The binary equality case and recursive transfer checks should remain separately reviewable. The most useful further target is a constraint on $UD_N$ when it grows by exactly one and $Z=0$. Such a constraint would address the surviving MM245 tuple. Appending a higher jet alone has no demonstrated advantage there.


**Experiment archive.** `experiments.json` indexes 70 Visualis definitions and 140 measurements. There were 67 completed runs and three failed development attempts, all followed by successful corrections. The failures were an early Lean tactic issue, a source-preparation import and the first isolated subprocess harness. A preview pipe also closed early after telemetry and the full output was rerun. The earlier exploratory calculations in `explore/` include discarded assumptions. Only the top-level checker and primary evidence support the report.

All runs used `VISUALIS_SPOOL=/tmp/astra_moving_gen_vis`. After the last run `archive.py` checked each definition and measurement layout, then moved the whole isolated spool into `visualis/` to preserve the pending files and clear the temporary path. A representative definition is `visualis/astra-moving-gen-9bdeb123283a/definitions/00000001.json`. These short runs use start and terminal measurements with per-case elapsed seconds. That replay took 0.163 s plus 0.004 s of telemetry. The local protocol records are preserved. I could not confirm ingestion by the central dashboard because the configured daemon uses another spool and the user service manager was unavailable.

The evidence ZIP includes the report and `MANIFEST.sha256`. `report_check.py` compares the published tables against the original timing and proof records. Regenerating timings in a working copy changes those records.
