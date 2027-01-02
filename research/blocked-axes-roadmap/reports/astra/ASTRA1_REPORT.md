# ASTRA1 | Finite certificates for binary tensor rank

**Decision — implement A first.** Two independent arguments give 20 on MM(2,3,4) and 25 on MM(2,3,5). A third rule, extending B, gives 21 on MM(3,3,3). This closes **four of the seven requested cap tests** in the Python prototype. SS4 remains outside the useful range of these tests.

| Input | Requested caps | A | B | B with C | Newly excluded caps in this exercise | Still open here |
|---|---|---:|---:|---:|---|---|
| MM(2,3,4) | 19 | **20** | **20** | 20 | 19 | — |
| MM(2,3,5) | 23, 24 | **25** | **25** | 25 | 23, 24 | — |
| MM(3,3,3) | 20, 21, 22 | 19 | 19 | **21** | 20 | 21, 22 |
| SS4 | 27 | 20 | 19 | 19 | — | 27 |

Numbers in the three rule columns are **standalone lower bounds**. C adds a premise to B and falls back to B when the premise fails. Only MM(3,3,3) uses the C conclusion. The stated SS4 baseline of 27 remains stronger. A cap \(r\) is excluded exactly when the bound exceeds \(r\). An open test gives no existence claim.

**Scope of the results.** These are proofs on paper with finite data checked by code. The supplied raw SDT research leaves replay in `astra1.py`. They await an SDT decoder extension and Lean formalization. No change was made to Sudriter. “Open” refers to the project targets in the request. The rectangular values are consistent with [Tsyganov, Parkina, Samsonov and Rakhuba](https://arxiv.org/abs/2609.22054) and a stronger result on the binary cube already exists in [Tomar](https://arxiv.org/abs/2610.11823).

**What is proposed here.** A uses two ranks of one array of simultaneous lifts and a finite binary support obstruction. B discovers linear transfers from tensor entries and combines their dimension cost with a recursive charge for output tests confined to a group of terms. C replaces the difficult small-growth and four-support cases by binary incidence checks and projected distance. A builds on the commuting-diagonal dimension argument in [Tsyganov et al., Lemma 2](https://arxiv.org/pdf/2609.22054). B and C build on the conductors, reciprocity, joint symmetrizers and support budgets in [Ivanov's proof notes](https://github.com/AIV5/mmrank21/blob/bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777/docs/proof-notes/rank21-en.tex). The individual background lemmas and benchmark ranks have prior art. The proposed generalizations and finite combinations are the research contribution. Priority is unverified.

## Common notation and field arithmetic

Write \(T:A\times B\to C\) with binary coordinate dimensions \(a,b,c\). Any permutation of the three tensor axes is allowed. Use \(T_u:B\to C\) for the slice at \(u\), and \(T^h:A\to B^*\) for the matrix of the scalar form obtained from \(h\in C^*\). Input labels are in \(A^*,B^*\). Assume a decomposition of length \(s\le r\), after removing zero terms, with labels \(a_i,b_i,w_i\). All restrictions and quotients apply to this same list.

The auxiliary field \(K=\mathbb F_2[t]/(f)\) is a finite binary calculation. Choose the first monic irreducible of prescribed degree with constant term one, in increasing bit order, checking every possible monic divisor up to half degree. Bit \(j\) denotes the coefficient of \(t^j\). All rank checks can use binary matrices by replacing a scalar by its multiplication matrix. The binary rank is the field degree times the \(K\)-rank, by expanding a basis. Only binary decompositions are being excluded. In particular every \(a_i\) is one of \(2^a-1\) nonzero binary labels.

Choose \(L\in A_K\) with binary-linearly independent entries. Thus \(a_i(L)\ne0\). Put
\[
 m(u)_i=a_i(u)/a_i(L),\qquad \beta(x)_i=b_i(x),\qquad
 Wv=\sum_i a_i(L)w_i v_i,\qquad \gamma(h)=W^*h.
\]
Then \(m(L)=1\) and \(T_u x=W(m(u)\beta(x))\). Products of words are coordinatewise. We use the same letter for a word and its diagonal multiplication map. In characteristic two all differences below are sums.

**Finite support lemma.** If a subspace of \(K^s\) is stable under two diagonal words \(S,U\), it splits over their joint value classes. To isolate one class, for each other class choose a distinguishing coordinate word \(X\) from \(S,U\), and multiply the factors \((X-x_{\rm other})/(x_{\rm chosen}-x_{\rm other})\). The resulting multiplier is the indicator of the chosen class. This also proves the one-word version. No spectral machinery is used.

## A. Two ranks of simultaneous lifts

**Universal theorem.** Choose masks \(L,P,Q,Z_1,\ldots,Z_l\), a subspace \(Y\le B_K\) of dimension \(m\), and maps \(X_j:Y\to B_K\). Require that \(T_L,T_P,T_Q\) vanish on \(Y\), that \(y\mapsto(T_{e_i}y)_i\) is injective there, and that \(T_L X_j=T_{Z_j}|_Y\). Write \(V_j=T_{Z_j}Y\), \(V=\sum_jV_j\), \(d=\dim\operatorname{span}T(A,B)\). Compute
\[
\begin{aligned}
 g&=\operatorname{rank}\big[(u,v)\mapsto
 (T_PX_ju+T_QX_jv\bmod V_j)_j\big],\\
 g'&=\operatorname{rank}\big[(y_j)_j\mapsto
 (\sum_j T_PX_jy_j,\sum_j T_QX_jy_j)\bmod (V\oplus V)\big].
\end{aligned}
\]
Partition nonzero binary labels by \((a_i(P)/a_i(L),a_i(Q)/a_i(L))\). Set the separation flag if for every class \(G\) the slices at a basis of \((\operatorname{span}G)^\perp\) have joint kernel zero on \(Y\). This optional check has a precise consequence below.

The rank is at least \(d+m+\min h\) over nonnegative integers satisfying
\[
\begin{gathered}
 0\le p\le\min(m,2h),\quad 0\le q\le\min(h,2p),\quad p\le 2q,\\
 g\le q+l(2h-p),\qquad g'\le h+lp,\\
 \text{separation and }p<m\quad\Longrightarrow\quad q<2p .
\end{gathered}
\]
One can stop at \(h=2m\), since \(p=m,q=2m\) then satisfies the rank constraints by the dimensions of their domains.

**Proof.** Set \(H=\ker W,\ J=\beta(Y)\subset H,\ D=H/J,\ h=\dim D\). The injectivity test gives \(\dim J=m\) and \(s\ge d+m+h\). Put \(S=m(P),U=m(Q)\). They send \(J\) into \(H\), defining \(\sigma,\tau:J\to D\). Let \(p\) be the rank of the vertical stack and \(q\) that of the horizontal concatenation. Their elementary dimension bounds are the first line above.

Maps \(R_S,R_U:D\to C_K\) given by \(WS,WU\) are well defined. The map \((R_S,R_U)\) on \(D\oplus D\) kills the \(p\)-dimensional image \((\tau,\sigma)J\), by commutativity. Its rank is at most \(2h-p\). For each \(j\), let
\[
 \xi_j(y)=[\beta(X_jy)+m(Z_j)\beta(y)]\in D,\quad
 F_j([v])=Wm(Z_j)v\bmod V_j .
\]
The lift identity makes \(\xi_j\) well defined. Modulo \(V_j\), the first output is \(T_P X_jy=R_S\xi_j y+F_j\sigma\beta(y)\), with the corresponding identity for \(Q\). In the first array the \(F_j\) terms factor jointly through the horizontal image of dimension \(q\). The other terms cost at most \(l(2h-p)\). In the second array the \(R\) terms factor through \(\sum_j\xi_j y_j\) of dimension at most \(h\), and the rest cost at most \(lp\).

Finally put \(F=\ker\sigma\cap\ker\tau\). If \(q=2p\), the kernel of the horizontal map equals \(F\oplus F\) by dimension. For \(v\in F\), \(Uv,Sv\in J\), and \((Uv,Sv)\) is in this kernel. Thus \(F\) is stable under both words. A nonzero \(F\) would contain a nonzero \(\beta(y)\) confined to a single class. All slices annihilating the class would kill \(y\), contradicting separation. This proves the last line.

| Input | \(d,m,l\) | \(g,g'\) | Classes | Largest binary class span | Minimum \(h\) |
|---|---|---|---:|---:|---:|
| MM234 | 12, 4, 1 | 8, 4 | 49 | 2 | 4 |
| MM235 | 15, 5, 1 | 10, 5 | 49 | 2 | 5 |
| MM333 | 9, 6, 2 | 12, 3 | 469 | 3 | 4 |
| SS4 | 16, 3, 2 | 3, 2 | 913 | 6 | 1 |

All four separation checks passed. For the two rectangular inputs the axis order is \((0,2,1)\). Over degree six the masks \(L,P,Q,Z_1\) are respectively \((1,4,16,2,8,32),(0,1,0,0,2,0),(0,0,1,0,0,2),(1,4,16,0,0,0)\). The columns of \(Y\) are \((t e_i,e_i)\), with lifts \((t e_i,0)\). At cap 24 the second rectangle has \(h\le4\), so \(10\le q+2h-p\) forces \(p=2,q=4\). Separation excludes equality. At cap 19 the first rectangle has \(h\le3\), giving \(g\le7\). The single-lift scalar threshold in these examples agrees with the known rectangular bound. Multiple lifts and the second orientation of the array are meaningful on other inputs.

## B. Transfer of output tests and coupled substitution

**Universal theorem.** Use two or three masks \(u_i\) starting with \(L\). Assume the \(B,C\) modes are concise, meaning their coordinate tests inject into the corresponding bilinear forms. Let \(M=\langle m(u_i)\rangle,\ Y=\bigcap_i\ker T_{u_i},\ y=\dim Y,\ J=\beta(Y),\ N=\gamma(C_K^*)\). For a word space \(V\) define the conductor \((V:M)=\{v:Mv\subseteq V\}\). Set
\[
 D=(N:M),\quad E=MD,\quad Z=(J:M),\quad (d,e,z)=(\dim D,\dim E,\dim Z).
\]
Here \(MD\) denotes the span of products. For \(k=2,3\) masks the following conditions are necessary.
\[
\begin{aligned}
 &d\le e\le c,\quad z\le y,\\
 &k=2:\quad d\ge 2c+y-r,\\
 &k=3:\quad d+z\ge 3(c+y)-2r.
\end{aligned}
\]
For \(k=3\), if the three vectors \(T_{u_i}x\) are independent for every **binary** nonzero \(x\in B\), strengthen to \(z\le\max(0,y-2)\).

Define \(H(h)=(T_{u_i}^*h)_i\in(B_K^*)^k\). A transfer is a tuple of masks \(q_i\) for which \(T_{q_i}^*=F T_{u_i}^*\) for one linear map \(F:B_K^*\to B_K^*\) shared across \(i\). For \(n>0\) transfers require that \(H\) and all their transferred maps together have rank \((n+1)c\) by concatenating columns. Then
\[
                         r\ge c+n e .
\]
With zero transfers use \(r\ge c\). The verifier tests the existence of \(F\) by preservation of all linear relations among the columns. Search solves for the tuples by elimination.

**Proof of the dimension conditions.** We have \(MJ\perp N\). For two masks \(N+SN\subseteq J^\perp\) and \(\dim(N+SN)=2c-d\). For three, the map \(V^3\to(K^s)^2\) sending \((a,b,c')\) to \((b+Sa,c'+Ua)\) has kernel of dimension \(\dim(V:M)\). The images for \(J,N\) are orthogonal under the nondegenerate pairing \((x,y),(x',y')\mapsto x\cdot y'+y\cdot x'\). The terms in \(SU\) cancel, all others vanish by \(MJ\perp N\). This gives the claimed sum.

The binary test makes multiplication by every nonzero mask combination injective on \(\beta(B_K)\). Otherwise take a nonzero binary component of its input in a binary basis of \(K\). Its word has support inside the original one, so the same mask kills this binary input, impossible.

We use a small growth lemma. If \(\dim V'= \dim(MV)\le\dim V+1\) for \(V\ne0\), some nonzero \(v\in V\) has \(\dim Mv\le2\). For zero growth use the support lemma. For growth one write the two maps from \(V\) to \(V'/V\) as linear forms times one generator. If dependent, a nontrivial combination of \(S,U\) preserves \(V\). Splitting by that word gives a vector supported on a line of ratio pairs. If independent, \(SU=US\) modulo \(V'\) forces both images of the extra generator into \(V'\), making \(V'\) stable. In this last case either \(V\) meets a single class nontrivially or a linear combination of vectors from two classes lies in the hyperplane \(V\). Either way \(\dim Mv\le2\). Applied to \(Z\) this contradicts injectivity unless \(Z=0\) or \(\dim MZ\ge z+2\).

For the transfer cost use \(\Pi(v)_i=\sum_j b_j m(u_i)_j v_j\), so \(\Pi(\gamma(h))=H(h)\). For \(x\in D\), define \(h_i\) by \(\gamma(h_i)=m(u_i)x\). Commutativity gives \(T_{u_j}^*h_i=T_{u_i}^*h_j\). Hence \(\Pi(m(q_j)x)_i=F T_{u_j}^*h_i=F T_{u_i}^*h_j\). These columns supply \(e\) independent dimensions for each transfer, disjoint from one another and the original \(c\).

**Coupled substitution at equality.** For any binary label subspace \(G\le A^*\), let \(t_G\) count the positions with \(a_i\in G\). Write \(P_G\) for the tensor restricted to \(G^\perp\) on the first input, \(L_G\) for a certified lower bound on it and \(H_G=\{h:T^h|_{G^\perp}=0\}\) of binary dimension \(s_G\). Let \(\delta_G\) be the dimension of output tests supported entirely on those positions. Then
\[
 b_G(\delta_G)\ \le\ t_G\ \le\ r-L_G-s_G+\delta_G .
\]
Here \(b_G(j)\) is the minimum over \(j\)-spaces in \(H_G\) of the maximum of \(j\) and the two joint matrix support dimensions. The lower inequality counts the factors needed on the inside. On the outside the restricted words from \(H_G\) give \(s_G-\delta_G\) independent relations among the projected rank-one products. Selecting a basis of these products and recombining output coefficients gives the upper inequality. Actual supported test spaces are defined over the binary field since rescaling word coordinates by nonzero scalars preserves zeros.

When \(d=e\), \(D\) is stable. Split it by all joint value classes. Each class has a binary span \(G\) containing precisely the labels in that class among nonzero binary vectors, by the linear ratio equations and the choice of \(L\). Therefore \(d\le\sum_G\max\delta_G\), using all the occupancy inequalities above. Empty feasible sets give an immediate contradiction.

On MM234 the parameters are \(c=12,y=4,n=1,z\le2\). At 19 this requires \(d\ge8\) and \(e\le7\). On MM235 they are \(15,5,1,z\le3\). At 24 one needs \(d=e=9\). Only seven groups have nonzero \(H_G\). Each has \(s_G=5\), costs \(0,2,4,6,8,10\), and \(L_G=18\) by the two-mask transfer rule with \(c=10,y=5,n=1\). Thus \(2\delta_G\le1+\delta_G\), giving at most seven dimensions. This argument uses neither A nor a stored rank table.

## C. Binary support obstruction for the three-mask case

**GO for a separate proof module.** This extension of B is more involved. The following is the complete sufficient test used in `geometry`. The numbers 3 and 6 below are local dimensions of a transfer system. The test only inspects the input tensor, masks, verified linear maps and finite subspaces. No multiplication identities, named symmetry groups, multiplication parameters or lists of admissible labels enter the checker.

### C1. Force a conductor with growth at most one

Assume B with three masks, the binary injectivity condition, \(y=6,\ n=2\), and
\[
 3(c+6)-2r\ge5,\qquad r\le c+11,\qquad r<2c+3 .
\]
Require the entries of all \(H(h)\) to span a three-space \(X\le B_K^*\), and \(X,F_1X,F_2X\) to form a direct sum of dimension nine. In a basis of \(X\), represent \(H(h)\) by a \(3\times3\) matrix with row \(i\) giving the coordinates of \(T_{u_i}^*h\). Write \(C\) also for such a matrix locally, and \(\mathcal E=H(\gamma^{-1} E)\). The annihilator \(Y\) of \(X\) identifies with \(3\times2\) matrices by evaluating \(F_1X,F_2X\) on a vector. This is an isomorphism by the direct sum condition.

Write the three masks as \(P_1,P_2,P_3\), starting with \(P_1=L\). For a column \(u\in K^3\) put \(m_u=\sum_i u_i m(P_i)\). For \(x\in D,\ v\in Z\) let
\[
 C_x(u)=H(\gamma^{-1}(m_u x)),\qquad B_v(u)=\text{matrix of }\beta^{-1}(m_u v)\in Y .
\]
For \(v\ne0\) the map \(u\mapsto B_v(u)\) is injective, and conversely for \(u\ne0\). The following identities hold for all \(u,w\).
\[
 w^\top C_x(u)=u^\top C_x(w),\qquad
 C_x(u)B_v(w)=C_x(w)B_v(u),\qquad
 w^\top C B_v(u)=u^\top C B_v(w)\quad(C\in\mathcal E).
\]
The first is B's reciprocity identity. For entry \((i,j)\) of the second, pair \(m_u x\) and \(m_w v\) against the word of transfer mask \(q_i^{(j)}\). The expression is unchanged on switching \(u,w\). Apply the first two identities successively to \(C=C_x(t)\) to obtain the third, then use linearity.

**Pair obstruction.** If \(v_1,v_2\in Z\) make
\[
 (C_1,C_2)\mapsto \big[u\mapsto C_1 B_{v_1}(u)+C_2 B_{v_2}(u)\big]
\]
injective on \(H(C_K^*)^2\), then \(r\ge 2c+3\). Indeed, a zero word \(\sum_i\gamma(h_i)v_i\) gives a zero value of this map with \(C_i=H(h_i)\) by multiplying by \(m_u\) and testing against each transfer mask. The words thus span \(2c\) dimensions in \(M^\perp\). This contradicts the cap. A sufficient case is one \(B_{v_1}\) with a zero second column and invertible first column and a \(B_{v_2}\) with invertible second column, after a common column basis change. Here a column is a linear map in \(u\).

**Dimension conclusion.** Necessarily \(d\ge3,\ e-d\le1\). Here is an elementary derivation including the exceptional cases. B gives \(z\le4,\ d+z\ge5,\ e\le5\), hence \(d\ge1\).

1. Suppose \(z\ge3\). If a nonzero \(C\in\mathcal E\) has \(u^\top C=0\) with \(u\ne0\), then \(CB_v(u)=0\) for every \(v\). Thus \(z\le2(3-\operatorname{rank}C)\), so every nonzero singular member has rank one. An invertible \(C_0\) cannot coexist with a rank-one \(C\). Choose \(w,t\) with \(0\ne w^\top C=t^\top C_0\). For all \(u^\top C=0\), symmetry gives \(u^\top C_0B_v(t)=w^\top C B_v(u)=0\). This leaves only two dimensions for \(v\).
2. If all members are singular, their rank-one matrices share a left or a right factor. Indeed, the sum of two with independent factors on both sides has rank two, and mixing the two ways of sharing also produces such a pair. With common right factor and \(e\ge2\), symmetry forces this row to annihilate every \(B_v(u)\) since its evaluation would have to be proportional to two independent forms of \(u\). This gives \(\dim MZ\le4\), contradicting \(\dim MZ\ge z+2\). With common left factor and \(e\ge2\), choose nonzero \(u\) perpendicular to it. Then at least two independent rows annihilate every \(B_v(u)\), so \(z\le2\). If \(e=1\), then \(d=1,z\ge4\). For the two-space \(M_0\) perpendicular to the left factor, \(M_0Z\) lies in a four-space. But \(\dim M_0Z\ge z+1\). Each nonzero multiplier injects on \(Z\), and at a coordinate where some product is nonzero choose one multiplier vanishing there and one nonvanishing. Their images differ.
3. If all nonzero members are invertible, evaluation by any nonzero row gives \(e\le3\). For each \(x\ne0\), \(u\mapsto C_x(u)\) is injective by the first identity, since a nonzero kernel row would kill every member of that family. Thus \(e=3\). If \(d\ge2\), the small growth lemma applied to \(D\) gives a nonzero \(x\) with \(\dim Mx\le2\), impossible. So \(d=1,z\ge4\). Every column map of every \(B_v\) is either zero or invertible. If it vanishes at \(u\ne0\), symmetry and \(u^\top\mathcal E=K^{1\times3}\) force it to vanish everywhere. Some second column is nonzero, since otherwise evaluation at fixed \(u\) gives \(z\le3\). The space of second columns has dimension at most three by evaluation at a nonzero \(u\). Choose \(v_1\ne0\) in its kernel and \(v_2\) outside. The pair obstruction applies. This finishes the exclusion of \(z\ge3\).
4. Suppose \(z=2,e=5\). For every nonzero \(v\) the two column matrices \(A,B\) of \(B_v\) have trivial common kernel and both \(CA,CB\) are symmetric for all \(C\in\mathcal E\). They must be proportional. To see this, write \([k]_\times\) for the alternating matrix of cross product with \(k\), with zero diagonal also in characteristic two. The trace pairing shows that the image of \((k,l)\mapsto A[k]_\times+B[l]_\times\) has dimension at most four, since it is annihilated by \(\mathcal E\). The kernel therefore has dimension at least two. Multiplying its equation by \(k\) and \(l\) gives \(k\times l=0\) by the common-kernel condition. The rank-one-space argument in step 2 gives either a fixed column direction, putting \((k,0),(0,k)\) in the kernel for some \(k\ne0\), or a fixed ratio \((k,l)=(a t,b t)\) for at least two independent \(t\). The first makes \(A,B\) kill a common plane. The second forces \(aA+bB=0\), because the images of the two cross-product matrices span three dimensions. Thus \(B_v(u)=L_v u f_v\) with \(L_v\) invertible and \(f_v\) a row of length two. Some two \(f_v\)'s are independent since \(\dim MZ\ge4\). They give the pair obstruction.

It follows that \(z\le2\), and \(z=2\) implies \(e\le4\). Together with \(d+z\ge5\) and \(e\le5\), this proves the dimension conclusion.

### C2. Finite premises for supports

Use the projective point of \((a_i(L),a_i(P),a_i(Q))\) for each possible binary first label, with the first coordinate normalized to one. For each nonzero **binary** output test \(h\) with rank-one \(H(h)=p t^\top\), use projective directions \(p,t\) and the two binary supports \(A_h,B_h\) of \(T^h\). Check the following.

* Both supports have dimension three. \(A_h\) equals the binary span of the label class of \(p\). \(B_h\) depends only on \(t\). Every label class outside the listed \(p\)'s has binary span dimension at most one. For each listed support on either side certify \(t_G\le3,\ \delta_G\le1\) and \(t_G=3\Rightarrow\delta_G=1\) by B's coupled inequalities.
* List the two-spaces in \(K^3\) generated by two distinct listed \(p\)'s or equal to the column space of a rank-two \(H(h)\). For each, take the binary span \(G\) of **all** labels with projective point in that two-space. Check \(t_G\le7,\ \delta_G\le2\). Two distinct listed points there have combined first support dimension at least six. Every nonzero \(h\in H_G\) outside the rank-one list has \(\operatorname{rank}T^h\ge6\). On the right, for each two-space generated by two \(t\)'s, take the sum of all listed right supports in it and check the same occupancy bounds.
* For every four tests from the rank-one list such that every triple is independent on both sets of directions, perform the rectangle check in C4.

**Finite proof of the two-space capacities.** With \(b=r-L_G-s_G\), certify length at least \(b+4\) on every binary three-subspace of \(H_G\). If \(\delta_G\ge3\), kill \(\delta_G-3\) independent positions by restricting that supported test space to their common kernel. This gives \(t_G\ge \delta_G-3+b+4\), contradicting B. For each three-subspace let \(a',b'\) be its joint support dimensions. Use their maximum, half the sum of the three ranks of any two-subspace rounded up, or \(a'-a_0+b_0\) and the reversed version for any two-subspace of support dimensions \(a_0,b_0\). The half-sum follows since a binary coordinate is active zero or twice. For the last inequality choose \(a'-a_0\) term labels independent modulo the first support of the two-subspace and quotient by their span. Its first support embeds, so its opposite support still requires \(b_0\) terms. The checker enumerates all pivot patterns and free bits. These are small local numeric checks.

### C3. Growth one is impossible under the finite premises

If \(e=d+1\), the two displacement forms from \(D\) into \(E/D\) cannot be independent. Independence would make \(E\) stable, hence \(E\subseteq (N:M)=D\). A nontrivial combination of \(S,U\) preserves \(D\). Split by its values, which are projective lines in the normalized chart. Each part of \(D\) and its \(M\)-multiple have disjoint support from the other parts. Exactly one line gains a dimension.

Choose \(x\) in the growing part for which \(\dim Mx=2\). Such an \(x\) exists since otherwise every vector there is multiplied into its own span. Its active points span that two-space. The sum of the column spaces of \(C_x(u)\) is exactly this two-space. Indeed, \(w^\top C_x(u)=0\) for every \(u\) iff \(C_x(w)=0\), by reciprocity, iff \(m_w x=0\). Every output test supported on this line has compressed columns in it, directly from \(T\). These tests have a binary basis since support equations are binary after cancelling the nonzero rescalings. Therefore the line was listed in C2, by a rank-two test or two distinct column directions.

Consequently the growing part of \(D\) has dimension one and its \(M\)-multiple fills the two-dimensional space of tests supported on the line. There is no nonzero test supported on a single point there, since it would belong to this same one-dimensional conductor part and be stable. Hence each listed point there has at most two terms.

Now the nonzero coordinates of the two-dimensional test space have at most three projective types, because it has a binary basis up to coordinate rescaling. In the description \(Mx\) those types are exactly the active points of \(x\). The first support of the test space has dimension at least six by C2. Each listed point contributes at most two dimensions and each unlisted point at most one. Thus there are three listed points with two terms each and all six first labels are independent. In the two-dimensional binary test space each of its three nonzero words now has weight four. All three tests must be on the rank-one list. Their compressed columns jointly span a plane, so their right factors are proportional by the rank-one-space argument. They share the same right support. Independence of the six first labels implies each active right label lies in that support, by extracting its coefficient with a dual linear form. Six positions in a support of capacity three is impossible.

### C4. Stationarity, three tests and four tests

We have \(e=d\). Split \(D\) over points. Each nonzero part supplies a binary test with compressed rank one and hence exactly three positions by C2. Its two sets of term labels are bases of its two matrix supports, since the rank is three. Each part has dimension one. Distinct parts have disjoint position sets, and the right directions are distinct by the capacity three check. Every triple of directions on either side is independent by the capacity seven check.

If \(d=3\), then \(z=2\). Take the three tests \(p_i t_i^\top\), and columns \(u_j\) with \(p_i^\top u_j=\delta_{ij}\). For each point conductor vector \(x_i\), \(C_{x_i}(u)\) is a fixed nonzero multiple of \((p_i^\top u)p_i t_i^\top\). The second identity in C1 implies \(t_i^\top B_v(u_j)=0\) for \(i\ne j\). Thus \(B_v(u_j)=s_j f_j(v)\) where \(s_j\) is dual to the three rows \(t_i^\top\) and \(f_j\) is injective by the binary injectivity condition. A basis of \(Z\) gives two independent rows for each \(j\). Evaluating the pair obstruction at the three \(u_j\)'s forces \(C_1s_j=C_2s_j=0\) for all \(j\), a contradiction.

For \(d\ge4\) select four such tests. In all 16 ways assign each support pair to its first or second side. On both inputs restrict to the annihilator of the sum assigned there. This kills the same twelve terms in every resulting rectangle. Retain rectangles for which every nonzero matrix in the **image** of the output contraction map has rank at least three, checked by enumerating that image. Let \(D_0\) be the joint rank of the retained maps on output tests. A complement of their common kernel gives a binary code on the remaining \(n=r-12\) positions of dimension \(D_0\) and distance at least three. Shorter lists may be zero padded. Indeed, a nonzero test on the complement produces rank at least three in some rectangle, hence uses at least three remaining positions. The required finite rejection is \(n<0\) or
\[
                       (n+1)2^{D_0}>2^n ,
\]
by disjoint radius-one balls. This completes the proof of C.

**Observed cube data.** The masks had degree nine. The first was \((482,455,281,91,182,219,220,440,229)\), followed by \((0,0,0,1,2,8,0,0,0)\) and \((0,0,0,0,0,0,1,2,8)\). The 511 first labels gave 462 singleton classes and seven classes of size seven. An initial mask choice merged extra labels. The final checker explicitly rejects such unlisted classes of span greater than one. There were 49 rank-one tests, seven points on each side, 14 point projections with \(L_G=15,s_G=3\), and 14 plane projections with \(L_G=9,s_G=6\). Each latter check covers 1,395 three-subspaces. Among 4,704 admissible triples and 1,176 admissible quadruples, every quadruple gave \(D_0=5,n=8\), hence \(288>256\). The residual calculation reused 65 distinct pairs of binary subspaces. For cap 21 already \(3(c+6)-2r=3<5\), so this proof stops at 20.


## Measurements and negative controls

Single-process CPython 3.14.4 on the local CPU, monotonic wall time in ms, one final run, no averaging. Search includes orientation and proposal generation. Replay in this table includes encoding a fresh raw leaf and checking it. C search is incremental to B. The combined cube search took 857.86 ms. One strongest leaf per independent rule and input is saved.

| Input | A search / replay | B search / replay | C extra search / full replay | Raw leaf bytes A / B / C |
|---|---:|---:|---:|---:|
| MM234 | 16.91 / 3.42 | 36.78 / 4.75 | fallback | 316 / 192 / — |
| MM235 | 27.23 / 4.66 | 225.57 / 57.44 | fallback | 392 / 954 / — |
| MM333 | 99.34 / 63.84 | 258.42 / 8.80 | 599.44 / 504.94 | 604 / 314 / 2,781 |
| SS4 | 132.92 / 108.31 | 13.55 / 0.43 | fallback | 492 / 196 / — |

Each lower bound was compared with **every requested cap** in `bench.json`. A proof against 24 also excludes 23 by monotonicity. The three ordinary products and the symmetric upper-triangle product were matched entry by entry with the four files from Sudriter. SS4 uses the upper-triangular entries of each symmetric matrix in row order and output bit \(4i+j\).

* **SAT controls.** All three paths gave zero false UNSATs at 20, 25 and 23, also at 32 for SS4. Before checking caps, XOR of the explicit rank-one triples was required to equal each input entry. Binary models for the two rectangles came from [Lille 234](https://fmm.univ-lille.fr/2x3x4.html) and [Lille 235](https://fmm.univ-lille.fr/2x3x5.html). The 235 parameter vector in order \(a_{11},a_{12},a_{21},a_{22},a_{31},a_{32}\) is \((1,0,0,1,1,1)\). The other two models came from `research/shared-products/profiles.rs` and `tests/ss4-model.json`. All four converted lists are embedded in the prototype. The optional conversion script is separate from replay.
* **Random planted.** 100 independent draws with seed 2776236289, dimensions 2 through 6, 1 through 11 sampled positions, including repeated, zero and coordinate-restricted cases. A further 64 with seed 310958 have shape \(4\times7\times2\) and 8 through 15 positions. All **492** rule versus planted-length comparisons passed. Planting certifies an upper bound only. A returned a positive bound on 7 and 41 cases respectively, B on 48 and 63, with the same counts for B plus C. On 32 of the extra cases both lift ranks were positive. These denominators matter because many random tensors give no such witness. The genuine C branch also replayed at 21 after independent coordinate permutations of all three axes of the 23-term model.
* **Small exact oracle.** BFS with all 63 rank-one generators reached all 4,096 binary \(3\times2\times2\) tensors. Testing 256 sampled tensors against their exact distances gave zero false cuts on all paths. B and B plus C attained 193 exact ranks each. A attained none on this sample.
* **Replay.** Nine raw leaves accepted. All **70** corruption and wrong-cap attempts rejected, including validly rebound wrong caps, a repeated axis, a zeroed normalization coordinate, a dependent \(Y\), and missing children where applicable. These are soundness checks on an implementation. The general proof is essential.
* **Arithmetic cross-check.** The five leaves that advance the requested caps passed an alternative rank calculation on 3,066 distinct extension matrices using binary scalar expansion and pivot elimination. The inverse table and multiplication by basis elements were also checked. This shares the witness traversal and is a check of the rank arithmetic, with no claim of an independent formal proof.

**Search scope.** The generator groups coordinate slices by equality of kernel and image and tries coefficients with distinct degree-two powers, ordinary powers and low-rank binary chords. The candidate rules get no problem name or tabulated MM bound. Proposals are incomplete and basis sensitive. The prototype tries masks on axes of dimensions up to ten. The finite theorem has no such dimension cutoff. SS4 produced \(m=3,g=3\) in A and zero extra transfers in B. C's stronger premises fail there. **No-go** for these witnesses on SS4 cap 27 and cube caps 21–22.

## Witness and Lean 4 plan

The scratch artifacts in `witnesses/` are **uncompressed research extensions** of the narrow SDT v2 inner record. The current production decoder does not recognize these private bytes. No opcodes have been reserved. All displayed integers in the following byte layout are unsigned.

```text
"SDT" 02 01 | input_binding[32] | leaf_tag | uleb128(body_bytes) | body
input_binding = SHA256("sudriter-v2" || a:u8 || b:u8 || c:u8 ||
                       cap:u64le || row_major_output_masks:u32le[])
leaf_tag = F1 (A), F2 (B), F3 (C)
```

The payload is compact ASCII JSON with sorted keys, exact re-encoding required. Raw replay limits the record to 1 MiB. Integers representing extension elements are bit masks in the stated polynomial basis. `perm` lists the original axis indices in the proof order. `degree` and `masks` fix the auxiliary arithmetic and slice list. The fields below are exhaustive for these prototypes.

* A adds `Y` as a list of basis columns, `lifts` as pairs of a mask and its lift columns, and `separate` as a request to check all classes. No numerical ranks are trusted.
* B adds `transfers` as a list of mask tuples and `free` as a request to verify binary injectivity. Optional `children` supplies one two-mask proof or null per group with nonzero \(H_G\), in order of first appearance while scanning binary labels from 1 upwards. Missing all children gives only the basic inequality. Group projections use the binary annihilator and retain independent coordinate slices, cycling over all three axes.
* C adds `cap` for the dimensional and support checks and `pts` for the two ordered lists of point projections, first A then B, sorted by normalized projective tuple. Each record contains `sub`, a transfer certificate or null, and optional `order`, an explicitly checked first-coordinate permutation applied also to \(G\). All lines, three-subspaces, support combinations and residual rectangles are regenerated. A reordering only affects the choice of quotient basis.

**Zero-trust implementation plan.** Bind the semantic theorem to the tensor and cap provided to Lean. The digest is useful for file integrity. Mathematical validity depends on checking the data against the actual tensor. Reject malformed, truncated or over-budget data and return no cut when discovery fails.

1. Prove a finite-field mask lemma for every binary decomposition using `Fin s → K` with pointwise product, linear maps for \(\beta,W,\gamma\), and the class indicators above. Instantiate the finite extension by checked polynomial arithmetic or replace field rank calculations by binary multiplication blocks with a scalar-expansion lemma. Boolean tables and integer inequalities should be reflected through proved correctness lemmas.
2. For A, define the quotient \(H/J\) and induced maps using `Submodule.liftQ`. Apply rank-nullity to the vertical and horizontal maps. Prove the two rank upper bounds by image inclusions in sums of ranges. Formalize the \(q=2p\) implication by kernel inclusion and equal finite dimension. Finish the small integer feasibility check with a verified finite loop or `omega` after fixing \(l\).
3. For B, define the conductor as an intersection of preimages. Prove the orthogonality identity by expanding finite sums. Derive transfer existence by kernel inclusion for the paired column maps, then use injectivity of the concatenation to add dimensions. The quotient cost follows by restricting the output code, computing the kernel and choosing a basis of projected products. Prove completeness of the RREF enumeration or verify the minima by finite quantification over independent tuples.
4. For C, split off the abstract \(3\times3\) identities and prove the rank-one-space lemma, the alternating three-coordinate identity by entry expansion, the growth lemma and the pair obstruction. In a separate finite module prove that every relevant growing line is generated by a rank-two test or two point directions. The three binary types come from the three nonzero columns in \(\mathbb F_2^2\). Use finite sets for the rectangle assignments and prove the ball count by injectivity of adding a weight-at-most-one error. This gives a route to `verify T r bytes = true → r < tensorRank T`. No unchecked numerical assertion, solver output, eigenvalue computation or Jordan decomposition is needed.

## Reproduction and evidence

Run from the supplied directory with Python 3.11 or later and assertions enabled. `astra1.py` uses the standard library. The installed Visualis validator is used if present. The stored benchmark inputs permit replay without the repository, network or Sudriter executable. The last two commands use `audit.py` alongside `astra1.py`.

```sh
export VISUALIS_SPOOL=/tmp/astra1_vis
python3 -B astra1.py bench
python3 -B astra1.py plant
python3 -B astra1.py small
python3 -B astra1.py replay
python3 -B audit.py stress
python3 -B audit.py expanded
```

The reference checkout at input collection was `93ed07960ba83549f98ec2d2289410092e49b38e`. The checkout advanced during the session. All evidence uses the saved input bytes. No repository files were written and no commit or push was run. All experiments, including early trials, wrote validated definitions and immutable status records to the requested isolated spool. Central dashboard receipt was not confirmed. The final benchmark emitted 5,618 bytes with 3.71 ms spent publishing and validating records during the run, measured separately from rule times.

| Evidence | Visualis experiment ID |
|---|---|
| `bench.json` | `astra1-b893a1a70b0e4b7a920f18515f180802` |
| `plant.json` | `astra1-b18a151c5d2541f2afc2cc2cbdef207d` |
| `small.json` | `astra1-9915923bd8ea47db84c2b499b548a5a4` |
| `replay.json` | `astra1-912e1289d9e14f8fa6e18fab97de8373` |
| `stress.json` | `astra1-a3457caae71d40a9a93e76c7010f052a` |
| `expanded.json` | `astra1-c3c7b2b1e1ab477d8bd1aea7b913ef28` |

**Implementation order.** A has the shortest proof path to both rectangular results. B supplies an independent check and the projected results needed by C. C is worthwhile for cube cap 20 if the larger formalization is acceptable. For the other three caps these experiments give no evidence for adopting a new terminal rule.
