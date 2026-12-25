# The index of the CM traces, a positive inverse system and two Eisenstein residues

Use the assumptions of the [ordinary calculation](ordinary-witness.md), including the finite unit comparison, the calculation of the actual linear coefficient and the integral marked local complexes there. The curve and base are
```math
E:y^2=x^3+x^2-25x+39,\qquad K=\mathbb Q(\sqrt{-151}).
```
The tower is the **pure** anticyclotomic $`\mathbb Z_5`$-extension in that note. Denote its layers by $`K_n`$, its groups by $`G_n=\langle\gamma\rangle`$, their orders by $`d_n=5^n`$, and put $`v=\gamma-1`$. Write
```math
M_n=E(K_n)/\mathrm{torsion},\quad V_n=M_n\otimes\mathbb Z_5,\quad
 \Lambda_n=\mathbb Z_5[G_n],\quad N_n=\sum_{g\in G_n}g.
```
Use the absolute canonical logarithmic $`x`$-height $`H`$ and its polarization $`B`$ on every field. The notation $`\operatorname{Reg}_n`$ refers to the determinant on $`M_n`$ in this convention.

Let $`Z_n\in M_n`$ be the trace to $`K_n`$ of the CM orbit point of conductor $`5^{n+1}`$. Use compatible choices of the CM points down the ordinary branch. We use the usual Hecke norm relation and the vanishing of the conductor-one trace modulo torsion. The latter follows as in [`mixed-1088.md`](mixed-1088.md) §3 from the central specialization at every depth. Thus $`Z_0=0`$ by the two horizontal isogenies at the split prime 5, and, setting $`Z_{-1}=0`$,
```math
\operatorname{Tr}_{n/n-1} Z_n=a Z_{n-1}-Z_{n-2},\qquad a=a_5=-4.      \tag{1}
```
In fact after the first step the five descending neighbors and the one ascending neighbor give (1). The trace over the prime-to-five subgroup has the same degree $`4h_K=28`$ at every conductor $`5^j,\ j\ge1`$. At $`n=1`$ the ascending term is four times the conductor-one trace and is zero. Constants from the modular parametrization are torsion.

Take $`\alpha=-2+i\in\mathbb Z[i]`$, with the embedding into $`\mathbb Z_5`$ for which $`\alpha`$ is a unit. Then $`\alpha+\bar\alpha=a,\ \alpha\bar\alpha=5`$. Put
```math
W_n=Z_n-\alpha^{-1}Z_{n-1},\qquad X_n=\alpha^{-n}W_n .
```
The same formulas work at the complex and ordinary embeddings. In particular $`\operatorname{Tr}_{n/n-1}W_n=\alpha W_{n-1}`$ and $`X_n`$ is norm compatible. Every displayed CM point has zero trace to $`K`$.

Here are the index conclusions for $`n\ge1`$.
```math
\begin{aligned}
 \mathbb Z_5[G_n] Z_n&=v V_n=\mathbb Z_5[G_n] X_n,\\
 V_n/(V_0+v V_n)&\simeq\mathbb Z/5^n,\qquad
 [\ker(\operatorname{Tr}_{n/0}:V_n\to V_0):vV_n]=5 .
\end{aligned}                                                        \tag{2}
```
There is a unique norm-compatible $`A_n\in V_n`$ with $`v A_n=X_n`$. Its initial term $`\beta=A_0`$ satisfies
```math
\beta\in 5V_0\setminus25V_0,\qquad v_5(\log_w\beta)=2.             \tag{3}
```
The argument gives a projective positive kernel at the complex embedding as well. Its trivial Fourier coefficient vanishes. The arithmetic content of lifting that coefficient and the exact lattice residues are given below.

## 1. The primitive integral logarithm

Write $`F_n`$ for the completion at the prime over $`w\mid5`$, and $`U_n`$ for the compact local point group, completed at 5. The extension is totally ramified of degree $`5^n`$. There is no local 5-torsion by the base calculation and the 5-group action. The following are the [ordinary calculation](ordinary-witness.md) inputs used here.

* Section 6 gives $`\operatorname{rank}M_n=d_n+2`$ and vanishing of 5-primary Sha.
* The strict-at-$`w`$, full-at-$`\bar w`$ model in the pure tower has differential $`v u(v)J_*`$ with $`u`$ a unit and $`J_*`$ the standard alternating matrix of size two. Thus the compact degree-two group is $`\mathbb Z_5^2`$ with trivial action. The marked local model in §9 gives
```math
U_n=\Lambda_n e_n+\mathbb Z_5 f_n,\qquad e_n=(-25,v),\quad f_n=(N_n,0).
                                                                    \tag{4}
```
Here $`N_n e_n=-25 f_n`$. The coordinates are compatible with corestriction, given by group-ring quotient, so $`e_n`$ maps to $`e_{n-1}`$ and $`f_n`$ to $`5 f_{n-1}`$.
* For a primitive $`\chi`$ of $`G_n,\ n\ge1`$, the resolvent of $`\log_w Z_n`$ divided by the Gauss sum of the corresponding local character is a unit multiple of $`b^0(\chi)`$. This is the **unnormalized sum** over the orbit in §§3 and 6 of the [ordinary calculation](ordinary-witness.md). Since $`b^0\sim v`$, its valuation in $`\chi(\gamma)-1`$ is exactly one.

The localization $`V_n\to U_n`$ is onto. Indeed the rational kernel has dimension at most two by the strict complex, so rational localization is onto. In the triangle restoring the full condition at $`w`$, the local Kummer group therefore has zero boundary into the torsion-free strict degree-two group. Its preimage in global degree one with both places full has rank at most $`d_n+2`$, and already contains the points of that rank. Hence it satisfies the condition at $`\bar w`$ rationally and integrally by saturation. This is the compact Selmer group, equal to $`V_n`$ by the Sha input. The localization kernel is contained in $`V_0`$ since the strict degree-one group is killed by $`v`$. Here $`V_n^{G_n}=V_0`$ by absence of 5-torsion, or by flat base change of invariants. Thus
```math
V_n/V_0\simeq U_n/U_0\simeq\Lambda_n/(N_n),       \tag{5}
```
with generator the class of $`e_n`$ on the right. Indeed $`f_n`$ spans the invariants in (4), and a multiplier annihilating the second coordinate of $`e_n`$ belongs to $`(N_n)`$. Restriction on the full local complex sends the first vector at the base to $`f_n`$.

For clarity we prove the needed primitivity statement for the **whole** local group. Let $`\mathcal B`$ be the ring of integers of the completed maximal unramified extension of $`\mathbb Q_5`$. After that base change $`F_n`$ is the degree $`5^n`$ subfield of the extension by $`\zeta=\zeta_{5^{n+1}}`$, by the inertia identification in the [ordinary calculation](ordinary-witness.md). For a primitive character $`\chi`$ use its pullback $`\chi'`$ on $`(\mathbb Z/5^{n+1})^\times`$ by this inertia action. Thus $`\chi'`$ is trivial on the fourth roots of unity and primitive of conductor $`5^{n+1}`$. Choose the label convention matching the Gauss sum, using inverse characters throughout if necessary. Define
```math
\mathcal R_\chi(P)=
 \frac{\sum_{g\in G_n}\chi(g)\log_\omega(gP)}
      {\sum_{a'\in(\mathbb Z/5^{n+1})^\times}\chi'(a')\zeta^{a'}} .
```
This lies in $`\mathcal B[\chi]`$ for every local point $`P`$, and is a unit for some $`P`$.

Indeed reduction is onto the base residue group and any base point contributes zero, so one may work with a formal point. Write its parameter as $`F(\zeta-1)`$ with $`F\in T\mathcal B[[T]]`$, using the integral uniformizer $`\zeta-1`$. For a point whose formal parameter is a uniformizer in $`F_n`$, take $`F=c T^4+O(T^5)`$ with $`c`$ a unit, since the extra ramification index is four. Write $`L_F=\log_{\widehat E} F`$ and $`\varphi`$ for arithmetic Frobenius on coefficients. The series
```math
D_F(T)=L_F(T)-\tfrac a5 L_{F^\varphi}((1+T)^5-1)
             +\tfrac15 L_{F^{\varphi^2}}((1+T)^{25}-1)
```
is integral. The formal point obtained by the corresponding combination with coefficients $`5,-a,1`$ reduces to zero by the Frobenius polynomial on the special fiber. The logarithm of a parameter in $`5\mathcal B[[T]]`$ is divisible by 5, using the integral invariant differential.

Write $`D_F(T)=\int(1+T)^x\,d\mu(x)`$ by the integral binomial transform. Primitive summation kills the last two pullbacks. The four inertia lifts of each $`g`$ then give
```math
4\mathcal R_\chi(P)=\int_{\mathbb Z_5^\times}\chi'(x)^{-1}\,d\mu(x).
```
This proves integrality. Modulo the uniformizer $`\chi(\gamma)-1`$ the right side is the mass on the units, hence
```math
D_F(0)-\frac15\sum_{\xi^5=1}D_F(\xi-1)
             =-\frac15\sum_{\xi^5=1}L_F(\xi-1).
```
For the uniformizer example this is $`-c\bmod5`$. In fact $`\sum(\xi-1)^4=5`$. The higher parameter terms have valuation strictly greater than one, as do the nonlinear logarithm terms since $`k-v_5(k)>1`$ for $`k\ge2`$. Their sum is unramified, hence divisible by 25.

In particular a multiplier of $`e_n`$ representing $`Z_n`$ in (5) has valuation exactly one at a primitive character. Indeed $`\mathcal R_\chi`$ kills $`U_0`$, takes multipliers to their character evaluations up to inversion, and is integral and primitive on the cyclic module. This already proves
```math
[V_n:V_{n-1}+\Lambda_n Z_n]=5.
```
The successive quotient $`V_n/V_{n-1}`$ is free of rank one over the DVR $`\mathbb Z_5[\zeta_{5^n}]`$. It is killed by $`\Phi_{5^n}(\gamma)`$ by trace, is torsion-free by saturation of the last subgroup invariants, and has the required rank.

## 2. The coherent lattice and the central vector

Take the image of $`X_n`$ via (5). Its multiplier of $`e_n`$ is the reduction of a single $`c(v)\in\mathbb Z_5[[v]]`$ modulo $`N_n`$. Indeed the images are compatible by corestriction. The polynomials $`N_n`$ divide $`N_{n+1}`$ and belong to $`(5,v)^n`$ by their cyclotomic factors. Compatible lifts thus have a unique limit. From (4) and the vanishing of the total trace,
```math
\operatorname{loc}_w X_n=c(v)e_n+k_n f_n,\qquad
                         -25c(0)+5^n k_n=0 .
```
Letting $`n`$ grow gives $`c(0)=0`$, and then $`k_n=0`$. The primitive logarithm calculation applies unchanged to $`X_n`$ since $`Z_{n-1}`$ is old and $`\alpha`$ is a unit. Thus $`c(v)=v q(v)`$ with $`q`$ a unit. This last deduction only uses that the primitive valuation is one.

Choose a global lift of $`q e_n`$ at each level. Its product by $`v`$ equals $`X_n`$. Indeed the difference lies in $`V_0`$ by localization and is killed by trace, hence vanishes. The sets of such lifts are compact and the transition maps preserve them, so there is a compatible sequence $`A_n`$. One can equally take limits of the finite sequences obtained by tracing down lifts from arbitrarily high levels. Two norm-compatible solutions of $`v A_n=X_n`$ differ by a sequence in $`V_0`$ with each term five times its successor. Thus the solution is unique. This gives
```math
V_n=V_0+\Lambda_n A_n,\qquad N_n A_n=\beta,\qquad
                       \log_w\beta\in25\mathbb Z_5^\times .          \tag{6}
```
For the last assertion $`e_0=-25 f_0`$, and logarithm on the local base generator is a unit.

For the exact divisibility in $`V_0`$, use the two-place model of §9 of the [ordinary calculation](ordinary-witness.md). Write the full-global differential with both places unrestricted as
```math
\big(v u(v)J_*,\ P_*(v)\big),
```
where the second block acts on the full local row at $`w`$ in the coordinates (4). In inverse limits the strict coordinates $`Y(v)`$ of $`A_n`$ obey
```math
v u(v)J_*Y(v)=-q(v)P_*(v)(-25,v)^{\mathsf t}.
```
Here one uses the marked free models over $`\mathbb Z_5[[v]]`$, with no incoming differential in degree one and reduction by group-ring quotient. At the base the first column of $`P_*(0)`$ vanishes since the Kummer line lifts globally. The second column has content exactly 5. To see this, Poitou–Tate adjunction at the base identifies the boundary with the transpose of localization of the strict kernel at $`\bar w`$, with the perfect local pairing. The strict kernel is precisely the kernel of $`\log_w`$ on $`V_0`$, by its rank two and saturation. Its image at $`\bar w`$ is the Kummer line multiplied by $`2\log_w R`$ up to a unit. Indeed the plus kernel contributes zero and the other generator can be taken as
```math
R-\frac{\log_w R}{\log_w P}P,\qquad
       P=(-1,8),\quad R=(-303/49,60\sqrt{-151}/343).
```
Here $`R`$ generates the minus lattice at 5 by the witness. Its logarithm has valuation one. Its $`y`$-coordinate has valuation one and the cubic derivative at its $`x`$-coordinate is a unit. Thus the doubling slope has valuation $`-1`$, the doubled coordinates have valuations $`-2,-3`$, and the formal parameter has valuation one. Since the first local basis vector spans the Kummer line, pairing with the second basis vector measures the exact content by self-orthogonality and local perfection.

After division by $`v`$ and evaluation at zero, the term from the derivative of the first column is a multiple of 25. The second column therefore gives $`Y(0)\in 5\mathbb Z_5^2\setminus25\mathbb Z_5^2`$. The local coordinates of $`\beta`$ are divisible by 25. The compact base points form a saturated submodule in these coordinates, as the Kummer conditions are saturated and the compact Selmer group consists of points. This proves (3).

By (5) and (6),
```math
\Lambda_n X_n=vV_n,\qquad V_n/(V_0+v V_n)\simeq
                   \Lambda_n/(v,N_n)\simeq\mathbb Z/5^n .
```
For $`Z_n`$ use $`Z_n=\alpha^n X_n+\alpha^{-1}Z_{n-1}`$ inductively. The old summand lies in $`(5,v)vV_n`$ since restriction sends $`A_{n-1}`$ to $`\Phi_{5^n}(\gamma) A_n`$, and this multiplier is in $`(5,v)`$. Thus $`Z_n`$ generates $`vV_n`$ as well. Finally
```math
\operatorname{Tr}_{n/0} V_n=5^n V_0+\mathbb Z_5\beta
```
has image of order $`5^{n-1}`$ modulo $`5^n V_0`$. Comparing with the quotient of order $`5^n`$ gives the last assertion of (2).

There is a useful integral consequence. Each $`Z_n`$ belongs to $`vM_n`$ over $`\mathbb Z`$. Indeed on the trace-zero lattice the cokernel of $`v:M_n\to\ker\operatorname{Tr}_{n/0}`$ is killed by $`d_n`$ by
```math
v\sum_{j=0}^{d_n-1}j\gamma^j=d_n-N_n .
```
Thus membership can be tested over $`\mathbb Z_5`$. Also $`(M_n)^{G_n}=M_0`$. Any difference between the two lattices is killed by $`d_n`$ by taking the trace, and their completions coincide.

## 3. Exact real projection and the index at all primes

After extending $`B`$ to a Hermitian pairing, put $`C_n(g)=B(W_n,gW_n)`$ and use pushforward by **sum** for the maps of group rings. These are positive definite functions in the sense of positive semidefinite Gram matrices. They satisfy
```math
\sum_{g\mapsto h} C_n(g)
                   =\tfrac15 B(\operatorname{Tr}W_n,h\operatorname{Tr}W_n)
                   =C_{n-1}(h).                                    \tag{7}
```
Here $`|\alpha|^2=5`$ is essential. Their constant Fourier coefficient is zero. Every character of exact order $`5^m`$, $`1\le m\le n`$, has Fourier coefficient
```math
h_\chi=\sum_{g\in G_m}B(Z_m,g Z_m)\chi(g)>0 .
```
Indeed the lower term in $`W_m`$ disappears, and the primitive projections of $`Z_m`$ are nonzero by §1. Rationality of the point representation carries nonvanishing to every complex conjugate. These coefficients are real and unchanged by inversion, so the functions themselves are real. This gives an exact projective positive system, without asserting any boundedness of its total variations.

Let
```math
\mathscr D_n=
     \prod_{m=1}^n\left(5^{-d_{m-1}}
                 \prod_{\operatorname{ord}\chi=5^m}h_\chi\right),\qquad
 L_n=M_0+\sum_{m=1}^n\mathbb Z[G_m]Z_m,\qquad j_n=[M_n:L_n].
```
Then
```math
\boxed{\ \operatorname{Reg}_n
                    =\operatorname{Reg}_0\,\mathscr D_n/j_n^2,\qquad
                          v_5(j_n)=n.\ }                           \tag{8}
```
To check the integral basis, the relations on $`Z_m`$ modulo the old rational subspace are generated by $`\Phi_{5^m}(\gamma)`$, since all primitive characters occur. Monic division makes this true over the integers. That relation already belongs to $`L_{m-1}`$ by (1). Thus one can adjoin the first $`d_m-d_{m-1}`$ orbit vectors at step $`m`$. The remaining $`d_{m-1}`$ relations each sum a disjoint block of five orbit vectors. Orthogonal projection away from the old span gives a Gram matrix with nonzero spectrum $`h_\chi`$ at that step and kernel the block constants. Deleting one vector in each block gives determinant $`\prod h_\chi/5^{d_{m-1}}`$. For example the squared volume of the projected coordinate wedge is the product of the determinants of $`I_4-\frac15\mathbf1\mathbf1^{\mathsf t}`$ over the blocks, each $`1/5`$. Multiplying the successive Gram determinants and dividing by the squared index proves (8). Its valuation assertion follows from (2).

One can also recover the exact extra index of the single highest orbit. Put $`b_0=1,\ b_1=a,\ b_{k+2}=a b_{k+1}-5 b_k`$. Then
```math
[M_n:M_0+\mathbb Z[G_n]Z_n]=
           j_n\prod_{m=1}^n |b_{n-m}|^{d_m-d_{m-1}} .               \tag{9}
```
None of the $`b_k`$ vanishes since $`b_k\equiv a^k\bmod5`$. At order $`5^m`$ the trace of $`Z_n`$ to level $`m`$ has primitive projection $`b_{n-m}`$ times that of $`Z_m`$, by (1). The raw Gram eigenvalue at level $`n`$ is therefore $`b_{n-m}^2 h_\chi/5^{n-m}`$ by the trace pairing. The kernel consists only of constants. The determinant with one index deleted divides the product of nonzero eigenvalues by $`5^n`$, which gives (9) by (8) since
```math
n+\sum_{m=1}^n(n-m)(d_m-d_{m-1})=\sum_{m=1}^n d_{m-1}.
```

## 4. Which constant coefficient can be lifted?

A positive solution of (7) with the stated nontrivial eigenvalues has arbitrary extra term $`b/d_n`$, $`b\ge0`$, constant on $`G_n`$. Positivity and projection alone give no relation determining $`b`$. The same ambiguity has an exact point interpretation. Work in $`M_n\otimes\mathbb C`$. A solution
```math
v D_n=W_n,\qquad \operatorname{Tr}_{n/n-1}D_n
                                           =\alpha D_{n-1}
```
is determined by an arbitrary $`T=D_0\in M_0\otimes\mathbb C`$. Its trace-zero component is the unique inverse of $`v`$ there applied to $`W_n`$, and its invariant component is $`\alpha^n T/d_n`$. The trace-zero components are compatible by uniqueness. Its Gram system is positive and projective, with eigenvalues $`h_\chi/|\chi(\gamma)-1|^2`$ off the origin and $`H(T)`$ at the origin.

There is a precise extra condition involving only integral lifts of the **unstabilized** orbit. For any $`Y_n\in M_n`$ with $`vY_n=Z_n`$ let $`r_n=\operatorname{Tr}_{n/0}Y_n`$, and take $`Y_0=r_0=0`$. The possible $`r_n`$ constitute exactly one class in $`M_0/5^n M_0`$, and
```math
r_n\equiv b_n\beta\bmod5^n V_0 .         \tag{10}
```
Indeed from $`Z_n=\alpha^n v A_n+\alpha^{-1}Z_{n-1}`$, an integral 5-adic lift of $`Z_n`$ has trace $`\sum_{j=1}^n\alpha^j\bar\alpha^{n-j}\beta`$. Adding the omitted $`j=0`$ term does not affect (10). Two integral lifts differ by $`M_0`$. The completion map identifies the two quotients modulo $`5^n`$.

Put $`m_n=\min H(r_n/5^n)`$ over those lifts. Then
```math
\boxed{\quad m_n\longrightarrow0
 \quad\Longleftrightarrow\quad
 \beta\in \alpha^{-1}(M_0\otimes\mathbb Z[i])
                \text{ at the ordinary embedding}.\quad}            \tag{11}
```
The same criterion holds if one asks for lifts $`D_n\in\alpha^{-1}(M_n\otimes\mathbb Z[i])`$ of $`W_n`$ whose central Gram eigenvalues are $`o(5^n)`$.

Here are the lattice details, including the other prime over 5. With $`Y_n`$ chosen arbitrarily one such lift is $`D_n=Y_n-\alpha^{-1}Y_{n-1}`$, and its normalized trace is
```math
T_n=\alpha^{-n}\operatorname{Tr}_{n/0}D_n
                     =\alpha^{-n}(r_n-\bar\alpha r_{n-1}).
```
Its central eigenvalue is $`H(T_n)`$. At the ordinary embedding $`T_n\equiv\beta\bmod5^n V_0`$ since $`\alpha^{-n}D_n`$ lifts $`X_n`$. Also $`T_n\in\alpha^{-1}(M_0\otimes\mathbb Z[i])`$. Indeed at the **other** Gaussian prime $`(\alpha)`$, use (10) as a congruence between rational 5-adic coordinates, with the fixed $`\beta\in V_0`$. The numerator is congruent modulo $`\alpha^{n-1}`$ to
```math
(b_n-\bar\alpha b_{n-1})\beta=\alpha^n\beta,
```
so has valuation at least $`n-1`$ there. All possible normalized traces differ by exactly $`\alpha^{-1}\bar\alpha^n(M_0\otimes\mathbb Z[i])`$, by changing the lift by an invariant. These are precisely the vectors of $`\alpha^{-1}(M_0\otimes\mathbb Z[i])`$ congruent to $`\beta`$ modulo $`5^n`$ at the ordinary embedding.

If $`m_n\to0`$, choose minimizing integral lifts. Then $`H(r_n)^{1/2}=o(5^n)`$, so $`H(T_n)=o(5^n)`$. For any choices satisfying the latter bound, the differences $`T_n-T_{n-1}`$ belong to $`\alpha^{-1}\bar\alpha^{n-1}(M_0\otimes\mathbb Z[i])`$. The shortest nonzero length of this lattice is a fixed positive constant times $`5^{n/2}`$. Hence the sequence stabilizes. Its value equals $`\beta`$ at the ordinary embedding by the congruences, giving the right side of (11).

Conversely if $`\beta=u/\alpha`$ with $`u\in M_0\otimes\mathbb Z[i]`$, take $`r_n=\operatorname{Im}(\alpha^n u)`$. This is integral, has length $`O(5^{n/2})`$, and satisfies (10), since
```math
r_n-b_n\beta=
          \frac{\bar\alpha^{n+1}(\beta-\overline{\beta})}
               {\alpha-\bar\alpha}
```
at the ordinary embedding, where $`v_5(\bar\alpha)=1`$ and $`\alpha-\bar\alpha=2i`$. Thus these traces occur and $`m_n=O(5^{-n})`$. In this case one can also take all $`T_n=\beta`$, which makes the lifts of $`W_n`$ coherent since the difference after tracing is invariant and its base trace is zero.

No such vanishing statement follows from the compactness of the real torus. For example (10) makes sense on an abstract lattice with a vector $`\beta\in5V_0\setminus25V_0`$ outside the countable Gaussian lattice in (11). Its classes have bounded shortest representatives after dividing by $`5^n`$, while their squared lengths have positive limsup.

## 5. Two exact Eisenstein coefficients

The index at all primes in (8) has a direct constant-term interpretation. For a positive lattice $`M`$ of rank $`r`$ define
```math
\mathcal E(M)=\frac{\Gamma(r/2)}{\pi^{r/2}}\lim_{s\downarrow r/2}
        (s-r/2)\sum_{0\ne x\in M} H(x)^{-s}.
```
Then $`\mathcal E(M)=1/\sqrt{\det B_M}`$. Indeed Poisson summation gives the constant term $`t^{-r/2}/\sqrt{\det B_M}`$ of the theta function $`\sum_{x\in M}\exp(-\pi t H(x))`$ and an exponentially small error as $`t\downarrow0`$. Mellin transformation gives the formula, also for a translated lattice with any zero vector omitted. Thus
```math
j_n=\frac{\mathcal E(M_n)}{\mathcal E(L_n)}
             =\frac{\mathcal E(M_n)\sqrt{\mathscr D_n}}{\mathcal E(M_0)} .
                                                                    \tag{12}
```
In particular the full-field Eisenstein residue sees every prime-to-five divisor of the index. Using only the orbit lattice in the numerator would remove exactly that information.

There is a rank-two residue involving just integral lifts. For this assertion use the usual Atkin–Lehner conjugation relation $`c Z_n=-\delta_n Z_n`$ modulo torsion, with $`\delta_n\in G_n`$. The sign is the Fricke eigenvalue $`-1`$ for this curve of functional sign $`+1`$. Put $`M_{\mathbb Q}=E(\mathbb Q)/\mathrm{torsion}`$ inside $`M_0`$. Consider
```math
\mathcal Y_n=\{Y\in M_n:vY=Z_n,\
                        \operatorname{Tr}_{n/0}Y\in M_{\mathbb Q}\}.
```
This is a nonempty translate of $`M_{\mathbb Q}`$. Indeed $`cY-\gamma\delta_n Y`$ is invariant for every lift, so $`c r_n-r_n\in d_n M_0`$. The class of $`r_n`$ thus has a representative in $`M_{\mathbb Q}`$ by multiplying $`r_n+c r_n`$ by an inverse of 2 modulo $`d_n`$. This sum is represented by a rational point. Finally the quotient $`(M_0)^{c=1}/M_{\mathbb Q}`$ is killed by 2 by the same trace argument and $`d_n`$ is odd. This proves the translate assertion.

The common trace-zero component of these lifts has squared length
```math
e_n^{\rm real}=\frac1{d_n}\sum_{\chi\ne1}
                 \frac{b_{n-m}^2 h_\chi}
                     {5^{n-m}\,|\chi(\gamma)-1|^2},
              \qquad \operatorname{ord}\chi=5^m .
```
This follows from (9) and Fourier inversion. A lift with trace $`r_n`$ has height $`e_n^{\rm real}+H(r_n/d_n)`$. Consequently
```math
\boxed{\displaystyle
        \lim_{s\downarrow1}(s-1)\sum_{Y\in\mathcal Y_n}H(Y)^{-s}
                              =\frac{\pi}{\sqrt{\operatorname{Reg}_{\mathbb Q}}}.}
                                                                    \tag{13}
```
The additive $`e_n^{\rm real}>0`$ does not change the residue. Moreover
```math
t\,e^{\pi t e_n^{\rm real}}\sum_{Y\in\mathcal Y_n}e^{-\pi tH(Y)}
       =\frac1{\sqrt{\operatorname{Reg}_{\mathbb Q}}}+O(e^{-c_0/t})
                                      \qquad(t\downarrow0)
```
uniformly in every $`n\ge1`$, with $`c_0>0`$ independent of the lift and level. This follows since the translation phases in the dual theta expansion have modulus one. Thus the real limit can be taken jointly with unbounded conductor without imposing (11).

For an exact comparison with (12) let
```math
j'_n=[M_n:M_{\mathbb Q}+\mathbb Z R+
                          \sum_{m=1}^n\mathbb Z[G_m]Z_m].
```
It has $`v_5(j'_n)=n`$ since $`R`$ generates the minus group at 5. The three summands are orthogonal by sign and trace, so
```math
\frac{1}{\operatorname{Reg}_{\mathbb Q}}
       =\frac{H(R)\mathscr D_n}{(j'_n)^2}\mathcal E(M_n)^2
       =\frac1{\pi^2}\left(\lim_{s\downarrow1}(s-1)
                  \sum_{Y\in\mathcal Y_n}H(Y)^{-s}\right)^2.         \tag{14}
```
This is an exact equality between the full-field residue with its integral index and the lifted rank-two residue. It is independent of whether $`R`$ is globally primitive.

## 6. Scope of the real comparison

The positive CM Gram system, all point indices and all ordinary integral linear comparisons used above leave room for an arbitrary base metric as abstract data. To see this on the entire tower, let $`\pi_0`$ on the union of the point spaces be the normalized trace to $`K`$. It is independent of the finite field used. For any positive symmetric form $`B'`$ on $`M_0\otimes\mathbb R`$ preserved by conjugation, replace the pairing by
```math
B((1-\pi_0)x,(1-\pi_0)y)+B'(\pi_0x,\pi_0y).
```
All trace adjunctions, CM Gram entries, projective maps and lattice indices remain unchanged. So do the 5-adic statements. Scaling the plus part of $`B'`$ scales the real regulator over $`\mathbb Q`$ by the square of the factor. Both sides of (14) change together. This variation concerns abstract positive forms only. The actual canonical height has the additional arithmetic normalization from point coordinates.

In particular (13) needs the actual lift heights and (12) needs the full lattice. Computing the CM matrices, including their exact projective stabilization and 5-primary indices, does not by these arguments identify the real residue in (13) with
$`\pi\sqrt{\Omega_E/(L''(E,1)/2)}`$. That last identity for this example would require a further comparison. No central vanishing criterion from (11), rationality of the BSD quotient or value of its odd-primary correction factors is assumed.

The companion calculation is in [`projective-1088.py`](../checks/projective-1088.py).
