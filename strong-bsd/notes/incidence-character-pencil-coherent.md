# Coherent Selmer classes in the local height integrals

Consider the local two-point integral of [`incidence-character-pencil-energy.md`](incidence-character-pencil-energy.md). Independent local Kummer averaging gives the product in that note, squared. If one global Selmer class is used at every place there is a change at $`z=1/2`$, before its desired boundary $`z=0`$.

For $`E:y^2=x(x-10)(x-17)`$ we prove the following at **every** descent level $`m\ge2`$. Normalize the local integral by its value on the trivial covering and average the resulting products over the finite Selmer group. At each real $`0<z\le1/2`$ the prime cutoff limit equals exactly $`1/\#\operatorname{Sel}_m(E)`$. At $`z>1/2`$ the factors on every class have convergent positive products. From the right, the first nonconstant order at $`1/2`$ is the minimum loss in the number of orbits on the finite fiber over the origin. At level two this order is two and the limiting function is once but not twice differentiable at $`1/2`$.

We give the asymptotic also at $`z=1/2+w/(2\log X)`$ for the cutoff $`X`$, and a uniform estimate in $`m`$ at $`z=1/4`$. The input for the finite sums already includes the Selmer group. The result describes how its order appears in this particular coherent product. It does not evaluate the real leading coefficient by the regulator.

## 1. The local quotient

Use the minimal tangent $`g_v`$ and normalized Haar $`\mu_v`$ of the energy note. Write $`S_m=\operatorname{Sel}_m(E),\ h_m=|S_m|`$. For $`\xi\in S_m`$, let $`\delta_{\xi,v}\in E(\mathbb Q_v)/mE(\mathbb Q_v)`$ be its Kummer class, and $`e_v`$ the order of this local quotient. Set
```math
\begin{aligned}
       f_v(P;z)&=e^{(1-z)g_v(P)},\qquad
          M_v(z)=\int f_v(P;z)\,d\mu_v(P),\\
       J_{v,\xi}(z)&=e_v\int_{V-U\equiv\delta_{\xi,v}}
                             f_v(U;z) f_v(V;z)\,d\mu_v(U)d\mu_v(V),\\
       C_{v,\xi}(z)&=\frac{J_{v,\xi}(z)}{M_v(z)^2},\qquad
       R_{v,\xi}(z)=\frac{J_{v,\xi}(z)}{J_{v,0}(z)}.
 \end{aligned}                                                       \tag{1}
```
The congruence is modulo $`mE(\mathbb Q_v)`$. All these integrals are finite and positive for real $`z>0`$. The integrals are holomorphic on $`\Re z>0`$, and the quotients are holomorphic near every positive real argument. If $`b_j(z)`$ is the conditional mean of $`f_v`$ on coset $`j`$, then $`J_{v,\xi}=e_v^{-1}\sum_j b_j b_{j+\delta_{\xi,v}}`$. Hence $`0<R_{v,\xi}\le1`$ for real $`z>0`$, by Cauchy–Schwarz.

Call a prime regular here if $`p\nmid 2m N_E`$, where $`N_E`$ is the conductor. Put
```math
\lambda=p^{-1},\qquad d=a_p/p,\qquad u=p^{-z},\qquad
   q_p(z)=\frac{u-\lambda}{1-d+(d-\lambda)u}.
```
On the complement of the formal kernel $`f_p=1`$, and the formal kernel is contained in $`mE(\mathbb Q_p)`$ at regular primes since multiplication by $`m`$ is invertible there. Thus $`b_j=1`$ for nonzero classes and $`b_0=1+e_p(M_p-1)`$. By (10) of the energy note $`q_p=(M_p-1)/M_p`$. It follows that
```math
C_{p,\xi}=1+(F_{\xi,p}-1)q_p^2,\qquad
       R_{p,\xi}=\frac{1+(F_{\xi,p}-1)q_p^2}
                       {1+(e_p-1)q_p^2},\qquad
       F_{\xi,p}=e_p\,\mathbf1_{\delta_{\xi,p}=0}.                  \tag{2}
```

To interpret $`F_{\xi,p}`$, let $`T_\xi=\pi_\xi^{-1}(O)`$ be the $`m^2`$-point geometric fiber of the $`m`$-covering. This is an affine $`E[m]`$-torsor with the action given by $`\xi`$. At regular primes it is unramified. Indeed the local Kummer class is represented by a local point and the inverse image under multiplication by $`m`$ is finite étale over the good integral model. The fixed points of Frobenius are the local points of $`T_\xi`$, which occur exactly for $`\delta_{\xi,p}=0`$. Their number then equals $`\#E(\mathbb F_p)[m]=e_p`$. Thus $`F_{\xi,p}`$ counts the fixed points, and $`F_{0,p}=e_p`$.

## 2. The threshold and the orbit count

Write $`o_\xi`$ for the number of Galois orbits on $`T_\xi`$, and $`d_\xi=o_0-o_\xi`$. For every affine group element on $`T_\xi`$ the number of fixed points is zero or the number for its linear part. Thus $`d_\xi\ge0`$ by averaging over a common finite Galois group. Equality holds exactly if every group element on $`T_\xi`$ fixes a point, with the choice of point allowed to depend on the element.

Take products through rational primes $`p\le X`$, always including the real place. Put
```math
R_{\xi,X}(z)=\prod_{v\le X}R_{v,\xi}(z),\qquad
 Q_{m,X}(z)=\frac1{h_m}\sum_{\xi\in S_m} R_{\xi,X}(z).
                                                                    \tag{3}
```
The notation $`v\le X`$ in products includes infinity by convention. Thus $`Q_{m,X}`$ is the quotient of the coherent average of products by the product on the trivial class, and is between $`1/h_m`$ and one for real $`z>0`$.

For each fixed $`m`$ and real $`z>1/2`$, both $`\prod_v C_{v,\xi}(z)`$ and $`R_\xi(z)=\lim_X R_{\xi,X}(z)`$ converge absolutely to positive values. Near $`z=1/2`$ the former continues meromorphically with pole order $`o_\xi-1`$ (regular nonzero at order zero), and
```math
R_\xi(z)=K_\xi(2z-1)^{d_\xi}(1+O_{m,\xi}(|2z-1|)),
                               \qquad K_\xi>0 .                     \tag{4}
```
Here and below the curve is fixed. To verify this, uniformly on $`\Re z\ge3/8`$ for sufficiently large regular primes,
```math
q_p(z)^2=p^{-2z}+O(p^{-2\Re z-1/2}+p^{-\Re z-1}+p^{-2}).
```
This follows directly from the formula for $`q_p`$ and Hasse. Let $`\zeta_{T_\xi}`$ be the product of the Dedekind zeta functions of the orbit fields. The local factor of
$`\zeta_{T_\xi}(2z)/\zeta(2z)`$
at a regular prime is
$`1+(F_{\xi,p}-1)p^{-2z}+O_m(p^{-4\Re z})`$
by the cycle decomposition of Frobenius. Dividing out these factors leaves a normally convergent product in a neighborhood of $`1/2`$ with positive value at that point. The finite exceptional factors are regular and positive there as well. The Dedekind zeta functions have positive simple residues at one. This proves the continuation and (4), and the same expansion gives the initial absolute convergence.

If $`d_\xi>0`$, then
```math
\lim_{X\to\infty}R_{\xi,X}(z)=0
                            \qquad (0<z\le1/2).                    \tag{5}
```
Indeed a positive density of regular primes have $`F_{\xi,p}=0`$, by the fixed-point criterion and Chebotarev. On these primes $`R_{p,\xi}\le1-q_p^2`$. For every regular prime in this range $`q_p\ge p^{-z}/6`$, since $`u-\lambda\ge u(1-1/\sqrt p)`$ and the positive denominator is at most $`1+2/\sqrt p`$. Thus their product is bounded by
$`\exp(-\tfrac1{36}\sum_{p\le X,\ F_{\xi,p}=0}p^{-2z})`$
where the sum uses regular primes. This proves (5). If $`d_\xi=0`$ all regular factors $`R_{p,\xi}`$ equal one, and the remaining finite product at real $`z>0`$ is strictly positive. It tends to one at $`z\downarrow0`$ if all the local classes vanish, and zero otherwise by (16) of the energy note. In particular for any elliptic curve over the rationals,
```math
\lim_{z\downarrow0}\lim_{X\to\infty}Q_{m,X}(z)=
       \frac{\#\ker\!\left(S_m\longrightarrow\prod_v
                          H^1(\mathbb Q_v,E[m])\right)}{h_m}.       \tag{6}
```
If all local classes vanish then $`d_\xi=0`$ by Chebotarev, as required for this identity. The sharper result for our curve is next.

## 3. Only the trivial class has maximal orbit count on the target curve

Call a cocycle $`f:G\to E[m]`$ pointwise a coboundary if
```math
f(g)\in(g-1)E[m]\qquad\text{for every }g.
                                                                    \tag{7}
```
The condition $`d_\xi=0`$ is exactly (7) for a cocycle representing $`\xi`$, by the affine fixed-point equation. We prove that on
$`E:y^2=x(x-10)(x-17)`$ such a cocycle of the absolute Galois group is a coboundary. It suffices to project to one prime power $`\ell^a\parallel m`$ at a time. By (7) the projected cocycle vanishes on the kernel of the action on $`E[\ell^a]`$, hence factors through the actual image at that prime power. This avoids any independence requirement between division fields.

### Odd prime powers

The image on $`E[\ell]`$ is irreducible for every odd $`\ell`$. Indeed a rational cyclic isogeny of degree $`\ell`$ and rational two-torsion would give a rational cyclic isogeny of degree $`2\ell`$ by taking the sum of the coprime kernels. By the classification of rational cyclic isogeny degrees over $`\mathbb Q`$, the only possible odd primes are $`3,5,7`$. In these three cases use the good primes $`11,3,19`$, respectively. Their traces are $`-4,0,4`$, so the discriminants $`a_p^2-4p`$ modulo $`\ell`$ are $`2,3,3`$, respectively, all nonsquares.

At each of $`5,7,17`$ the curve has multiplicative reduction and minimal discriminant valuation two. Choose one different from $`\ell`$. By Tate uniformization the inertia image on $`E[\ell]`$ contains a nontrivial transvection. Indeed the Tate parameter has valuation two prime to $`\ell`$, and taking its $`\ell`$-th root is ramified even over the maximal unramified extension, where the curve splits and the roots of unity are present. By irreducibility a conjugate has another fixed line. In a basis of the two lines the two elementary matrices and their powers generate $`\operatorname{SL}_2(\mathbb F_\ell)`$. In particular the image contains $`-I`$, and so does the image on $`E[\ell^a]`$, by raising a lift to a sufficiently large odd $`\ell`$-power. For this central element $`z=-I`$ the cocycle identity gives
$`(z-1)f(g)=(g-1)f(z)`$. Since $`-2`$ is invertible, $`f`$ is a coboundary.

### The dyadic image

For this curve the image on $`E[2^a]`$ is the whole kernel of reduction modulo two. At level four the division field is
```math
\mathbb Q(i,\sqrt{10},\sqrt7,\sqrt{17}).
```
Indeed the two independent rational points of order two at abscissas 0 and 10 have Kummer coordinates $`(170,-10)`$ and $`(10,-70)`$, as in §5 of [`cassels-full-two.md`](cassels-full-two.md). The standard two-descent pairing identifies the characters on the halves with the square roots of these four entries. Halving the two points generates all of $`E[4]`$. Their squareclasses span the independent classes $`-1,10,7,17`$, giving degree 16 as required.

For the kernel from level four to eight use matrices $`I+4B`$ with $`B`$ over $`\mathbb F_2`$. Squaring lifts of $`I+2A`$ gives $`B=A+A^2`$. These span the trace-zero space, by taking $`A=E_{12}, E_{21}`$ and a matrix of order three satisfying $`A^2+A=I`$. The class of $`2`$ is outside the four-dimensional span just found, so an automorphism fixing $`E[4]`$ moves $`\sqrt2`$. By the Weil pairing its determinant modulo eight is five since it fixes $`i`$ and moves $`\sqrt2`$ in $`\mathbb Q(\zeta_8)`$. Thus a $`B`$ of trace one occurs as well. Squaring $`I+2^jB`$ for $`j\ge2`$ passes the whole next kernel to the following one, proving the assertion by induction.

### The dyadic cocycle

At level two (7) forces zero. At higher levels subtract a coboundary to make $`f(-I)=0`$, using (7) at $`-I`$. Centrality gives $`2 f(g)=0`$ for every $`g`$. Thus $`f`$ takes values in the fixed subspace $`E[2]`$ and is additive under group multiplication.

Use the following generators of the kernel modulo two. Write $`D_i(b)`$ for the diagonal matrix with $`b`$ in slot $`i`$ and one elsewhere, and $`X_{ij}=I+2E_{ij}`$ for $`i\ne j`$. It suffices to take $`D_i(-1),D_i(5),X_{ij}`$. Indeed one clears even off-diagonal entries by elementary operations using the odd pivot, and the odd units are generated by $`-1,5`$ (the order of $`5`$ modulo $`2^a`$ is $`2^{a-2}`$ for $`a\ge2`$ by squaring).

By (7), $`f(D_i(-1))`$ is supported in coordinate $`i`$. The two such values sum to zero since their product is $`-I`$, so both vanish. Also $`f(X_{21})`$ is supported in coordinate two. But $`D_1(-1)X_{21}-I`$ has image spanned by $`(-2,2)`$, whose intersection with that coordinate axis is zero. Hence $`f(X_{21})=0`$, and interchanging coordinates gives $`f(X_{12})=0`$. Finally $`D_1(5)X_{21}^2-I`$ has image spanned by $`(4,4)`$, which meets the first axis trivially. This forces $`f(D_1(5))=0`$, and likewise in the second coordinate. The adjusted cocycle is zero.

This finishes the proof of (7) implying a single global coboundary. In particular every nonzero $`\xi\in S_m`$ has $`d_\xi\ge1`$, and (5) gives
```math
\boxed{\displaystyle Q_m(z):=\lim_{X\to\infty}Q_{m,X}(z)
                      =\frac1{h_m}\qquad(0<z\le1/2).}               \tag{8}
```
The coherent product $`h_m^{-1}\sum_\xi\prod_v C_{v,\xi}`$ has a unique highest pole at $`1/2`$ from the trivial class. Its order is $`o_0-1\ge1`$, and the coefficient is $`1/h_m`$ times that on the trivial covering.

## 4. The window of width $`1/\log X`$

Fix $`m`$ and let $`w`$ range over a compact real interval. Write $`\gamma`$ for Euler's constant and
```math
\mathcal I(w)=\int_0^1(1-e^{-wu})\frac{du}{u}.
```
Then, with the same $`K_\xi`$ as in (4),
```math
\boxed{\displaystyle
   R_{\xi,X}\left(\frac12+\frac{w}{2\log X}\right)
       =\frac{K_\xi}{(\log X)^{d_\xi}}
          \exp\!\left(d_\xi(\mathcal I(w)-\gamma)\right)(1+o(1)).
 }                                                                  \tag{9}
```
The error is uniform over the interval and over the finite $`S_m`$.

To see this, put $`b_p=e_p-F_{\xi,p}`$ at regular primes, zero elsewhere. Then
```math
\log R_{p,\xi}(z)=-b_p p^{-2z}+O_m(p^{-5/4})
```
at sufficiently large primes for $`3/8\le z\le5/8`$ by §2. The fixed-field prime number theorem of Chebotarev gives convergence of
$`\sum_p(b_p-d_\xi)/p`$
by partial summation, since the mean on the finite Galois group is $`d_\xi`$. Consequently
```math
R_{\infty,\xi}(1/2)\,
            \prod_p\frac{R_{p,\xi}(1/2)}{(1-1/p)^{d_\xi}}=K_\xi
```
in prime order. Indeed approaching from $`z>1/2`$, remove $`\zeta(2z)^{-d_\xi}`$ and use convergence of the displayed centered prime sum to pass to its Abel limit. Mertens' product theorem proves (9) at $`w=0`$.

For general bounded $`w`$, subtract the logarithm at zero in this window. The summable remainders give $`o(1)`$ by dominated convergence, and the leading sum is
```math
\sum_{p\le X}\frac{b_p}{p}
                      \left(1-e^{-w\log p/\log X}\right)
                     \longrightarrow d_\xi\,\mathcal I(w).
```
For the centered difference $`b_p-d_\xi`$ use partial summation and bounded variation of the test, uniformly in $`w`$, with each fixed prime term tending to zero. For the constant part use Mertens' sum formula $`\sum_{p\le x}1/p=\log\log x+C+O(1/\log x)`$. This proves the assertion.

### Level two on the rank-two curve

By §5 of the full-two note, $`S_2`$ is the four-dimensional span of
```math
(170,-10),\quad(10,-70),\quad(1,-1),\quad(2,-2)
```
as pairs of squareclasses. For an explicit count of orbits the action on $`T_\xi`$ is by translations whose image has size $`2^j`$, where $`j`$ is the dimension of the span of the two entries of $`\xi`$. Hence $`o_\xi=4/2^j`$. Among the 15 nonzero classes, exactly $`(1,-1)`$ and $`(2,2)`$ have $`j=1`$. Their orbit fields are respectively $`\mathbb Q(i)`$ and $`\mathbb Q(\sqrt2)`$, two copies in each case. The remaining 13 have $`j=2`$ and one orbit each.

Put $`K=K_{(1,-1)}+K_{(2,2)}>0`$. Then
```math
\begin{aligned}
     Q_2(z)&=\frac1{16}, &&0<z\le1/2,\\
     Q_2(z)&=\frac1{16}+\frac K{16}(2z-1)^2+O((2z-1)^3),
                                      && z\downarrow1/2,\ z>1/2,\\
     Q_{2,X}\left(\frac12+\frac{w}{2\log X}\right)
          &=\frac1{16}+\frac{K e^{2\mathcal I(w)-2\gamma}}
                                 {16(\log X)^2}
                      +o((\log X)^{-2}).
 \end{aligned}                                                       \tag{10}
```
Thus the real cutoff limit has matching first derivatives at $`1/2`$ and distinct second derivatives. The continuation of the ratio from the right and the product limit from below give different functions even arbitrarily close to that point.

## 5. A uniform finite approximation at $`z=1/4`$

Here is one unconditional bound allowing $`m`$ to vary. The cutoff is very large. Its role is to make all uniformity independent of unknown arithmetic orders. For the target curve put
```math
X_m=2^{m^{44}} .
```
For all sufficiently large $`m`$,
```math
\boxed{\displaystyle
       0\le Q_{m,X_m}(1/4)-\frac1{h_m}
                         \le\exp(-X_m^{2/5}/36) .}                 \tag{11}
```
The same upper bound holds at every $`0<z\le1/4`$, and the right side is $`o(h_m^{-A})`$ for every fixed $`A`$. The bound is unchanged if one omits **all** exceptional factors, including the real one, from (3).

Fix a nontrivial class. Let $`K_\xi^{\rm gal}`$ be the splitting field of $`T_\xi`$, of degree $`n`$ and absolute discriminant $`\Delta`$. The affine representation gives $`n\le m^6`$. Ramification is confined to primes dividing $`2mN_E`$, by §1. The local different bound gives
```math
\log|\Delta|\le n\!\sum_{p\mid 2mN_E}(1+v_p(n))\log p
                          \ll_E m^6\log(2m).
```
Indeed at a prime of ramification index $`e`$ the different exponent is at most $`e-1+e v_p(e)`$, and $`e\mid n`$. By §3 there is a conjugacy class with no fixed point. We claim that for large $`m`$ at least $`X_m^{9/10}`$ regular primes through $`X_m`$ belong to it.

For the claim use the unconditional effective Chebotarev bound of Lagarias and Odlyzko for $`X=X_m`$. The hypothesis $`\log X\gg n(1+\log|\Delta|)^2`$ holds. The count for the chosen conjugacy class is bounded below by
```math
\frac{\operatorname{Li}(X)-\operatorname{Li}(X^\beta)}{n}
                -O(X\exp(-c\sqrt{\log X/n})),
```
with absolute constants and with the second logarithmic integral omitted in the absence of an exceptional real zero of the Dedekind zeta function. It suffices to know
```math
1-\beta\ge\exp(-C(n^3+\log|\Delta|)).           \tag{12}
```

Here are details ensuring the degree dependence of (12). By the class number formula the residue at one is at least $`\exp(-C n^3)|\Delta|^{-1/2}`$. Indeed for a nontorsion unit some conjugate has absolute value different from one by Kronecker's theorem. If all absolute logarithms are at most one, that conjugate times its complex conjugate is an algebraic integer of degree at most $`n^2`$, with all conjugates bounded by $`e^2`$ in absolute value. Its difference from one has nonzero integral norm, so the absolute logarithm at the chosen conjugate is at least $`\exp(-C n^2)`$. Otherwise some logarithm is already larger. Packing balls in the logarithmic unit lattice of rank at most $`n-1`$ now gives regulator at least $`\exp(-C n^3)`$, absorbing the covolume convention and the volume of the unit ball. The torsion order is $`O(n^2)`$ by the elementary lower bound on Euler's totient for a root of unity. The other factors in the class number formula give the residue bound.

On the other hand, for $`G(s)=(s-1)\zeta_{K_\xi^{\rm gal}}(s)`$ one has $`|G'(s)|\le|\Delta| C^n`$ on $`[3/4,1]`$. For this use the Euler bound $`\zeta(2)^n`$ at real part two and the functional equation at real part $`-1/2`$. The gamma ratios there cost at most $`C^n(1+|\Im s|)^n`$ by Stirling's formula, with discriminant factor $`|\Delta|`$. Apply the three-lines bound to $`G(s)/(s+2)^{n+2}`$ and Cauchy's estimate on fixed small circles about the indicated segment. The mean value theorem and the residue bound yield (12), with smaller $`\beta`$ automatically covered.

Consequently the subtracted logarithmic integral leaves a difference $`\gg X\exp(-C_E m^{18})/\log X`$ using $`1-X^{\beta-1}\gg\min(1,(1-\beta)\log X)`$. The error in the prime count is $`O(X\exp(-c' m^{19}))`$. Removing primes of $`2mN_E`$ therefore leaves at least $`X^{9/10}`$ regular primes for large $`m`$. This proves the claim. Use the proof of (5) with $`p^{-2z}\ge X^{-1/2}`$. Every nontrivial class has $`R_{\xi,X}\le\exp(-X^{2/5}/36)`$, giving (11).

To see the relative-error assertion without assuming finite Sha, let $`L=\mathbb Q(E[m])`$, of degree $`n_0\le m^4`$ and log discriminant $`O_E(m^4\log(2m))`$. Its roots of unity include $`\mu_m`$. Restriction of Selmer classes to $`L`$ has kernel of order at most $`m^{2n_0}`$, by bounding the number of possible cocycles on the finite Galois group. The restricted classes give pairs of Kummer classes in $`L^\times/L^{\times m}`$ with valuations divisible by $`m`$ away from the places over $`2mN_E`$. For each coordinate this group is bounded in size by the product of the order of the localized class group and the order of the group of localized units modulo $`m`$-th powers. Indeed away from the exceptional places the ideal of the element is an $`m`$-th power, and recording the class of that ideal root has kernel given by the units in the localization. The class group is bounded by the ordinary class number, at most $`|\Delta_L| C^{n_0}`$ by Minkowski's bound and $`\zeta_L(2)\le\zeta(2)^{n_0}`$. The unit rank is $`O_E(n_0\log(2m))`$, and its cyclic torsion adds at most a factor $`m`$. Consequently
```math
\log h_m\ll_E m^4\log^2(2m).
```
This suffices for (11).

## 6. Scope of the arithmetic comparison

For the target curve, substitute (8) into (17) of the energy note. If $`d_m=\#E(\mathbb Q)[m]`$, then
```math
\mathcal R_m(z)=d_m Q_m(z)\Theta_E(z/m)^2
                              \qquad(0<z\le1/2).                   \tag{13}
```
Here the left side uses rational points of actual Selmer coverings. The right side uses the ordinary rational theta of the base and the normalized coherent product. By (11) one can replace the latter at $`z=1/m`$ by its regular factors through $`X_m`$, with relative error smaller than every negative power of $`h_m`$. Since $`h_m\ge m^2`$ for this rank-two curve, that is also smaller than every fixed negative power of $`m`$.

For example take $`m=n!`$ and use the rational and analytic rank-two inputs of [`cassels-full-two.md`](cassels-full-two.md) and [`cassels-full-analytic.md`](cassels-full-analytic.md). Write $`Q^{\rm reg}_{m,X}`$ for the same finite average as (3) using only regular primes. Equations (2) and (18) of the energy note now give
```math
\mathcal H(1/m)\,d_m Q^{\rm reg}_{m,X_m}(1/m)
                    \Theta_E(1/m^2)^2
       =\frac{C_E d_E^2}{\Omega_E c R_E\#\mathcal X[m]}
                                      (1+O_E(m^{-1})).              \tag{14}
```
One may also use the finite integer cutoff for $`\mathcal H`$ of §4 of that note, with its integer cutoff enlarged to $`X_m`$ by the same partial-sum estimate. The local factors of the coherent average at regular primes use just the point counts and the Frobenius action on the fibers over the origin.

This identifies where the Selmer order enters when the global classes are retained in the local integration. The threshold calculation supplies no equality between the product in (14) and one. In particular recovering $`1/h_m`$ from an average indexed by $`S_m`$ is a property of that measure and does not determine $`h_m`$ without arithmetic input.

## 7. Checks

The companion [`incidence-character-pencil-coherent-check.py`](../checks/incidence-character-pencil-coherent-check.py) verifies the trace-zero span in §3 and the orders $`16,256,4096`$ of the groups generated at moduli $`4,8,16`$. At each modulus it enumerates the possible values on the six generators after the central adjustment, keeping only the zero tuple under the specified image tests. It checks the three odd-prime discriminants by point counting, the 16 level-two classes and the orbit multiplicities $`1,2,13`$.

The following are sample values of the regular-prime quotient $`Q^{\rm reg}_{2,X}(z)`$ by (2), using direct counts of the reduced curve and the four Kummer generators.

| $`X`$ | $`z=1/4`$ | $`z=1/2`$ | $`z=3/4`$ |
| ---: | ---: | ---: | ---: |
| 100 | 0.0629503199 | 0.3273206559 | 0.8798319598 |
| 1000 | 0.0625000002 | 0.1587965048 | 0.8477430779 |
| 5000 | 0.0625000000 | 0.1177752538 | 0.8403088153 |

The table uses floating point. Rounding to $`1/16`$ at $`X=5000`$ does not give exact equality at a finite cutoff. The calculation excludes the finite exceptional factors and is not a check of the constant $`K`$ in (10) or the uniform effective threshold of (11).
