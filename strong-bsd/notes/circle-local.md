# Slopes on the quadratic cone and the second moment at growing levels

We use the two sums of [`circle.md`](circle.md). All localizations below are at primes of good reduction. We prove an exact identity between two consecutive complete sums and the pushforward of the local elliptic measure. In rank two it leads to agreement of the normalized local distributions over a growing range. At conductor 389 the second moments separate at a sequence of larger levels. Neither the agreement nor the separation decides the scalar in the leading term.

## 1. The local identity

Use $`Q_1,Q_2`$ and the global minimal coefficients of the companion calculation. To a primitive pair of frequencies $`(a,b)\bmod p^e`$ associate the slope
```math
[a-a_2 b:b]\in\mathbb P^1(\mathbb Z/p^e).
```
For a function $`F`$ on $`\mathbb P^1(\mathbb Z/p^h)`$ and $`e\ge h\ge1`$, write
```math
B_e(F)=p^{-4e}\sum_{a,b\bmod p^e}^{*}
  F([a-a_2 b:b])\sum_{X\bmod p^e}
          e^{2\pi i(aQ_1(X)+bQ_2(X))/p^e}.
```
If $`x:E\to\mathbb P^1`$ is the abscissa map and $`\omega`$ the minimal differential, then
```math
\boxed{\displaystyle
 B_e(F)+B_{e-1}(F)=(1-p^{-1})\int_{E(\mathbb Q_p)} F(x(P))\,|\omega|_p,
                       \qquad e\ge h+1.}                           \tag{1}
```
In particular this works at two. The right side is also
$`(1-p^{-1})p^{-h}\sum_{P\in E(\mathbb Z/p^h)}F(x(P))`$.

**Finite slopes.** Write $`a=b(x+a_2)`$ with $`b`$ a unit. The change $`X_0=Z,\ X_1=xZ+U,\ X_2=Y`$, followed by adding a linear form to $`X_3`$, gives
```math
aQ_1+bQ_2=b\big(H_x(Y,Z)-UV\big),\quad
 H_x(Y,Z)=Y^2+(a_1x+a_3)YZ-(x^3+a_2x^2+a_4x+a_6)Z^2 .
```
This is unimodular over the integers of the local field. The terms containing $`X_3`$ are exactly $`-bUX_3`$, so the unspecified linear form simply absorbs all other multiples of $`U`$.

**Slopes near infinity.** When $`p\mid b`$, write $`u=a-a_2b`$ and $`s=b/u`$, so $`u`$ is a unit. Put $`X_1=Z,\ X_0=sZ+U,\ X_2=Y`$. After the analogous change of $`X_3`$ the equation becomes $`u(H_s(Y,Z)+UV)`$, where
```math
H_s(Y,Z)=sY^2+(a_1s+a_3s^2)YZ
                     -(1+a_2s+a_4s^2+a_6s^3)Z^2 .
```

In either chart the normalized sum over $`U,V`$ gives $`p^{-e}`$. Summing over unit multipliers gives the Ramanujan sum
$`p^e\mathbf1_{p^e\mid H}-p^{e-1}\mathbf1_{p^{e-1}\mid H}`$.
Write $`S_j=p^j\Pr(H(Y,Z)\equiv0\bmod p^j)`$ with Haar probability and $`S_0=1`$. The factor $`p^{-e}`$ converts the slope sum into a Haar integral in $`x`$ or $`s`$. Thus $`B_e(F)`$ integrates $`F(S_e-S_{e-1})`$ in these two coordinates. Adding the expression one level lower gives $`F(S_e-S_{e-2})`$. The difference deletes precisely the pairs with $`p\mid Y,Z`$.

In the first chart a primitive solution has $`Z`$ a unit. For fixed $`x`$, $`S_e-S_{e-2}`$ equals $`1-p^{-1}`$ times the number of $`y=Y/Z\bmod p^e`$ on the minimal equation. In the second chart $`Y`$ is a unit and the analogous root coordinate is $`z=Z/Y`$. Its equation is $`H_s(1,z)=0`$, the chart $`s=1/x,\ z=x/y`$ at the origin. To check the chart at every depth, the coefficient $`1+a_2s+a_4s^2+a_6s^3`$ is a unit. The equation gives $`s=z^2`$ times a unit since
```math
s(1+(a_1+a_3s)z)=(1+a_2s+a_4s^2+a_6s^3)z^2
```
and $`p\mid z`$. In ordinary projective coordinates divided by $`y`$, this gives $`(x/y,1/y)=(z,sz)`$, with the inverse provided by the unique solution $`s`$ for each $`z`$ by smooth lifting at zero. Thus the two counts give all the points of the smooth model modulo $`p^e`$. Smooth lifting to depth $`e`$ from $`h`$ has constant multiplicity $`p^{e-h}`$. This proves (1).

## 2. A common family of weights

For studying the transition in the modulus it is useful to average the convolution powers from the companion note. This does not change either of its limits. Choose a nonnegative $`\rho\in C^\infty_c((1,2))`$ of integral one. With $`\mu_f=\int u f(u)du`$ define
```math
w_n(t)=\frac{\sum_j \rho(j/n)\Phi_j(t)}{\sum_j\rho(j/n)},\qquad
     g(t)=\mu_f^{-1}\rho(t/\mu_f),\qquad
 v_n=P(-\partial_t)(w_n*w_n).
```
Here $`P`$ is the fixed polynomial of the bounded contour in the companion note, $`P(s)=1-2s`$ at conductor 389. In the two sums of that note use $`w_n`$ in place of $`\Phi_n`$, and $`v_n`$ in place of $`\Psi_{2n}`$. The long estimate with exponential error follows by averaging its inversion formula over pairs of exponents $`j,k`$ between $`n`$ and $`2n`$.

For every fixed number of derivatives and $`\epsilon>0`$,
```math
n w_n(nt)=g(t)+O_\epsilon(n^{-1+\epsilon})        \tag{2}
```
uniformly, including these derivatives. All rescaled functions have support in one fixed compact interval of positive numbers. Here is a verification. Their Fourier transforms are the same weighted averages of $`M(i\xi/n)^j`$, with $`M`$ as in the companion. For $`|\xi|\le n`$, summation by parts $`L`$ times gives $`O_L((1+|\xi|)^{-L})`$. Indeed $`|1-M(i\xi/n)|\gg |\xi|/n`$ in this range, and the sum of absolute $`L`$-th differences of the normalized weights is $`O_L(n^{-L})`$. For $`|\xi|\ge n`$ use $`|M(i\xi/n)|\le\min(\eta,Cn/|\xi|)`$ with $`\eta<1`$ to obtain the same bound. In $`|\xi|\le n^\delta`$ with $`\delta<1/2`$, replacing the powers by $`\exp(i\mu_f \xi j/n)`$ and summing by a Riemann integral costs $`O((1+|\xi|)^2/n)`$. Fourier inversion with $`\delta`$ sufficiently small in terms of the derivative order and $`\epsilon`$ proves (2).

## 3. The short distribution for arbitrary tests

For a function $`D`$ of absolute value at most one on $`E(\mathbb Q)`$, weight the integer vectors in $`U(m)`$ by $`D`$ of the underlying rational point, leaving the other short factor $`U(l)`$ alone. Denote the resulting second sum by $`\mathcal C_n(D)`$. This is a finite prescription since the two quadratic equations have to vanish exactly on the support. To test reduction it suffices to divide each vector by its content and reduce the resulting projective point.

Write $`I_n(D)`$ for the integral (8) of the companion with $`w_n`$ and the weight $`D`$. Uniformly in $`D`$,
```math
\begin{split}
 I_n(D)&=-\frac2n\sum_{P\in E(\mathbb Q)} g(4H(P)/n)D(P)
                                          +O_\epsilon(n^{-1+\epsilon}),\\
 \mathcal C_n(D)&=\frac8{\pi^2} I_n(D) I_n(1)+O(e^{-c_1 n}),\\
 I_n(1)&=-\frac{\pi d}{2\sqrt R}+O_\epsilon(n^{-1+\epsilon}).
 \end{split}                                                       \tag{3}
```
As throughout, $`H`$ is the canonical height in the full $`x`$-height convention. In the proof of that integral, $`4\int K(u)w_n(2u+2h(P))du`$ can be replaced by $`-2g(4H(P)/n)/n`$ per point, with error $`O_\epsilon(n^{-2+\epsilon})`$, since $`\int K=-1/2`$, $`\int |uK(u)|du<\infty`$, and $`h(P)=2H(P)+O(1)`$. Here the factor from the two opposite vectors must be tracked in the change of variables. The differential $`dt=2du`$ and the factor two in the sum over rays give the factor four. Only $`O_E(n)`$ points occur by support. Möbius inversion and the Riemann sum argument are uniform for bounded $`D`$ because the full torus integral on each ray and its first derivative are bounded by summing $`|K|,|K'|`$ after grouping the multiples. For the unweighted smoothed height sum apply Poisson summation on the free point lattice. Its integral in basis coordinates is $`d\pi/(4\sqrt R)`$, and the error decreases faster than any power of $`n`$ because the rescaled test is smooth and fixed.

## 4. Joint finite localizations

Take an integer $`M`$ supported on good primes and put
```math
G_M=\prod_{p^j\parallel M}E(\mathbb Z/p^j),\quad
      J_M=\operatorname{im}(E(\mathbb Q)\to G_M),\quad
      I_M=[G_M:J_M].
```
Let $`D:J_M\to\mathbb C`$, $`|D|\le1`$, also denoting its pullback to rational points by $`D`$. Extend it by zero to $`G_M`$. Average the extension over the separate involutions $`P_p\mapsto -P_p`$ at the primes of $`M`$.

This average can be read on slopes modulo $`M^2`$. At $`p^j\parallel M`$ take any local point above the given slope modulo $`p^{2j}`$, using zero if there is none. Two such lifts reduce to the same point up to sign modulo $`p^j`$. In the first chart, substituting the root of one binary polynomial into the other gives a product of two differences divisible by $`p^{2j}`$, so at least one is divisible by $`p^j`$. In the second chart the leading coefficient in $`z`$ is a unit and the same proof applies. The two roots are interchanged by negation, including near infinity where the change extends by continuity. Write $`F_D`$ for this scalar slope function.

In the first sum of (2) of the companion note, with the weights of §2 here, retain $`M^2\mid q`$ and multiply the integral at the frequency pair $`(a,b)`$ by
$`I_M F_D([a-a_2b:b])`$. Call the result $`\mathcal A_{n,M}(D)`$. Then
```math
\mathcal A_{n,M}(D)
      =\frac{2\Omega_E c}{C_E}\ \frac1{|J_M|}
                   \sum_{x\in J_M}D(x) + O_E(M^C e^{-c_2 n})        \tag{4}
```
for positive constants $`C,c_2`$ independent of the modulus and the tests, with the fixed real weights understood.

To check this first take a product of local slope functions. The Chinese remainder theorem multiplies the primitive frequencies by local units, which do not change the slope. At $`p^j\parallel M`$ put $`h=2j,\ z=p^{-s}`$ and
$`T_F=(1-p^{-1})\int F(x(P))|\omega|_p`$.
By (1) the local Dirichlet factor is
```math
\sum_{e\ge h} B_e(F)z^e
                =\frac{z^h\big((1-z)B_h(F)+z T_F\big)}{1-z^2}.   \tag{5}
```
Thus the numerator replaces $`G_p(z)`$ in the product for $`H`$ in the companion note. At $`s=0`$ the ratio of the two numerators is the Haar probability average of $`F`$ on the curve. On the bounded contour and the original line the new numerator costs at most a fixed power of $`p^h`$, by the crude bound $`|B_h(F)|\le p^{2h}`$ for $`|F|\le1`$. The other local denominators $`(1-p^{-1-2s})L_p(E,1+s)^{-1}`$ are uniformly bounded away from zero there. These estimates use the product itself with local factors replaced, so zeros of the old numerator cause no difficulty. The same polynomial cost applies in the Poisson estimate of (9) of the companion.

Expand any joint function in indicators of the slope classes. Their number is at most $`M^2\prod_{p\mid M}(1+1/p)`$, and $`I_M`$ is also bounded by a fixed power of $`M`$. The product Haar average of the symmetrized extension is $`\sum_{x\in J_M}D(x)/|G_M|`$, since the separate sign changes preserve Haar measure. Multiplying by $`I_M`$ proves (4).

Let $`k_M`$ be the exponent of $`J_M`$. For $`k_M\le\sqrt n`$, (3) gives
```math
\mathcal C_n(D)=\frac{2d^2}{R}\ \frac1{|J_M|}\sum_{x\in J_M}D(x)
           + O_E(k_M/\sqrt n).                                    \tag{6}
```
Indeed in each torsion translate use the $`k_M^2`$ residue classes of the two free coordinates modulo $`k_M`$. In coordinates rescaled by $`1/\sqrt n`$ each grid has mesh $`k_M/\sqrt n`$. Summing the Riemann errors for the fixed smooth compactly supported test gives this bound, and uniform counting of the grid labels induces the uniform distribution on $`J_M`$. In particular if $`M\le n^{1/2-\delta}`$ for any fixed $`\delta>0`$, then $`k_M\le |G_M|\ll_\epsilon M^{1+\epsilon}`$ by the Hasse bound and smooth lifting, giving a power saving in the comparison of the normalized distributions. This range suffices for simultaneous tests at many primes. It does not establish a relation between the prefactors of (4) and (6).

## 5. A critical sequence at conductor 389

Continue with the curve of §5 of the companion note and the basis $`P=(0,0),\,Q=(1,0)`$ from [`descent-radii.md`](descent-radii.md). Use $`M=2^j`$ and $`h_j=5\cdot 2^{j-1}`$. The group $`G_M`$ is cyclic of order $`h_j`$, generated by $`P`$. Indeed $`P`$ is nonzero in the order-five group modulo two, $`Q=3P`$ there, and
```math
\frac{x}{y}(5P)=\frac{9462}{7003},\qquad
 \frac{x}{y}(5Q)=\frac{45026}{184729}.
```
Both have valuation one. The parameter $`z=x/y`$ is a uniformizer at the origin and its formal logarithm up to sign is
```math
\ell(z)=\int_0^z (1-2t^2+4t^3+9t^4)^{-1/2}dt .
```
In fact the second chart of §1 has equation
$`(z+2z^2)s^2+(1-z^2)s-z^2=0`$. Implicit differentiation gives the invariant differential $`-dz`$ divided by the partial derivative in $`s`$, which is the indicated square root with constant coefficient one. The power series under the integral has integral coefficients in $`\mathbb Z_2`$ by its expression as the inverse partial derivative, and no linear term. For $`v_2(z)\ge1`$, every term of degree $`m\ge3`$ in $`\ell(z)`$ has valuation at least $`m v_2(z)-v_2(m)>v_2(z)`$. Thus the logarithm preserves the valuation, and doubling raises it by one. This proves the cyclicity assertion and $`J_M=G_M`$.

Let $`k_j`$ be the unique coordinate of $`Q`$ relative to $`P\bmod 2^j`$. It is $`3\bmod5`$ and equals
$`\ell((x/y)(5Q))/\ell((x/y)(5P))\bmod 2^{j-1}`$.
In the ordinary Euclidean norm on basis coordinates the lattices
```math
\Lambda_j=\{(a,b)\in\mathbb Z^2:a+k_j b\equiv0\bmod h_j\}
```
have covolume $`h_j`$, are nested with successive index two, and have intersection zero. Choose shortest nonzero vectors $`u_j`$. There are infinitely many $`j`$ with $`u_j,u_{j+1}`$ independent. Otherwise the shortest vectors eventually lie on one rational line. The order of a fixed primitive vector on this line in the quotients then grows proportionally to $`2^j`$, since its multiple by five is a fixed nonzero formal point and its logarithm has finite valuation. This contradicts $`|u_j|=O(\sqrt{h_j})`$.

At every such independent step,
```math
h_j\le|\det(u_j,u_{j+1})|\le 2|u_j|^2,
```
since $`2u_j\in\Lambda_{j+1}`$. In fact the determinant has absolute value $`h_j`$. A planar lattice of area $`h`$ has first minimum squared at most $`2h/\sqrt3`$, by reducing a complementary basis vector along a shortest vector. Applying this at two adjacent levels bounds the determinant strictly below $`2h_j`$. It follows that along a subsequence the rescaled lattices $`L_j=h_j^{-1/2}\Lambda_j`$ have bases converging to a basis of a covolume-one lattice $`L`$. All their shortest lengths are at least $`1/\sqrt2`$.

The companion check [`circle-local.py`](../checks/circle-local.py) uses the original four-variable forms and Ramanujan sums to verify (1) on all the slope classes for
$`(p,e,h)=(2,2,1),(2,3,2),(2,4,2),(2,5,3),(3,2,1),(3,3,2),(5,2,1)`$.
It also computes $`k_j`$ by the logarithm, independently checks the first five levels by rational point addition and finds 86 independent steps in the first 256 choices of $`j`$, with its stated reduction convention. The infinite subsequence follows from the argument above independently of that count.

## 6. The limiting second moment

Along this subsequence take $`n/h_j\to\lambda\in(0,\infty)`$. Write $`\nu_{n,j}`$ for the signed measure on $`G_{2^j}`$ defined by $`\mathcal C_n(D)/\mathcal C_n(1)`$, and $`\sigma_{n,j}`$ for that defined by $`\mathcal A_{n,2^j}(D)/\mathcal A_{n,2^j}(1)`$. Both have mass one. From (4), the latter is exponentially close to uniform in total variation since $`2^j=O(n)`$.

Extend the canonical height $`H`$ to the positive definite quadratic form on $`\mathbb R^2`$ in the given point basis. Write
```math
B=\int_{\mathbb R^2}g(4H(v))\,dv=\frac{\pi}{4\sqrt R},\qquad
 f_{\lambda,L}(x)=\frac1{\lambda B}\sum_{v\in L}
                    g(4H(x+v)/\lambda)
       \quad(x\in\mathbb R^2/L).
```
This smooth density has integral one on the torus with its area measure. We claim
```math
\begin{split}
 h_j\sum_b \sigma_{n,j}(b)^2 &\longrightarrow 1,\\
 h_j\sum_b \sigma_{n,j}(b)\nu_{n,j}(b)&\longrightarrow 1,\\
 h_j\sum_b \nu_{n,j}(b)^2
     &\longrightarrow \int_{\mathbb R^2/L} f_{\lambda,L}(x)^2\,dx>1 .
 \end{split}                                                       \tag{7}
```
Indeed identify $`G_{2^j}`$ with the grid $`h_j^{-1/2}\mathbb Z^2/L_j`$. By (3) the weights of $`\nu_{n,j}`$, up to a total absolute error $`O_\epsilon(n^{-1+\epsilon})`$, are
$`h_j^{-1} f_{n/h_j,L_j}(x)`$
on this grid. The factor $`h_j`$ in (7) does not spoil convergence since the change in the square root of the rescaled second moment is at most $`O_\epsilon(\sqrt{h_j} n^{-1+\epsilon})`$. The tori identified by the converging bases have uniformly converging densities with bounded first derivatives. Their grid cells have diameter $`O(h_j^{-1/2})`$, giving the asserted integral by Riemann summation. The first and mixed limits follow from the exponential total variation bound and the bounded total variation of $`\nu_{n,j}`$.

**Strictness for every finite scale.** If the last integral were one, the density would be constant, so the Fourier transform of $`g(4H(x)/\lambda)`$ would vanish at every nonzero vector of $`L^\vee`$. A linear change of variables makes this a radial transform evaluated at all nonzero lengths in another planar lattice. Restriction of this transform to a complex line along a real coordinate gives an entire function of exponential type, nonzero at zero. Jensen's formula bounds its zeros in radius $`T`$ by $`O(1+T)`$.

On the other hand a planar lattice gives $`\gg T^{4/3}`$ distinct nonzero lengths through $`T`$. A circle of radius $`r\ge1`$ contains $`O(1+r^{2/3})`$ lattice points. Divide it into arcs of length at most $`c r^{1/3}`$. A triangle on one arc has area $`O(c^3)`$ by the chord and sagitta bounds, less than half the lattice covolume for small enough $`c`$. Thus each arc has at most two lattice points. Comparing with the $`\gg T^2`$ points in the disk proves the length estimate and gives the contradiction.

For small enough fixed $`\lambda`$ the supports of the translates in $`f_{\lambda,L}`$ are disjoint. In that range the last integral in (7) is exactly
```math
\frac{4\sqrt R}{\pi\lambda}\int g(t)^2\,dt .
```
For $`n/h_j\to\infty`$, the normalized short distribution instead approaches uniform in total variation, since the grid of each lattice coset rescaled by $`1/\sqrt n`$ has mesh $`O(\sqrt{h_j/n})`$ in these bounded shapes. In the other direction, if $`h_j/n\to\infty`$ with $`h_j`$ polynomially bounded in $`n`$, then
```math
n\sum_b\nu_{n,j}(b)^2\ \longrightarrow\
                           \frac{4\sqrt R}{\pi}\int g(t)^2dt .
```
Indeed the supported points of the main sum in (3) lie in a disk of radius $`O(\sqrt n)`$. They give distinct classes eventually by the shortest-vector lower bound. Apply ordinary lattice summation to the square of the test and use $`\sqrt n\, O_\epsilon(n^{-1+\epsilon})=o(1)`$. Meanwhile $`n\sum_b\sigma_{n,j}(b)^2\to0`$ by (4).

**Scope of the second moment.** On the critical subsequence choose any nonzero Fourier coefficient of the limiting density at a nonzero frequency. The same dual coordinates in the convergent bases induce nontrivial grid characters for large $`j`$. On these characters the short normalized evaluations have a nonzero limit and the long evaluations tend to zero. Thus a uniform proportionality at such levels would be false even if the scalar formula holds. On the original unnormalized measures the three limits in (7) acquire factors $`(2\Omega_E c/C_E)^2,\ (2\Omega_E c/C_E)(2/R),\ (2/R)^2`$, respectively. The Cauchy–Schwarz comparison cancels both scalars and yields only $`1\le\int f_{\lambda,L}^2`$. This leaves the unweighted comparison open.
