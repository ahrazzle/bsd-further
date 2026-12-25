# Rational products for principal Hecke combinations of the CM divisors

This is an arithmetic comparison for a specified subspace of the divisors in [`marked-green.md`](marked-green.md). We use both choices of the split-column orientations. The result gives rational numbers whose individual prime valuations are the finite quaternion counts, including the vanishing at split primes. It applies to each of the fixed surfaces of [`marked-fixed.md`](marked-fixed.md) and also at an arbitrary auxiliary inert prime outside the base level. It does not identify the heights of nonprincipal divisor classes.

Take $`K=\mathbb Q(\sqrt{-3})`$, $`\mathcal O=\mathcal O_K`$, $`N=19040`$, and the four split multipliers and $`b_0`$ of [`marked-green.md`](marked-green.md). Use either of the following pairs $`(A,h)`$.
* $`A=N/p`$ for $`p=5`$ or $`17`$, and $`h=1`$.
* $`A=N`$ and $`h`$ an odd power of any inert prime $`l\nmid3Nb_0`$.

Put $`D=Ah`$, $`L_D=3D b_0`$. In both cases $`3\nmid D,\ D\equiv1\bmod3`$, and $`B_D=K+Kj,\ j^2=D,\ j x=\bar x j`$ is an indefinite division algebra. We use [`marked-green.md`](marked-green.md) with $`N`$ there replaced by $`A`$. Denote its holomorphic cuspidal projections at level $`L_D`$ by $`U_i`$, so that
```math
U_i(n)=d_i(n)-G_i(n),\qquad i=1,2.                     \tag{1}
```
Here $`d_i(n)=d^i_{h,n}`$, $`G_i(n)=G^i_{h,n}`$ in the indexing of [`marked-green.md`](marked-green.md), with the two columns of (5) there. This indexing is reversed in §3 of [`marked-fixed.md`](marked-fixed.md). For each inert prime $`\ell`$ or $`\ell=3`$, let $`L_{i,\ell}(n)`$ be the finite weighted count in (11) of [`marked-green.md`](marked-green.md). Explicitly the two conditions are
```math
\begin{array}{c|c|c}
      i&\text{norm equation for nonzero }x,y\in\mathcal O &u_i\\\hline
      1&h\,\mathrm N(x)+A\ell\,\mathrm N(y)=n&y\\
      2&D\,\mathrm N(y)+\ell\,\mathrm N(x)=n&x.
 \end{array}
```
The weight is $`(1+v_{\mathfrak l}(u_i))W_i(x,y)`$ at the sole prime $`\mathfrak l`$ of $`K`$ above $`\ell`$. We therefore have
```math
d_i(n)=-\frac1{36}
                  \sum_{\ell}e_\ell L_{i,\ell}(n)\log\ell,\qquad
                     e_\ell=\begin{cases}
                        2&\ell\text{ inert},\\ 1&\ell=3.
                     \end{cases}                                   \tag{2}
```

Use a rational polynomial $`P`$ in good Hecke operators $`T_l`$, $`l\nmid 3N D b_0`$, acting on sequences by
```math
(T_l v)(n)=v(ln)+l v(n/l),
```
with noninteger indices zero. We require $`P U_i=0`$ and that $`P`$ annihilate the Jacobian of the diagonal split-Cartan quotient $`X`$ in §1. In §4 we show that such polynomials can be chosen with $`P f=f`$ for the original normalized elliptic newform $`f`$. Take $`b>0`$ an integer such that $`bP`$ has integral coefficients. Write $`d_0=[X:X_0]`$ for the degree of the map to the quotient without the auxiliary split level.

**Product formula.** Let $`\mathfrak D_i(n)^+`$ be the sum of the two oriented divisors on $`X`$ defined in §1. There is a function $`F\in K(X)^\times`$ with divisor $`bP\mathfrak D_i(n)^+`$. Its function-field norm $`c=\mathrm{Nm}_{X/X_0}F`$ is constant in $`K^\times`$. For the indicated CM point $`x_0\in X(K)`$ one has
```math
\boxed{\displaystyle
      u=\frac{F(x_0)^{d_0}}{c}\in\mathbb Q^\times,\qquad
      |u|=\prod_{\ell\ {\rm inert}\ \text{or}\ \ell=3}
                        \ell^{\,b d_0 e_\ell (P L_{i,\ell})(n)/2}.}   \tag{3}
```
Only finitely many primes occur at a fixed index after a fixed polynomial. Each exponent in (3) is an integer. In particular the quotient does not depend on the multiplicative normalization of $`F`$.

### Imported results

In addition to the inputs of [`marked-green.md`](marked-green.md) and [`marked-spectrum.md`](marked-spectrum.md) we use the standard canonical model and reciprocity theorem for indefinite quaternionic Shimura curves in the following form. For an open compact unit group $`U`$ containing the finite central integral units, use the double quotient
```math
B_D^\times(\mathbb Q)\backslash
       ((\mathbb H^+\cup\mathbb H^-)\times
                                  B_D^\times(\mathbb A_f)/U)
```
for the complex points. The model is over $`\mathbb Q`$, the maps changing level and the finite adelic Hecke correspondences are algebraic over $`\mathbb Q`$, and complex conjugation is $`[z,g]\mapsto[\bar z,g]`$. At a CM lift fixed by $`K^\times`$, reciprocity over $`K`$ acts on $`[z_0,g]`$ by left multiplication of $`g`$ by the embedded finite idèle of $`K`$, possibly inverted or conjugated according to convention. All that is used about this convention is that the finite integral units range over the same group. The CM points are algebraic. These statements are used for the full order unit level and its diagonal split-Cartan sublevel. Their norm maps on units are onto $`\widehat{\mathbb Z}^{\,\times}`$, so there is a single connected component, as also follows from strong approximation of the norm-one group.

In §4 only we also use the standard Jacquet–Langlands transfer of the weight-two holomorphic differential space to cuspidal automorphic representations on $`\operatorname{GL}_2/\mathbb Q`$, with matching good Hecke eigenvalues. A division prime has discrete-series local transfer. A split prime of full maximal compact level is unramified. We use strong multiplicity one and the rational Hecke structure. These are imported classical inputs. No arithmetic intersection formula or Gross–Zagier formula is used in the proof of (3).

## 1. The two quotient curves and their divisors

Write $`\mathcal O_D=\mathcal O+\mathcal O j`$, $`\Gamma_D=\mathcal O_D^1`$, and $`\Gamma`$ for its principal subgroup modulo $`b_0\mathcal O_D`$. Put $`C=\Gamma\backslash\mathbb H`$. At $`l\mid b_0`$ we use the split matrix coordinates
```math
a+cj\longmapsto
           \begin{pmatrix}
               a_{\pi_l}&D c_{\pi_l}\\
               c_{\bar\pi_l}&a_{\bar\pi_l}
           \end{pmatrix}.
```
Use the two choices $`\mathfrak o=(\pi_l)_{l\mid b_0}`$ and
$`\mathfrak o^*=(\bar\pi_l)_{l\mid b_0}`$, with all split primes exchanged together. The diagonal subgroup modulo each split prime is independent of these choices. Take $`U_0=\widehat{\mathcal O}_D^\times`$ and $`U`$ its subgroup reducing to a diagonal matrix at each $`l\mid b_0`$. Let $`\Gamma_\Delta\subset\Gamma_D`$ be the corresponding norm-one subgroup. Thus the two canonical curves at $`U,U_0`$ have uniformizations
```math
X=\Gamma_\Delta\backslash\mathbb H,\qquad
                  X_0=\Gamma_D\backslash\mathbb H .
```
We denote their maps by $`\pi:C\to X`$, $`\pi_0:X\to X_0`$. These are maps of the underlying compact Riemann surfaces. The degree $`d_0`$ is $`[\Gamma_D:\Gamma_\Delta]`$. The group $`\Gamma_\Delta`$ contains both signs, whereas only the positive sign is in $`\Gamma`$.

For the norm assertion in the imported results, away from 3 the units of $`\mathcal O_{K,v}`$ already have surjective norm at the split and unramified primes and lie in $`U`$. At 3 the scalar squares include every unit of class one, and the norm of the order unit $`j`$ is $`-D\equiv-1\bmod3`$. This proves the assertion. For the CM point $`x_0=[z_0,1]`$ the reciprocity action of every finite integral unit of $`K`$ is trivial, since those units are in $`U`$. The class number of $`K`$ is one, giving $`x_0\in X(K)`$.

For $`i=1,2`$ put $`b_i=h,D`$, respectively, and use actual quaternion elements
```math
\mathcal S_i(n)=\{\alpha\in b_i\mathcal O+\mathcal O j:
                                       \operatorname{nrd}\alpha=b_i n\}.
```
These are precisely the sets of (5) of [`marked-green.md`](marked-green.md). For an orientation $`\mathfrak o`$, weight the first column by the product of
```math
(1-l\,\mathbf1_{v_1=0})(1-\mathbf1_{v_2=0})
```
at the first two split primes and the coordinate-swapped weight at the last two for $`i=1`$. Reverse the choices for $`i=2`$. Denote the product by $`W_i^{\mathfrak o}`$. It is invariant under the diagonal subgroup on the left, and also under right multiplication by local units of $`\mathcal O_K`$. Define on $`X`$
```math
\mathfrak D_i^{\mathfrak o}(n)=
           \sum_{\alpha\in\Gamma_\Delta\backslash\mathcal S_i(n)}
                          W_i^{\mathfrak o}(\alpha)[\alpha z_0],
          \qquad
     \mathfrak D_i(n)^+=
                 \mathfrak D_i^{\mathfrak o}(n)+
                             \mathfrak D_i^{\mathfrak o^*}(n).
```
On $`C`$ use $`\mathcal D_i^{\mathfrak o}(n)`$ for the divisor with $`\Gamma`$ in the denominator, exactly as in [`marked-green.md`](marked-green.md). Then
```math
\mathcal D_i^{\mathfrak o}(n)=2\pi^*\mathfrak D_i^{\mathfrak o}(n),
               \qquad \pi_{0*}\mathfrak D_i^{\mathfrak o}(n)=0.     \tag{4}
```
Indeed the action on quaternion elements is free. On the points the two signs act identically, so the orbit sum with both signs has twice the multiplicity of the divisor pullback, including all ramification indices. The pushforward assertion follows from the zero sum of the weights on the full norm-one orbit, using surjectivity at the split primes by strong approximation. In particular all these divisors have degree zero. Their supports avoid the specified CM point since a term with lower norm coordinate zero has zero weight. Diagonal invariance gives the same avoidance at every lift under $`\pi`$.

### Descent over $`K`$

Each oriented divisor on $`X`$ is defined over $`K`$. For a term $`[\alpha z_0]=[z_0,\alpha^{-1}]`$, take a reciprocity unit $`t\in\widehat{\mathcal O}_K^\times`$. Its transform is $`[z_0,t\alpha^{-1}]`$. The left finite coset $`U\alpha t^{-1}`$ contains a rational element $`\alpha'`$ of norm $`b_i n`$. In fact the norm condition has a solution in the coset by surjectivity of the norm on $`U`$. Use strong approximation on the norm-one group after fixing the rational element $`\alpha`$ of that norm to obtain the rational representative. The coset is open in the fixed-norm locus. Every such $`\alpha'`$ belongs to $`\mathcal S_i(n)`$, since the lattice is a left ideal of the order and is stable on the right under $`\mathcal O_K^\times`$ locally. The split weights are unchanged. Two rational representatives of this norm in the same coset differ by $`\Gamma_\Delta`$. These operations permute the element orbits with inverse from $`t^{-1}`$, and $`[z_0,\alpha'^{-1}]=[z_0,t\alpha^{-1}]`$. The argument counts possibly coincident points with their multiplicities. This proves descent.

The element $`j`$ normalizes both levels, as conjugation by $`j`$ sends $`a+cj`$ to $`\bar a+\bar c j`$ and exchanges the split coordinates. Let $`W`$ denote right translation by $`j^{-1}`$ on the double quotient. This is an involution over $`\mathbb Q`$ compatible with $`\pi_0`$, since its square is the rational scalar $`1/D`$. On the two half-planes $`j z_0=\bar z_0`$, as $`j`$ normalizes $`K`$ and has negative determinant. Thus
```math
\overline{x_0}=W x_0,\qquad
         \overline{[\alpha z_0]}=W[(j^{-1}\alpha j) z_0] .
```
Indeed in the double quotient the conjugate point is $`[z_0,j^{-1}\alpha^{-1}]`$. Conjugation of $`\alpha`$ by $`j`$ exchanges the two column orientations. Consequently
```math
\overline{\mathfrak D_i(n)^+}= W\mathfrak D_i(n)^+ .    \tag{5}
```

## 2. The good Hecke action

For $`l\nmid 3N D b_0`$ one has
```math
T_l\mathfrak D_i^{\mathfrak o}(n)
               =\mathfrak D_i^{\mathfrak o}(ln)
                                 +l\,\mathfrak D_i^{\mathfrak o}(n/l).
                                                                        \tag{6}
```
Here $`T_l`$ on points is the unnormalized degree $`l+1`$ correspondence. The order at $`l`$ is a full split matrix order, since $`l`$ is prime to $`3D`$. For example at an inert $`l`$ use the unramified norm model as in [`marked-fixed.md`](marked-fixed.md) §4, and at a split $`l`$ use the displayed matrix coordinates with $`D`$ a unit. The double coset on $`X`$ is represented by matrices of norm $`l`$ in $`\mathcal O_D`$ with diagonal reductions at $`b_0`$. Modulo left $`\Gamma_\Delta`$, the representatives are in bijection with the $`l+1`$ row lattices of index $`l`$ locally at $`l`$. At the other primes the required units of norm $`l`$ exist by §1. The global existence for each local choice follows as in [`marked-fixed.md`](marked-fixed.md) §4 by strong approximation at fixed positive norm. All positive rational norms occur by Meyer's theorem for the indefinite form $`\operatorname{nrd}(x)-c t^2`$ in five variables, $`c>0`$ rational, since $`B_D`$ is division. In the double quotient the inverse of each matrix acts on the right, representing the same spherical double coset after multiplication by the rational central scalar $`l`$. This gives the stated point action, with stabilizers counted by the coset prescription.

For the multiplicities consider $`\xi=\beta\alpha\in\mathcal S_i(ln)`$, with $`\operatorname{nrd}\beta=l,\ \alpha\in\mathcal S_i(n)`$. At $`l`$ one chooses the intermediate row lattice of $`\alpha`$, containing that of $`\xi`$ with relative index $`l`$. Each choice is realized by an integral factorization. To see this choose the determinant $`b_i n`$ for the basis of that row lattice and use $`\beta=\xi\alpha^{-1}`$. At the other primes choose $`\beta`$ a unit of norm $`l`$, with diagonal reductions at $`b_0`$, and use $`\alpha=\beta^{-1}\xi`$. Strong approximation for $`\alpha`$ with its norm fixed realizes all these open conditions. Two choices for the same intermediate lattice differ by a middle element of $`\Gamma_\Delta`$, using the same row lattice at $`l`$ and the unit conditions elsewhere. Each factorization therefore occurs once in the iterated coset sum. Its weight is $`W_i^{\mathfrak o}(\xi)`$.

The number of intermediate lattices is one for cyclic quotient and $`l+1`$ for quotient with two-dimensional $`l`$-torsion. The latter case is exactly $`\xi\in l\mathcal O_D`$. Dividing by $`l`$ there gives an element of $`\mathcal S_i(n/l)`$ with the same split weights and the same point. This proves (6). In particular an arbitrary polynomial in the indicated operators acts on the entire divisor sequence by the Fourier coefficient rule. It commutes with $`W`$, which at a good prime comes from an order unit, and its action is compatible with the pushforward to $`X_0`$. The same conclusions about zero pushforward and avoidance of $`x_0`$ also follow termwise from (6) and (4).

## 3. The rational function and its norm

Since $`P`$ annihilates the Jacobian, $`bP\mathfrak D_i(n)^+`$ has trivial degree-zero divisor class. It is a $`K`$-rational divisor. Riemann–Roch and base change, or descent of a principal function by Hilbert 90, therefore give $`F\in K(X)^\times`$ with precisely this divisor. The divisor of its norm $`c`$ vanishes by (4) and (6), so $`c\in K^\times`$. Equation (5) and commutation with $`P`$ show
```math
W^*\bar F=\alpha F\qquad(\alpha\in K^\times).
```
Taking norms down to $`X_0`$, using compatibility of $`W`$, gives $`\bar c=\alpha^{d_0}c`$. As $`\overline{x_0}=W x_0`$, it follows that $`F(x_0)^{d_0}/c`$ is fixed by conjugation. The evaluation is defined and nonzero by the support statement in §2. This proves $`u\in\mathbb Q^\times`$.

Write $`g_{\mathcal D}`$ for the mean-zero Green potential on $`C`$, so $`\Delta g_{\mathcal D}=2\pi\mathcal D`$ for the positive Laplacian. For either orientation one has
```math
g_{\mathcal D_i^{\mathfrak o}(n)}(z_0)=18 G_i(n).
```
This is [`marked-green.md`](marked-green.md) (6)–(7). The other orientation has the same value since the norm representations and the negative norm coordinate in the kernel are unchanged upon conjugating both $`x,y`$. By (4) and (6), applying $`bP`$ in the index of the summed sequence of divisors on $`C`$ gives $`2\operatorname{div}(F\circ\pi)`$. Its mean-zero potential at $`z_0`$ is
```math
-2\log |F(x_0)|+\frac2{d_0}\log|c|
                              =-\frac2{d_0}\log|u|.
```
Indeed the integral mean of $`\log|F\circ\pi|`$ over $`C`$ is $`\log|c|/d_0`$, by averaging first over the fibers to $`X_0`$ away from the finitely many branch and divisor points. The logarithmic singularities are integrable, and the hyperbolic area measure on the cover gives the uniform fiber average. The sign is from $`\Delta\log|F|=-2\pi\operatorname{div}F`$.

On the other hand the summed potential at $`z_0`$ is $`36b(P G_i)(n)`$. Hence (1), $`P U_i=0`$, and (2) give
```math
\log|u|=-18 b d_0(P G_i)(n)
                       =\frac{b d_0}2
                                \sum_\ell e_\ell(P L_{i,\ell})(n)\log\ell .
```
This proves (3). To see the integrality statement directly, clear the finitely many rational denominators and compare prime valuations in $`\mathbb Q^\times`$. This argument identifies the valuations of the normalized rational function value, including zero at split primes. It does not presume that an individual term of (2) is already the entire local intersection of an unprojected divisor on a particular regular model.

## 4. Choosing the polynomial while preserving the elliptic projection

We can require simultaneously that $`P`$ kill the whole $`S_2(\Gamma_0(L_D))`$ apart from the $`f`$-isotypic component and act by the identity on $`f`$, even if $`f`$ is absent from this space. Indeed the $`f`$-isotypic component of $`U_i`$ is zero. This is automatic for $`A=N/p`$. For $`A=N`$ it follows from (6)–(9) of [`marked-spectrum.md`](marked-spectrum.md), applied to all copies of $`f`$, since $`L(f,1)=L'(f,1)=0`$. This second assertion uses the fixed-curve rank input of [`marked-eisenstein.md`](marked-eisenstein.md).

No $`f`$-system occurs on the holomorphic differentials of $`X`$. For $`A=N/p`$ the quaternionic level at $`p`$ is the full split maximal compact subgroup. Its transfer is unramified there whereas $`f`$ has conductor exponent one. For $`A=N`$ the additional inert prime dividing $`h`$ to odd order is a division prime of $`B_D`$, since the local unit part is irrelevant to the odd valuation in the unramified quadratic norm test. Its transfer is discrete series, whereas $`f`$ is unramified there. Thus in either case the claimed absence follows by Jacquet–Langlands and strong multiplicity one.

For each of the finitely many other eigensystems in the two spaces choose a good prime $`l`$ at which its eigenvalue $`a`$ differs from $`a_l(f)`$. If $`m_a`$ is the minimal polynomial of $`a`$ over $`\mathbb Q`$, the operator
```math
m_a(T_l)/m_a(a_l(f))
```
kills that system and preserves $`f`$, since $`a_l(f)`$ is rational. Multiply these factors. The good Hecke operators are commuting and self-adjoint in the trivial central character convention used here. The polynomial acts by zero on the holomorphic differentials of $`X`$, hence annihilates its Jacobian after clearing denominators, since a homomorphism of complex abelian varieties with zero differential is zero. This produces the required $`P`$. The construction permits any fixed finite list of these surfaces by taking the union of the unwanted systems and avoiding the finite set of bad primes.

For the two fixed surfaces $`A=N/5,N/17`$, take a single polynomial for both. Any realization $`T_B`$ of $`\mathcal T`$ at level $`L`$ may be replaced by $`T_B\circ P`$ on Fourier sequences, with an enlarged finite bound. It still realizes $`\mathcal T`$ since $`P`$ is self-adjoint and preserves $`f`$. This polynomial commutes with $`Q_p`$ of [`marked-fixed.md`](marked-fixed.md) (2) by the coefficient formula, since every prime in $`P`$ is different from $`p`$. Consequently in the fixed Green contribution to (1) of that note, with this choice of realization, every term after moving $`P`$ to the Green sequences is $`-\log|u|/(18 b d_0)`$ for the rational quantity in (3), with the indicated indexing reversal. Only finitely many coefficient shifts occur in $`P`$, and absolute convergence there follows for each of them from [`marked-fixed.md`](marked-fixed.md) (8).

This last application concerns the correction for the specified realization. Different extensions of $`\mathcal T`$ to sequences away from the base level can change the individual terms. In particular there is no simultaneous projection asserted for an infinite set of auxiliary primes. At any one such prime the product formula proves a comparison for the principal Hecke combinations. Their defining polynomial removes the complementary nonzero newform projections containing the first derivatives. Their determination and the comparison with the two-point regulator on the original elliptic curve remain separate problems.
