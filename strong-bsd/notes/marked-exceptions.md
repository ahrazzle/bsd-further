# A uniform finite set of exceptional primes in the local comparison

Use a fixed pair $`(A,h)`$, $`D=Ah`$, the two quotient curves $`X,X_0`$, $`x_0\in X(K)`$, the maps $`\pi:C\to X,\ \pi_0:X\to X_0`$, the degree $`d_0`$, and the symmetrized divisors
```math
Z_i(n)=\mathfrak D_i(n)^+
                    \qquad (i=1,2,\ n>0)
```
of [`marked-norms.md`](marked-norms.md). In particular these are the **sums** of the two orientations on the diagonal split-Cartan quotient. Write $`U_i,d_i,G_i,L_{i,\ell}`$ in the indexing of (1)–(2) of that note.

**Theorem.** There exists a finite set $`S`$ of rational primes, depending on the fixed curves and split multipliers, such that for every $`n>0`$, both $`i`$, and all $`v`$ of $`K`$ over $`\ell\notin S`$, the Néron symbol specified below satisfies
```math
I_v(Z_i(n),E_0)=
              \begin{cases}
                  L_{i,\ell}(n),&\ell\text{ inert or }\ell=3,\\
                  0,&\ell\text{ split}.
              \end{cases}                                          \tag{1}
```
This includes indices divisible by $`\ell`$. On the characteristic-zero side the complete projected coefficient satisfies
```math
36 U_i(n) =2 H_i(n)+\sum_{\ell\in S}\delta_{i,\ell}(n)\log\ell ,
                          \qquad \delta_{i,\ell}(n)\in\mathbb Q,    \tag{2}
```
where $`H_i`$ is the global pairing with the sign convention of §1. We do not identify $`S`$ with the primes of bad reduction. The conclusion for 3 in (1) is conditional on $`3\notin S`$, as for every other prime.

In addition to the analytic and canonical-model inputs of [`marked-green.md`](marked-green.md) and [`marked-norms.md`](marked-norms.md), use the usual Néron symbols on smooth projective curves, including the regular model interpretation of the finite symbols, the projection formula, and the Mordell–Weil theorem for the Jacobian over $`K=\mathbb Q(\sqrt{-3})`$. The finite-exception proof does not require a Gross–Zagier or local deformation calculation. For §4 only we use also the good Hecke action and transfer of [`marked-norms.md`](marked-norms.md).

## 1. The test class, the signs and the field normalization

For any fixed finite list of indices choose a $`K`$-rational divisor $`R`$ of degree one with rational coefficients on $`X_0`$, avoiding the images of all the supports in that list. We may impose
```math
\bar R=(W_0)_* R
```
where $`W_0`$ is the involution on $`X_0`$ induced by $`j^{-1}`$ as in [`marked-norms.md`](marked-norms.md). Indeed take a closed point outside all the specified supports and their transforms, divide by its degree and average with the image of its conjugate under $`W_0`$. Set
```math
E_0=[x_0]-\frac1{d_0}\pi_0^* R .
```
Here the notation for $`E_0`$ allows this choice to be made separately for each finite list. No global choice avoiding infinitely many points is needed. By $`\pi_{0*}Z_i(n)=0`$ and the projection formula, changing $`R`$ has zero pairing with $`Z_i(n)`$ at each place where the two choices are defined. Also in the global height pairing the class of $`E_0`$ may be fixed once and for all, since it is paired only against classes in the kernel of $`\pi_{0*}`$. All divisors in the local symbols are taken with disjoint supports.

Use a finite place $`v`$ above a rational prime $`\ell`$, normalized valuation $`\operatorname{ord}_v`$ taking value one on a uniformizer, and $`f_v=[\kappa(v):\mathbb F_\ell]`$. Let $`I_v(Z,E)`$ be the rational Néron intersection symbol, so
```math
I_v(\operatorname{div}F,E)=\operatorname{ord}_v F(E).
```
For rational divisors the identity is interpreted by clearing denominators. In terms of a regular proper model this is the intersection of the closure of $`E`$ with the closure of $`Z`$ corrected by a vertical rational divisor to be orthogonal to all components of the special fiber. This definition includes the vertical corrections at bad places. In particular the symbol is rational and only finitely many places contribute for each fixed pair.

At the unique complex place use
```math
I_\infty(Z,E)=\sum_{x} E(x)\,g_Z(x),
             \qquad I_\infty(\operatorname{div}F,E)=-\log|F(E)|.
```
Here $`E(x)`$ denotes the multiplicity at $`x`$, $`g_Z`$ is the logarithmic Green potential with positive Laplacian $`2\pi Z`$, and the complex modulus is the ordinary modulus. The additive constant is irrelevant. Put
```math
H(Z,E)=-I_\infty(Z,E)
               -\frac12\sum_\ell\left(\sum_{v\mid\ell}
                                       f_v I_v(Z,E)\right)\log\ell,
                        \qquad H_i(n)=H(Z_i(n),E_0).               \tag{3}
```
This fixes the convention by the negative of the absolute global Néron pairing of divisors. The factor $`1/2`$ is division by $`[K:\mathbb Q]`$, with one complex place of local degree two and the indicated residue degrees in the finite valuation convention. For example for a principal divisor the quantity before negation is
```math
-\log|F(E)|+\tfrac12\log|\mathrm N_{K/\mathbb Q}F(E)|=0.
```
Bilinearity, symmetry and this vanishing give a well-defined bilinear pairing on the degree-zero divisor classes with rational coefficients. This is the Jacobian height normalization in which the polarization of a quadratic Néron–Tate height on the diagonal gives twice that height. Only the explicit definition (3) and factorization through divisor classes are needed below.

## 2. The archimedean scale

For $`Z=Z_i(n)`$, by (4) of [`marked-norms.md`](marked-norms.md) the sum of the two corresponding divisors on $`C`$ is $`2\pi^* Z`$, where $`\pi^*`$ here is the pullback by the map $`\pi`$. Its mean-zero Green potential $`g`$ has $`g(z_0)=36G_i(n)`$, since each orientation gives $`18G_i(n)`$ and the norm count is unchanged on conjugating the two coordinates. The deck average of $`g`$ over the cover $`C\to X_0`$ is zero. Indeed the divisor pushes forward to zero, so the deck average is harmonic and has mean zero. Also
```math
g=2 g_Z\circ\pi+c
```
for a constant $`c`$, by pullback of logarithmic singularities including their ramification indices. In the fiber above any point $`y`$ in the support of $`R`$, uniform deck averaging gives
```math
0=\frac2{d_0}\sum_{x\in\pi_0^{-1}(y)}
                                     e(x/y)\,g_Z(x)+c,
```
where $`e(x/y)`$ is the ramification index. Summing against the degree-one $`R`$ and subtracting this average at $`z_0`$ yields
```math
I_\infty(Z_i(n),E_0)=18G_i(n).           \tag{4}
```
Thus the use of both orientations cancels the two-sign multiplicity in the pullback. There is no extra degree from the auxiliary cover or the complex embedding.

Set $`e_\ell L_{i,\ell}(n)=0`$ for split primes and use $`e_\ell=2`$ inert, $`e_3=1`$, as in [`marked-norms.md`](marked-norms.md). Define
```math
\delta_{i,\ell}(n)=
                 \sum_{v\mid\ell} f_v I_v(Z_i(n),E_0)
                                      -e_\ell L_{i,\ell}(n).
```
Substitute (4) into (3) and use $`U_i=d_i-G_i`$ with (2) of [`marked-norms.md`](marked-norms.md). This gives the exact identity
```math
36U_i(n)-2H_i(n)=\sum_\ell\delta_{i,\ell}(n)\log\ell    \tag{5}
```
with finite support for each $`n`$. The sign can also be checked on a principal combination $`bP Z_i(n)=\operatorname{div}F`$ of [`marked-norms.md`](marked-norms.md). Its symbol is $`\operatorname{ord}_v(u)/d_0`$, where $`u=F(x_0)^{d_0}/\mathrm{Nm} F`$. The rational product formula there then gives $`b(P L_{i,\ell})(n)`$ at nonsplit primes and zero at split primes. At 3 the factor $`e_3=1`$ is accompanied by $`\operatorname{ord}_v(3)=2`$. At inert primes $`e_\ell=2`$ and $`\operatorname{ord}_v(\ell)=1`$. This agrees with (5).

## 3. Proof of uniform finite support

Take a rational Fourier basis of the fixed weight-two cusp space at level $`L_D`$. It follows that all the values $`U_i(n)`$, for the two fixed forms and for all positive integers $`n`$, belong to a single finite-dimensional vector space over $`\mathbb Q`$ inside $`\mathbb C`$. By descent in [`marked-norms.md`](marked-norms.md), $`Z_i(n)`$ represent points of the fixed group $`\operatorname{Jac}(X)(K)`$. By Mordell–Weil this group has finite rank. Bilinearity of (3) and the fixed choice of test class for the global pairing show that all $`H_i(n)`$ lie in a single finite-dimensional rational vector space as well.

Consequently the $`\mathbb Q`$-span of the left sides of (5) is finite-dimensional. Select a finite basis of this span **from the left sides themselves**. By (5) each basis element involves finitely many rational prime logarithms. Let $`S`$ be the union of those prime supports. Since the $`\log\ell`$ for rational primes are linearly independent over $`\mathbb Q`$ by unique factorization, (5) now gives
```math
\delta_{i,\ell}(n)=0
                         \qquad(\ell\notin S,\ i=1,2,\ n>0).
```
The argument does not use independence over a field containing the Fourier or height values. Only rational linear combinations occur. This proves (2) and the uniform support statement for the sums of the finite symbols.

For inert and ramified primes the asserted (1) follows at once from the residue degree. At a split prime (5) gives the sum of the two finite symbols. They are equal, since $`\bar Z_i(n)=W_* Z_i(n)`$ by (5) of [`marked-norms.md`](marked-norms.md), $`\bar E_0=W_* E_0`$ by construction, and Néron symbols are invariant under the conjugate-field identification and the simultaneous action of a curve automorphism. This proves (1) at the split primes as well.

The finite set in this proof is independent of *all* indices at this fixed level. It may depend on the auxiliary inert prime power in the second case of [`marked-norms.md`](marked-norms.md). The finite-dimensional argument gives no numerical bound on the exceptional primes and does not identify a basis of the real numbers on the left of (5).

## 4. A finite test on any Hecke orbit

There is a second way to choose a finite list when the indices are restricted to one good Hecke orbit. It avoids dependence on linear relations among real values. Fix any $`n_0\ge1`$ supported on primes of $`3D b_0`$, with $`n_0=1`$ allowed. Vary $`n=n_0 m`$ with $`(m,3D b_0)=1`$. Use the finite-dimensional rational representation
```math
V=S_2(\Gamma_0(L_D),\mathbb Q)
                                      \ \oplus\ H_1(X(\mathbb C),\mathbb Q).
```
Here the first summand uses the rational Fourier structure. The Hecke operators in the second act by their correspondences on the compact curve. Choose a basis of
```math
\mathscr A=\operatorname{span}_{\mathbb Q}
                      \{T_m|V:(m,3D b_0)=1\}
                       \subset\operatorname{End}_{\mathbb Q}(V)
```
from the indicated operators, say $`T_{m_1},\ldots,T_{m_j}`$. For any relation $`T_m=\sum_a r_a T_{m_a}`$ there, one has for every rational prime $`\ell`$
```math
\delta_{i,\ell}(n_0 m)
                         =\sum_{a=1}^j r_a\,\delta_{i,\ell}(n_0 m_a).
                                                                        \tag{6}
```
Indeed $`U_i(n_0m)`$ is the $`n_0`$-coefficient of $`T_m U_i`$, since $`m`$ is coprime to $`n_0`$. Also
```math
Z_i(n_0m)=T_m Z_i(n_0)
```
by (6) of [`marked-norms.md`](marked-norms.md) and the ordinary good-prime recursion. Its proof works for every prime not dividing $`3D b_0`$, since the order is maximal there and the extra coprimality to $`N`$ in that note is used just for preserving $`f`$. Any rational relation among the correspondences on $`H_1(X,\mathbb Q)`$ is also a relation on the Jacobian up to isogeny, by the action on its rational period lattice. Thus $`H_i(n_0m)`$ satisfies the same relation. Apply (5) and prime-log independence. This proves (6).

In particular the comparison at any given prime over this entire orbit follows by checking the indicated finite list of local symbols against the explicit finite counts. A sufficient exceptional set for that orbit is the union of the supports at the finite list. As another consequence, each sequence $`\delta_{i,\ell}(n_0 m)`$ on the good integers is a linear combination of a finite set of normalized weight-two Hecke eigenvalue sequences. Indeed (6) makes it a functional on the finite Hecke algebra, which is simultaneously diagonalizable over $`\mathbb C`$. For the curve summand use the decomposition of complex cohomology into the holomorphic differential space and its conjugate, and Jacquet–Langlands as in [`marked-norms.md`](marked-norms.md). In particular
```math
\delta_{i,\ell}(n_0m)
                              \ll_{n_0}\tau(m)\sqrt m
                        \qquad ((m,3D b_0)=1)
```
by the Hecke bound, with fixed data understood. One can take a common constant over $`\ell`$ by §3.

Removing every exceptional coefficient, or proving vanishing of its projection on the desired newforms, requires more than finite support or the Hecke bound. These results give an exact comparison outside a uniform finite set and the finite-orbit test. They do not prove the global comparison $`U_i(n)=H_i(n)/18`$ in general.
