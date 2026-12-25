# Inert specialization on first-order deformations

Use the dyadic tower of $`E:y^2+y=x^3+x^2-2x`$ over $`K=\mathbb Q(i)`$, with $`N=389`$, and the odd index $`J_a`$ of [`dyadic-reflection.md`](dyadic-reflection.md). Let $`a\ge6`$ and let $`\ell`$ be a prime divisor of $`J_a`$. Put
```math
e=v_2(\ell^2-1)-1,\qquad b=2^e .
```
Then $`\ell>47,\ e\ge4`$ by [`dyadic-fricke.md`](dyadic-fricke.md), so $`\ell\ne N`$. We prove the following estimate if $`\ell\equiv3\bmod4`$ and $`a\ge3e`$:
```math
\boxed{\quad 2^a\le156\big((a-3e+1)^2+e/2+3\big)b^3\ell^2.\quad}   \tag{1}
```
Together with [`dyadic-ordinary.md`](dyadic-ordinary.md) this gives, for every prime divisor and every $`a\ge6`$,
```math
\boxed{\quad \ell+1\ \ge\ \left(\frac{2^a}{156a^2}\right)^{1/5}.
                   \quad}                                        \tag{2}
```
The first new consequence for entire residue classes is
```math
\boxed{\quad a\ge63,\quad \ell\mid J_a
                       \quad\Longrightarrow\quad\ell\equiv\pm1\bmod32.\quad} \tag{3}
```
We use [`dyadic-ordinary.md`](dyadic-ordinary.md) §§1 and 3 for the unramified character and the frame curve, [`dyadic-marked.md`](dyadic-marked.md) for the spectral pair and the marked transition, and the supersingular graph inputs of [`dyadic-nonvanishing.md`](dyadic-nonvanishing.md) and [`dyadic-uniform.md`](dyadic-uniform.md). All new graphs here are considered mathematically; no large graph calculation is needed for (1).

## 1. The deformation orbit at the Gaussian root

Assume $`\ell\equiv3\bmod4`$. Put $`k=\overline{\mathbb F}_\ell,\ R=W(k),\ R_2=R/\ell^2`$. At a supersingular elliptic curve over $`k`$ consider lifts over $`R_2`$, initially with a chosen identification of the special fiber. Every prime-to-$`\ell`$ level line or point lifts uniquely once the curve is lifted. Each isogeny of degree prime to $`\ell`$ transports lifts by quotienting by its lifted kernel. This transport is bijective, by the dual isogeny, since multiplication by a prime-to-$`\ell`$ integer preserves a lift. The description extends to quasi-isogenies with denominators prime to $`\ell`$ and degree an $`\ell`$-adic unit. All the CM paths at two lift this way from the Gaussian root with its $`N`$-line.

Two facts about homomorphisms over $`R_2`$ will be useful.

* For any two such lifts and any homomorphism $`u`$ of their special fibers, $`\ell u`$ lifts to a homomorphism between them. Indeed lift $`u`$ locally on the source using smoothness of the target and compose with $`[\ell]`$. Differences between local lifts are sections in the tangent kernel with square-zero coefficients, killed by $`[\ell]`$; hence the resulting maps glue. They send zero to zero, and the homomorphism law follows by rigidity. Explicitly the difference on the product measuring the failure of that law is a global function with values in the square-zero tangent kernel, constant by properness and zero at the origin.
* A homomorphism lifting a specified special-fiber homomorphism is unique. The same tangent-kernel argument applies to a difference reducing to zero.

Take the root $`C:y^2=x^3-x`$ and its lift $`\widetilde C`$ given by the same equation. Its Gaussian action lifts. As in [`dyadic-graph.md`](dyadic-graph.md) §3 its geometric endomorphism ring is
```math
\mathcal O=\mathbb Z[i]+\mathbb Z[i](1+\pi)/2,\qquad
                 \pi^2=-\ell,\qquad \pi i=-i\pi,
```
where $`\pi`$ is the $`\ell`$-power Frobenius. Locally at $`\ell`$ this ring is $`B+B\pi`$, $`B=\mathbb Z_\ell[i]`$, the ring of integers of the unramified quadratic field. A geometric endomorphism lifts to $`\widetilde C`$ exactly when its local component is in
```math
B+\ell B\pi .                        \tag{4}
```
Indeed liftability depends only on the class modulo $`\ell\mathcal O`$ by the first fact, and every class in $`B/\ell B`$ lifts. A liftable class with nonzero $`\pi`$-coefficient would give a lift of $`\pi`$ after subtracting and multiplying by Gaussian lifts and using the first fact again. But the differential of a lift of $`\pi`$ is divisible by $`\ell`$, hence its square is zero over $`R_2`$, whereas the square of the morphism must equal $`[-\ell]`$ by uniqueness. This is impossible on differentials. Clearing denominators prime to $`\ell`$ gives (4) also for the quasi-endomorphisms in question.

In the local unit group $`K_\ell=(B+B\pi)^\times`$ the lift stabilizer is
```math
K'_\ell=(B+\ell B\pi)^\times .
```
It has index $`\ell^2`$. Modulo $`\ell`$ an element $`u+v\pi`$ is a unit exactly if the residue of $`u`$ is nonzero, and the stabilizer requires the residue of $`v`$ to be zero. The reduced norms of $`K'_\ell`$ are all $`\mathbb Z_\ell^\times`$, already from $`B^\times`$.

## 2. The graph and the number of distinct lifts

Use the definite quaternionic description of [`dyadic-nonvanishing.md`](dyadic-nonvanishing.md) §2 with $`r=\ell`$. The projective group $`\Lambda`$ acting on the degree-two tree consists of the quasi-endomorphisms of the root invertible away from two and preserving the $`N`$-line, modulo scalars, in the lattice description there. Take the subgroup $`\Lambda'`$ imposing $`K'_\ell`$ in place of $`K_\ell`$. This does not depend on scalar representatives chosen integral and invertible at $`\ell`$.

We spell out two properties of this construction.

First, the index $`[\Lambda:\Lambda']`$ is exactly $`\ell^2`$. All cosets of $`K'_\ell`$ in $`K_\ell`$ are attained: first adjust a local representative by an element of $`K'_\ell`$ to make its reduced norm one, then use strong approximation away from two and infinity for the norm-one group. At all other finite places away from two impose the original level conditions. This use of strong approximation is the same as in the tree description, since the algebra splits at two. The central units belong to the stabilizer.

Second, the quotient by $`\Lambda'`$ identifies precisely the isomorphism classes of the lifts transported from $`\widetilde C`$ along the tree, with their transported $`N`$-lines. To see this, let two paths from the root have special-fiber maps $`u,v`$, of two-power degree, and let $`h`$ be an isomorphism of the resulting special pairs. It lifts between the transported pairs exactly when $`v^{-1}hu`$ lifts as a quasi-endomorphism of $`\widetilde C`$. The forward implication uses composition. For the converse compose back and clear a power-of-two denominator. A lift of $`[2^j]h`$ kills the source $`2^j`$-torsion by finite étaleness and specialization, so factors through $`[2^j]`$, giving a lift of $`h`$. The $`N`$-line condition is automatic by the same comparison. Criterion (4) proves the identification. In particular one is not presupposing transitivity on an abstract deformation space.

With additional markings for which the special pair has trivial projective stabilizer, each original marked vertex therefore has exactly $`\ell^2`$ **distinct** lifted marked vertices. Indeed the map of the two tree quotients over such a vertex has fiber $`\Lambda'\backslash\Lambda`$, using the action also on the markings. For instance one may use a full frame of the $`b`$-torsion or a marked point of exact order $`b`$. An automorphism of a supersingular $`N`$-pair modulo the signs has order at most two as in [`dyadic-uniform.md`](dyadic-uniform.md) §2. A nonscalar automorphism in the order-two case squares to $`-1`$, so cannot fix a point of order at least four even up to sign.

The adjacency spectrum of the new vertex graph is bounded by $`2\sqrt2`$ off constants, with the constants simple. Indeed in the argument of [`dyadic-uniform.md`](dyadic-uniform.md) §2 the level at $`\ell`$ is now $`K'_\ell`$, with full unit norms. The compact adelic description still reduces to one tree quotient by the same strong approximation argument. Characters through reduced norm are unramified at every finite place and trivial on the positive rationals, so give only constants. The other constituents still transfer by Jacquet–Langlands to weight two and are tempered at the unchanged unramified place two by Deligne. With reciprocal automorphism weights the total vertex mass is the old one times $`\ell^2`$, also by the index.

## 3. The small subset on which the walk must finish

Mark additionally a point $`P`$ of exact order $`b`$. The total number of these states, modulo isomorphisms of the lifted pairs with marking, is
```math
M=\frac{195}{16} b^2(\ell-1)\ell^2 .
```
Indeed the original mass with full automorphism groups is $`390(\ell-1)/24`$, the number of primitive points per representative is $`3b^2/4`$, and the action of the full group on them is free. All the marked states have the same stationary probability $`1/M`$.

Fix a primitive Weil pairing $`\eta`$ and one primitive frequency $`\xi`$, both of order $`b`$. In a marked state choose $`A`$ with $`e_b(A,P)=\eta`$. The basis lifts uniquely. With $`p_j`$ the quotient maps of [`dyadic-ordinary.md`](dyadic-ordinary.md) §3, consider the condition
```math
\sum_{j\bmod b}\xi^j
                   \Psi\big(\phi(p_j(\widetilde z,A,P))\big)=0,      \tag{5}
```
where $`\widetilde z`$ denotes the lifted pair and $`\Psi`$ the character of §1 there. This depends only on the state: replacing $`A`$ by $`A+tP`$ introduces a nonzero scalar factor. We claim that the proportion $`\delta`$ of states satisfying (5) obeys
```math
\delta\le\frac2{\ell-1}+\frac1\ell .          \tag{6}
```

Add the $`b`$ choices of $`A`$ at each state. The underlying frames lie on the component $`\mathcal C_b(\eta)`$ of the full frame curve. Its degree over the $`j`$-line is $`\mu=390\cdot3b^3/8`$. There are $`Mb/\ell^2=\mu(\ell-1)/12`$ different supersingular frames, each with $`\ell^2`$ lifts. By [`dyadic-ordinary.md`](dyadic-ordinary.md) §3 the differential
```math
\omega_\xi=\sum_{j\bmod b}\xi^j p_j^*\phi^*\omega_E
```
is nonzero and has at most $`\mu/6`$ zeros. Thus at most $`2/(\ell-1)`$ of the frames have zero differential.

At a remaining frame the distinct lifts give distinct tangent parameters. More explicitly, the full-level curve is smooth at $`\ell\nmid bN`$ with trivial automorphisms of a framed object. Lifts over $`R_2`$ of the fixed geometric object form a torsor under its one-dimensional tangent space over $`k`$. Choose one lift as origin of that torsor and a tangent coordinate $`u`$. There are $`\ell^2`$ distinct $`u`$ among our lifts. Let $`c_j`$ be the differential of $`\phi\circ p_j`$ in this coordinate, using the invariant differential on $`E`$. The change of the sum in (5) is
```math
u^{\ell^2}\sum_j \xi^j c_j^{\ell^2}
                    -a_\ell u^\ell\sum_j \xi^j c_j^\ell .
```
This follows from (3) of [`dyadic-ordinary.md`](dyadic-ordinary.md), since a change in tangent parameter changes the formal difference on $`E`$ by $`\ell c_j u`$ modulo $`\ell^2`$. The first coefficient is $`(\sum_j\xi^j c_j)^{\ell^2}\ne0`$ since $`b\mid\ell^2-1`$. As a polynomial in $`u^\ell`$ the expression has degree $`\ell`$. Hence at most $`\ell`$ of the lifts satisfy (5), even when $`a_\ell\equiv\pm1\bmod\ell`$. This proves (6).

## 4. Many starting paths with the same endpoint condition

Take $`a\ge3e`$ and $`n=a-e`$. In the Gaussian frame $`1,i`$ start with the $`b/4`$ distinct paths of depth $`e`$ whose cyclic kernels are $`(1,s)\bmod b`$ with $`s\equiv0\bmod4`$. The lifted curves at their ends are pairwise nonisomorphic even before keeping the $`N`$-line. In fact if $`u,v`$ are their degree-$`b`$ quotient maps and $`h`$ a lifted isomorphism, the resulting special-fiber endomorphism $`\widehat v h u`$ of the root is liftable and has norm $`b^2`$. In the coordinates of [`dyadic-graph.md`](dyadic-graph.md) §3, a non-Gaussian liftable endomorphism has norm at least $`\ell^3/4`$, since (4) makes both integral coordinates of the $`\pi`$-part divisible by $`\ell`$. But $`b^2\le(\ell+1)^2<\ell^3/4`$: here $`\ell\equiv-1\bmod b`$. A Gaussian integer of norm $`b^2`$ is $`b`$ times a unit. Thus $`hu=v\alpha`$ on special fibers for a Gaussian unit $`\alpha`$, by composing with $`v`$ and canceling $`[b]`$. The unit cannot be $`\pm i`$ as all first kernel directions are $`(1,0)\bmod2`$. This proves distinctness.

For each $`s`$ choose an odd $`h_s`$ with
```math
h_s^2=1+s^2\bmod b ,
```
possible since $`s\equiv0\bmod4`$. Start with the point $`h_s(0,1)\bmod b`$ at the root and transport it along the chosen path. This gives one marked state at depth $`e`$ for each $`s`$. Continue for $`j=n-e=a-2e`$ arbitrary nonbacktracking transitions, retaining the marked point. The continuations are precisely the allowed marked steps, as the order-two multiple is the reverse kernel at each step. Such paths lift to the CM tower by the prime-to-$`\ell`$ torsion comparison. In particular the lifts of the curves over $`R_2`$ along these paths are the actual CM lifts, since the starting curve and all the lifted kernels agree.

Write $`Q`$ for the full degree-$`2^n`$ Tate matrix and $`s'\equiv s\bmod b`$ for a lift of the full kernel slope. The actual parent frame is
```math
Q\begin{pmatrix}1&-s'\\s'&1\end{pmatrix}
           \begin{pmatrix}2^{-n}&0\\0&1\end{pmatrix}.
```
Scale both columns by $`h_s^{-1}`$; this leaves the projective leaf labels unchanged. The second column is our transported point modulo $`b`$, since $`Q(1,s')^{\mathsf T}\equiv0\bmod b`$ and
```math
h_s^{-1}Q(-s',1)^{\mathsf T}
                   \equiv h_s Q(0,1)^{\mathsf T}\pmod b.
```
The Weil pairing of the normalized columns equals the fixed root pairing $`\eta`$ modulo level $`b`$. Indeed on the Tate modules the degree factor $`2^n`$ cancels $`2^{-n}`$, leaving $`h_s^{-2}(1+(s')^2)\equiv1\bmod b`$.

Therefore all our continuations reach states satisfying (5) for a single choice of $`\xi`$. This is exactly the primitive pair relation of [`dyadic-marked.md`](dyadic-marked.md) §1 applied to $`\Psi`$, with the leaf indexing of §3 there. The fixed odd label multiplier of the CM rotation is absorbed into $`\xi`$. In particular no mixing of different Weil pairings or frequencies is needed.

## 5. A norm estimate from the starting distribution

Use the transition $`U_d`$ of [`dyadic-marked.md`](dyadic-marked.md) §2 at marking order $`2^d`$ on the lifted graph. The proof of (5) there is unchanged: the dual quotient transports a lift back to the original one, and all extra torsion is prime to $`\ell`$. We sharpen the estimates for the present starting distribution.

For $`d=1`$ and $`t\ge1`$, let $`\Pi`$ denote the projection to constants. Then
```math
\|U_1^t-\Pi\|^2\le(2+t^2/2)2^{-t}.                \tag{7}
```
In the edge decomposition of [`dyadic-uniform.md`](dyadic-uniform.md) §2 take a nonconstant adjacency eigenvector with eigenvalue $`\lambda`$. On the two-dimensional block spanned by the source and target pullbacks, $`U_1`$ has determinant $`1/2`$, trace $`\lambda/2`$, and norm one. Indeed it is a contraction carrying the source pullback isometrically to the target pullback. Its singular values are thus $`1,1/2`$. Write $`C=\sqrt2 U_1`$ on this block, so $`\det C=1`$, $`{\rm tr}\,C=2\cos\theta`$ for some real $`\theta`$, and $`\|C\|_{\rm HS}^2=5/2`$ in the Hilbert–Schmidt norm. The traceless part is orthogonal to the identity, so the formula
```math
C^t=\cos(t\theta)I+
             \frac{\sin(t\theta)}{\sin\theta}(C-\cos\theta\,I)
```
gives squared Hilbert–Schmidt norm $`2+\frac12(\sin(t\theta)/\sin\theta)^2\le2+t^2/2`$, with the limits at the endpoints. The other nonconstant subspace has norm decay $`2^{-t}`$ by the reversal formula there. This proves (7).

Let $`B_0=b/4`$, and use the characters of $`G=(\mathbb Z/b)^\times/\{\pm1\}`$ acting by scaling the marked point. Its order is $`B_0`$. Each orbit has full size: a nonscalar automorphism in the possible order-two projective stabilizer would give a square root of $`-1\bmod4`$ if it preserved the primitive point up to an odd scalar. The $`B_0`$ starting states of §4 are in distinct orbits. Write $`v`$ for the density of their uniform distribution relative to the uniform probability on the $`M`$ marked states. Thus $`v=M/B_0`$ on the starts and zero elsewhere, and its squared norm is $`M/B_0`$. Its projections onto the individual characters all have squared norm $`M/B_0^2`$, by Fourier orthogonality on each orbit.

The operators $`U_e`$ and $`U_e^*`$ commute with the character action. On the character of conductor one the squared norm of $`U_e^j-\Pi`$ is at most $`(2+t^2/2)2^{-t}`$, where $`t=j-e+1=a-3e+1`$. On a nontrivial character of conductor $`2^c`$, $`3\le c\le e`$, the squared norm of $`U_e^j`$ is at most $`2^{-(j-e+c)}`$. Indeed the successive positive steps of [`dyadic-marked.md`](dyadic-marked.md) §2 lower the marking order one step at a time with norm at most one. A character first becomes negative for the relevant involution at its own conductor, where each further step has norm $`2^{-1/2}`$. On the trivial character the reduction instead ends at (7). The same norm bounds hold for the adjoints.

There are $`2^{c-3}`$ characters of each conductor $`2^c`$ in this range. Therefore
```math
\begin{split}
  \|(U_e^*)^j v-1\|^2
     &\le \frac{M}{B_0^2}
        \left((2+t^2/2)2^{-t}
          +\sum_{c=3}^e 2^{c-3}2^{-(j-e+c)}\right)\\
     &=\frac{M}{B_0} 2^{-j}\left(t^2+e/2+3\right).
\end{split}                                                         \tag{8}
```
But $`(U_e^*)^j v`$ has mean one and is supported on a set of relative mass at most $`\delta`$ by (5). The squared norm on the left is at least $`(1-\delta)/\delta`$ by Cauchy–Schwarz. Using
```math
\frac{(\ell-1)\delta}{1-\delta}
                \le\frac{3-1/\ell}{1-2/(\ell-1)-1/\ell}<3.2
```
for the present primes, $`M/B_0=(195/4)b(\ell-1)\ell^2`$, and $`2^{-j}=b^2/2^a`$ gives (1).

## 6. Consequences

For $`a\ge3e`$, the polynomial factor in (1) is at most $`a^2`$ and $`b\le\ell+1`$. When $`a<3e`$ one has $`2^a<b^3`$. In the split case (1) of [`dyadic-ordinary.md`](dyadic-ordinary.md) gives $`2^a\le(390/64)b^3\ell(\ell-1)`$. These prove (2).

For the inert class $`\ell\equiv15\bmod32`$ we have $`e=4,\ b=16`$. If such a prime divides $`J_a`$ then $`W_a=\ell`$ by [`dyadic-reach.md`](dyadic-reach.md), and [`dyadic-fifth.md`](dyadic-fifth.md) gives
```math
\ell<\big((2379/1640)(1.965a+53)\big)^2
                                                 \qquad (a\ge29).
```
At $`a=63`$ the right side is below $`65773`$, whereas
```math
2^{63}>156(52^2+5)\cdot16^3\cdot65773^2 .
```
This contradicts (1), and the same comparison holds thereafter since the right-hand majorant grows by a factor at most $`(1+1/52)^2(1+1/63)^4<2`$ per step. The split class was excluded from $`a=46`$ in [`dyadic-ordinary.md`](dyadic-ordinary.md). Combining with [`dyadic-fricke.md`](dyadic-fricke.md) proves (3).

There is also a restriction on the rate at which $`e`$ must grow. Along any sequence of such divisors with $`a\to\infty`$, put $`g=2^{e-2}`$. Then
```math
a\le(2+o(1))g\log_2 g.                  \tag{9}
```
Indeed $`a<3e`$ is immediate, so suppose $`a\ge3e`$. The simultaneous index in [`dyadic-marked.md`](dyadic-marked.md) with $`h=e+1`$ gives $`\ell^{2/g}<1200g^4`$, since the integer $`S^{g/m}`$ there is a multiple of $`\ell`$. By (2), $`g`$ tends to infinity. From (1) and the split bound we obtain
```math
a\le 2\log_2\ell+3e+2\log_2 a+O(1),
```
first giving $`a=O(g\log g)`$. Equations (7) and (9) of [`dyadic-marked.md`](dyadic-marked.md) give the improvement $`\ell^{2/g}=O(ga)`$. Consequently $`2\log_2\ell\le g(2\log_2 g+\log_2\log_2 g+O(1))`$, as required. These bounds do not exclude all prime factors of $`J_a`$.
