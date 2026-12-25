# An entire set of moving primes excluded at every level

Let $`E:y^2+y=x^3+x^2-2x`$, $`N=389`$, $`K=\mathbb Q(i)`$.
Use the conductor-$`2^a`$ ring class field $`H_a/K`$, rotation $`\sigma`$ of order $`D=2^{a-1}`$, odd reflection field $`B_a`$, and
```math
Y_a=\phi(2^a(115+i)/389),\qquad m=D/4,\quad
      \epsilon=\sigma^{D/2},\qquad R=\sigma^m(1-\epsilon)Y_a
```
of [`dyadic-tower.md`](dyadic-tower.md) and [`dyadic-reflection.md`](dyadic-reflection.md). In particular $`\phi:X_0(N)\to E`$ is optimal, takes infinity to zero, has differential multiplier $`\pm1`$ and satisfies $`\phi w_N=-\phi`$. Let
```math
J_a^2=[\ker(1+\epsilon:E(H_a)\to E(H_a)):
                     \mathbb Z[\sigma](1-\epsilon)Y_a]_{\rm odd}.
```

**Claim.** For every $`a\ge3`$ and every prime $`\ell\equiv3,5\bmod8`$ we have
```math
\ell\nmid J_a .                     \tag{1}
```
Thus the odd primes still possible in $`J_a`$, in the relative Sha square root $`s_a`$, or in $`J_a/s_a`$, are all $`>47`$ and $`\equiv\pm1\bmod8`$.

We use the point lattices of the two preceding notes, the specialization and graph spectral inputs of [`dyadic-nonvanishing.md`](dyadic-nonvanishing.md), and the dyadic depth and height estimates of [`dyadic-minimum.md`](dyadic-minimum.md). The finite certificate [`dyadic-graph.md`](dyadic-graph.md) treats every odd $`\ell\le47`$ for $`a\ge3`$, using the additional pairs $`(r,\delta)=(199,-1),(359,+1)`$ at $`a=3`$ for $`11,19`$, respectively. For the upper bound at $`a\le18`$ we use the explicit Gross–Zagier identity (8) of [`dyadic-reflection.md`](dyadic-reflection.md) and the Bessel identity in [`dyadic-octic.md`](dyadic-octic.md). No leading-term comparison for high rank is used.

All finite numerical bounds below can be checked by running [`dyadic-uniform.py`](../checks/dyadic-uniform.py) with ordinary Python 3.10 or later and assertions enabled. It uses integer arithmetic and rational intervals. Only the first 768 Fourier coefficients are needed.

## 1. Why an ordinary division is necessary

Let $`L,\Lambda`$ be the integral and projected lattices of [`dyadic-minimum.md`](dyadic-minimum.md). Use $`T=\sigma+\sigma^{-1}`$. The projected plus columns in [`dyadic-reflection.md`](dyadic-reflection.md) span the lattice
```math
V=\mathbb Z[T](R/2)\subseteq\Lambda
```
of index $`J_a`$, by the triangular change of basis of [`dyadic-minimum.md`](dyadic-minimum.md) §3, valid integrally on the column lattice. Its polynomial is $`S_m`$, defined by $`S_m(z+z^{-1})=z^m+z^{-m}`$. Modulo any odd prime the roots are the primitive $`D`$-th roots modulo inversion, in these trace coordinates.

For $`\ell\equiv3,5\bmod8`$, the order of $`\ell`$ modulo $`D`$ up to sign is $`m`$. For $`D=4`$ this is immediate. For $`D\ge8`$, use $`v_2(\ell^2-1)=3`$ and $`v_2(\ell^{2^j}-1)=j+2`$ for $`j\ge1`$, with odd powers never $`\pm1\bmod8`$. Thus $`S_m`$ is irreducible modulo $`\ell`$. If $`\ell\mid J_a`$, the kernel of $`V/\ell V\to\Lambda/\ell\Lambda`$ is nonzero, hence the entire simple module. Since $`2\Lambda\subseteq L`$, this gives
```math
R=\ell P,\quad 0\ne P\in L .           \tag{2}
```
We shall exclude (2) for **every odd prime $`\ell\ge53`$**, without a congruence condition. This stronger point assertion does not in general exclude a partial factor of $`S_m\bmod\ell`$.

Write $`H`$ for the canonical limit of the full logarithmic $`x`$-height, and $`h`$ for ordinary absolute logarithmic height. By [`dyadic-minimum.md`](dyadic-minimum.md) §4, $`R`$ has formal depth at least $`D+3`$ in $`B_a`$, with $`v_{B_a}(2)=D`$. Odd division preserves this depth, as $`P`$ is formal and multiplication by an odd integer has unit linear coefficient. Equation (5) there gives
```math
H(P)>2\log2,\qquad H(R)=\ell^2H(P).               \tag{3}
```
For large $`a`$ we need a lower bound increasing with $`a`$.

## 2. Reachable edges

Fix an inert prime $`r\ge43,\ r\ne N,\ell`$ with
```math
r\le Z=\frac{2^{(a-2)/2}}{600a}.
```
Reduce the CM orbits at a place above $`r`$, with residue field $`\mathbb F_{r^2}`$. We claim that (2) forces
```math
E(\mathbb F_{r^2})[\ell]=0 .             \tag{4}
```
Use the supersingular graph at level $`N`$ from [`dyadic-nonvanishing.md`](dyadic-nonvanishing.md). Count all three degree-two choices on a representative. An oriented edge includes the chosen kernel, and reversal uses the dual. The vertex and edge measures before normalization are reciprocal automorphism orders modulo the scalar signs. The total vertex mass is $`390(r-1)/12`$ by the supersingular mass formula. The edge mass is three times this. Stabilizers modulo the signs have order at most two, since an order-three automorphism cannot preserve a line at $`389\equiv2\bmod3`$. Thus every edge has probability at least $`1/(195r)`$.

For precision, let $`A`$ be the degree-three adjacency sum on vertices and $`U`$ the operator on oriented edges averaging the two nonbacktracking successors. The normalized edge measure is stationary, and reversal preserves it. As in the supersingular spectral argument of [`dyadic-nonvanishing.md`](dyadic-nonvanishing.md), the constants have multiplicity one and the other $`A`$-eigenvalues satisfy $`|\lambda|\le2\sqrt2`$. One uses the definite quaternion description, Jacquet–Langlands and Deligne. A character through the reduced norm at this vertex level is unramified at all finite places and trivial on positive rational numbers, hence trivial.

For a vertex function $`v`$ write $`s v,t v`$ for its pullbacks by source and target. On an $`A`$-eigenfunction,
```math
U s v=t v,\qquad U t v=(\lambda t v-s v)/2 .
```
These formulas include stabilizers since the three actual kernels are counted before passage to classes. The two-dimensional blocks from orthogonal vertex eigenvectors are orthogonal, by the source-target pairing $`A/3`$. On their joint orthogonal complement $`U`$ is minus reversal divided by two. On a nonconstant block, $`\sqrt2 U`$ satisfies the quadratic with determinant one and trace $`\lambda/\sqrt2`$. The Chebyshev recursion, using $`|\sin(j\theta)/\sin\theta|\le j`$ also at the endpoints by limits, and the contraction $`\|U\|\le1`$, gives
```math
\|U^j-\Pi\|\le3j\,2^{-j/2}\quad(j\ge1)
```
for projection $`\Pi`$ onto constants. In particular every ordered edge pair is connected in $`j`$ steps if the right side is less than the minimum edge probability. Indeed apply the bound to the indicators of the two edges, comparing the error to the product of their probabilities.

Start at the fixed first descending CM edge and put $`j=a-2`$. The inequality holds by the choice of $`Z`$, since $`3\cdot195<600`$. Every edge thus occurs as the last edge into a parent at conductor $`2^{a-1}`$. As in [`dyadic-graph.md`](dyadic-graph.md) §2, all these paths lift to CM paths, by the prime-to-$`r`$ torsion comparison and the description by primitive lines $`(1,s)`$ with $`s`$ even. The two next children are interchanged by $`\epsilon`$.

If (4) fails, [`dyadic-nonvanishing.md`](dyadic-nonvanishing.md) §4 gives a nonconstant function on the vertices by reducing $`\phi`$ modulo $`\ell E(\mathbb F_{r^2})`$. Relation (2) and all its rotations imply that the two forward children have the same function value at every such edge. At any vertex, allowing all three possible excluded kernels gives equality on its three neighbors. The graph is connected and nonbipartite by the spectral statement above. Thus the function is constant, a contradiction.

## 3. A lower bound by collisions, with the Fricke symmetry

The reduction of each conjugate of $`R`$ is a difference of $`\phi`$-values on two distinct ordered outgoing choices at a common parent. There are at most $`6|\mathcal S_r|`$ ordered choices up to isomorphism. Apply $`w_N`$ to the data and reverse the order of the two choices. This involution preserves the difference by $`\phi w_N=-\phi`$. A fixed choice requires a $`w_N`$-fixed parent, of which there are at most $`2\cdot32+2=66`$ by Riemann–Hurwitz. Indeed $`X_0(389)`$ has genus 32 and $`w_N`$ still exchanges the two cusps in characteristic $`r`$. Also
```math
|\mathcal S_r|\le 390(r-1)/12+1,
```
since only the two invariant level lines at $`j=1728`$ can have stabilizer of order two modulo signs. Thus the possible differences number at most
```math
3|\mathcal S_r|+3\cdot66\le100r .
```
By (4), the same bound holds for reductions of the conjugates of $`P`$. It holds at every place over $`r`$, since changing place translates or reverses the indices with at most an overall sign change.

The $`D`$ rotations of $`P`$ are distinct, since any nontrivial stabilizer in the cyclic two-group would contain $`\epsilon`$, and $`P`$ is nonzero and nontorsion. They sum to zero. Consequently the mean of $`H(gP-hP)`$ over ordered rotations $`g,h`$ is $`2H(P)`$. All differences for distinct rotations have dyadic formal depth at least $`2D`$ in $`H_a`$. At each place above $`r`$, the fraction of ordered pairs with distinct rotations and equal reduction is at least $`1/(100r)-1/D`$, by Cauchy–Schwarz. The corresponding differences give $`x`$-poles of order at least two, since $`r`$ is unramified. The archimedean contribution to the height of any nonzero difference is positive by [`dyadic-minimum.md`](dyadic-minimum.md) §2, which works over $`H_a`$ as well. Summing these lower bounds over all places with the standard absolute weights gives
```math
H(P)\ \ge\ (1-1/D)\log2+
       \sum_{\substack{43\le r\le Z\\r\equiv3\bmod4,\ r\ne N,\ell}}
                         \left(\frac1{100r}-\frac1D\right)\log r.   \tag{5}
```

We record an elementary explicit estimate for the primes in (5). For $`x\ge2`$ one has $`\psi(x)=\sum_{n\le x}\Lambda_{\rm vM}(n)\le3x`$, where $`\Lambda_{\rm vM}`$ is the von Mangoldt function. Indeed use the middle binomial coefficient between successive powers of two to bound each dyadic increment and round up to the next power. Dividing the logarithm of $`\lfloor x\rfloor!`$ by $`\lfloor x\rfloor`$ gives
```math
\sum_{n\le x}\frac{\Lambda_{\rm vM}(n)}n
                                      \ge \log x-2.
```
Let $`\eta=\chi_{-4}`$. The alternating sum $`\sum_{n\le x}\eta(n)\log(n)/n`$ is nonpositive, grouping the odd integers from three. Expand $`\log n=\sum_{d\mid n}\Lambda_{\rm vM}(d)`$ and replace each inner sum $`\sum_{b\le x/d}\eta(b)/b`$ by $`\pi/4`$. The total error is at most $`\psi(x)/x`$, by the alternating series bound. Hence $`\sum_{n\le x}\eta(n)\Lambda_{\rm vM}(n)/n\le4`$. Subtract this inequality from the preceding one, remove powers of two at cost at most $`\log2`$, then divide by two. Odd higher powers of inert primes cost at most $`\sum_{j\ge3}1/(j^2-1)<1/2`$. The primes below 43 and at $`N,\ell`$ cost less than two for $`\ell\ge53`$. We obtain
```math
\sum_{\substack{43\le r\le x\\r\equiv3\bmod4,\ r\ne N,\ell}}
                         \frac{\log r}{r}\ge\tfrac12\log x-6 .
```
For $`a\ge100`$, $`\log Z\ge0.336a-12`$, using $`\log a\le a/100+4`$. The diagonal loss in (5) is at most $`3Z/D<0.001`$. In particular
```math
H(P)>0.57+0.00167a\qquad (a\ge100).        \tag{6}
```

## 4. Bounding the modular relation

We next prove, with explicit constants,
```math
\begin{array}{ll}
               H(R)<4.53a+460 & (a\ge28),\\
               H(R)<700       & (19\le a\le27).
 \end{array}                                                        \tag{7}
```
This step uses complex geometry of the fixed modular map. Let $`J=j(z)`$ and $`X=x(\phi(z))`$ on $`C=X_0(N)`$. Write $`\mu_E=|\omega_E\wedge\bar\omega_E|/\mathcal A_E`$ for the invariant probability measure on $`E(\mathbb C)`$, and $`d_\phi=\deg\phi`$. We use $`\mathcal A_E>9`$ from the elementary period computation in [`dyadic-quartic.md`](dyadic-quartic.md). We first bound
```math
d_\phi\le48,\qquad I=\int_{C(\mathbb C)}\log(1+|J|)
                              \,\phi^*\mu_E<1300.                   \tag{8}
```

Over the usual $`{\rm SL}_2(\mathbb Z)`$ domain for $`z=x+iy`$, the $`390`$ sheets are $`z`$ and $`-1/(z+b)`$ for $`0\le b<N`$. By Fricke the latter can be evaluated at $`(z+b)/N`$ for purposes of either $`X`$ or the measure. In the variable $`z`$, $`\phi^*\mu_E=(8\pi^2/\mathcal A_E)|f(z)|^2\,dx\,dy`$ with $`f=\sum a_n q^n`$ the normalized newform. Enlarge the domain to the strip of width one and $`y\ge y_0=\sqrt3/2`$. On this strip
```math
\log(1+|j(z)|)\le2\pi y+5 .
```
Indeed $`|q|<1/200`$. Bound $`|E_4(z)|`$ by $`1+480\sum n^3|q|^n`$ and bound $`-\log|\Delta(z)/q|`$ by $`24|q|/(1-|q|)^2`$, with $`\Delta=q\prod_{n\ge1}(1-q^n)^{24}`$.

Summing the $`N`$ translated strips gives one strip at lower height $`y_0/N`$, and in the $`y`$-moment the old height becomes $`N`$ times the new one. Fourier orthogonality therefore gives
```math
\begin{split}
 d_\phi&\le\frac{2\pi}{\mathcal A_E}
       \sum_{d=1,N}\sum_{n\ge1}\frac{a_n^2}{n}e^{-b_d n},\\
 I&\le5d_\phi+\frac{\pi}{\mathcal A_E}
       \sum_{d=1,N}d\sum_{n\ge1}\frac{a_n^2}{n^2}(1+b_dn)e^{-b_dn},
                         \qquad b_d=4\pi y_0/d .
 \end{split}
```
The program bounds the two sums without prefactors by 70 and 3030 respectively. It lowers $`b_d`$ to $`10.87/d`$, uses $`(1+b_d+b_d^2/2)^{-1}`$ at the lowered value to majorize $`e^{-b_d}`$, and rounds each successive power upward. Both exponential weights decrease in the argument. Through $`768`$ use prime point counts and the Hecke recursion. Beyond use $`a_n^2\le4n^2`$ by the divisor bound and sum the two geometric tails. This proves (8), using integrality of $`d_\phi`$.

### An integral equation and its coefficient bound

Let $`B=N+1=390`$. The functions $`J,X`$ generate the field of $`C`$. Indeed the subgroup $`\Gamma_0(N)`$ is maximal between itself and $`{\rm SL}_2(\mathbb Z)`$ by the doubly transitive action at the prime $`N`$, and $`X`$ is not a function of $`J`$. Its expansions on the first sheet and on a Fricke-translated sheet above infinity have pole exponents $`2`$ and $`2/N`$ in $`q`$. Equivalently, use the Galois covering at full level $`N`$ and its point stabilizer. Thus
```math
\mathcal P(J,Z)=A_0(J)\prod_{j(z)=J}(Z-X(z))       \tag{9}
```
with the monic least common denominator $`A_0`$ of the coefficients is irreducible over $`\mathbb Q`$, of bidegree $`(2d_\phi,B)`$. The first degree is the pole degree of $`X`$. At any finite value $`J_0`$, the order of $`A_0`$ is the sum of the pole orders of $`X`$ at points above $`J_0`$. Indeed take the coefficient using exactly as many factors as there are polar branches over nearby $`J`$. The product of all these branches has strictly greater singular order than any term omitting even one. Each point with ramification index $`b`$ contributes $`b`$ branches of pole exponent divided by $`b`$.

The monic product before clearing denominators has coefficients in $`\mathbb Q(J)`$ with integral Laurent expansions in $`1/J`$. To see this, the $`q`$-expansion of $`X`$ at infinity is $`q^{-2}(1+q\mathbb Z[[q]])`$. At every finite prime use the Tate cusp in the smooth locus of the integral model and the Néron extension of $`\phi`$. Its formal parameter has integral coefficients and linear coefficient $`\pm1`$ by the differential. The other sheets substitute the $`N`$-th roots of $`q`$. Their product cancels fractional exponents and is invariant under every cyclotomic conjugation. Finally $`1/J=q+O(q^2)`$ has integral coefficients. At any prime this gives convergent Laurent expansions for $`|J|_p>1`$, so the rational functions have no poles there. Hence the monic denominator $`A_0`$ is integral, and so is $`\mathcal P`$ by the same expansions.

We show that
```math
\log\|\mathcal P\|_\infty<3100,            \tag{10}
```
where the norm is the largest coefficient modulus. Here are details of the Green function normalization. For $`P\ne O`$ let $`g(P)`$ be the limit of $`4^{-j}\log\max(|u_j|,|v_j|)`$ starting at $`(x(P),1)`$ and iterating the homogeneous duplication forms $`F,G`$ of [`dyadic-minimum.md`](dyadic-minimum.md). By (4) there and the elementary upper bound $`17\max(|u|,|v|)^4`$, the difference $`g(P)-\log^+|x(P)|`$ is continuous, bounded below by $`-(\log5)/3`$, and tends to zero at $`O`$. Indeed the successive errors form a uniformly convergent series and every fixed error tends to zero there.

With $`{\rm d}{\rm d}^c\log|z|=\delta_0`$ locally, the distributional identity is
```math
{\rm d}{\rm d}^c g=2(\mu_E-\delta_O).
```
For an explicit verification, $`4g(P)=g(2P)+\log|G(x(P),1)|`$. The latter rational function has divisor twice the three nonzero points of order two minus six times $`O`$. Hence $`{\rm d}{\rm d}^c g+2\delta_O`$ is invariant under $`[2]^*/4`$. Its nonzero Fourier frequencies vanish by repeatedly dividing their indices by two, and its total mass is two.

Consequently the pushforward sum
```math
U(J)=\log|A_0(J)|+\sum_{j(z)=J} g(\phi(z))
```
has $`{\rm d}{\rm d}^c U=2j_*(\phi^*\mu_E)`$ on the finite plane. Pullback at ramification points counts the multiplicity in the logarithmic singularity, and the finite polar terms cancel by the order formula for $`A_0`$. At infinity $`U(J)-2d_\phi\log|J|\to0`$. Indeed the cusp expansion gives a total $`4\log|J|+o(1)`$ from the $`B`$ sheets, and $`A_0`$ is monic of degree $`2d_\phi-4`$. Therefore
```math
U(J)=2\int_{C(\mathbb C)}
                       \log|J-j(z)|\,\phi^*\mu_E(z).
```
For justification, the displayed potential has the same distributional derivative and the same constant at infinity. In local coordinates the pushforward of a smooth density by a degree-$`b`$ branch has density $`O(|u|^{-2+2/b})`$. Its local logarithmic potential is continuous, also in reciprocal coordinates at infinity after removing the total mass times $`\log|J|`$. The difference is then harmonic on the sphere and zero at infinity.

On $`|J|=1`$ we obtain $`U(J)\le2 I`$. Each coefficient in $`Z`$ in (9) thus has logarithmic modulus at most
```math
B\bigl(\log2+(\log5)/3\bigr)+2 I<3100
```
by the product estimate, first away from the finite poles and then by continuity. Cauchy's estimate for the remaining $`J`$-coefficients gives (10).

## 5. From the equation to individual CM heights

A direct root estimate with (9) would lose the large degree $`B`$. Use instead a sparse multiple. Put $`A=96`$, an upper bound for $`\deg_J\mathcal P`$, and choose $`b>B,\ u>A`$. Multiply $`\mathcal P`$ by a polynomial of bidegrees $`\le(u-A,b-1)`$ and impose vanishing of the coefficients of $`Z^j`$ for $`B\le j<b`$. The numbers of variables and equations are
```math
s=b(u-A+1),\qquad t=(b-B)(u+1).
```
Suppose $`s>t`$. Each matrix row has sum of absolute values at most $`e^{3111}`$ by (10) and $`\log((A+1)(B+1))<11`$. A nonzero integral solution exists of maximum coefficient at most $`K_0=\lfloor e^{3113t/(s-t)}\rfloor`$. Indeed the $`(K_0+1)^s`$ integer inputs from zero through $`K_0`$ have at most $`(e^{3113}K_0)^t`$ outputs, strictly fewer, so take a difference. The product has the form
```math
Z^b U_1(J,Z)-U_2(J,Z),
```
where $`U_1,U_2`$ have bidegrees at most $`(u,B-1)`$ and logarithmic coefficient norm at most $`3114s/(s-t)`$. Both are nonzero, since $`\mathcal P`$ is irreducible of $`Z`$-degree $`B`$ and does not divide $`Z`$.

The function $`U_1(J,X)`$ is nonzero on the curve as a rational function, and has pole degree at most $`uB+A(B-1)`$. The CM orbit has $`D`$ distinct $`J`$-values by the ring class action on source lattices. If $`D>uB+A(B-1)`$, this rational function cannot vanish at one such CM point, since all of its conjugates would be zeros. Write $`J_a^{\rm cm}=j(2^a(115+i)/389)`$. Then $`x(Y_a)^b=U_2/U_1`$ gives the ordinary height bound
```math
(b-B+1)h(x(Y_a))\le u\,h(J_a^{\rm cm})
              +3114s/(s-t)+\log(B(u+1)).                          \tag{11}
```
Here $`Y_a\ne O`$ by the point lattice calculation. The two parameter choices in the program give
```math
\begin{array}{c|r|r|c}
  \text{levels}& b&u&\text{upper bound for } h(x(Y_a))\\ \hline
   a\ge19&1000&500&0.82\,h(J_a^{\rm cm})+25\\
   a\ge28&1000000&270000&0.271\,h(J_a^{\rm cm})+100 .
 \end{array}
```
No matrix of this size has to be formed.

### The mean height at a CM level

We use
```math
h(J_a^{\rm cm})\le4.17a+45 .                \tag{12}
```
For $`z=x+iy`$ put $`b(z)=-\log(y^6|\Delta(z)|)`$, which is modular invariant, and write $`\bar b_a`$ for its mean over the conjugate lattices. The product identity
```math
\Delta(2z)\Delta(z/2)\Delta((z+1)/2)=-\Delta(z)^3
```
follows by grouping the factors of the discriminant product. The three neighboring values of $`b`$ sum to $`3b(z)+6\log2`$. At the root $`i`$ one neighbor is isomorphic to the root and two represent the first layer. Each subsequent source has one parent and two children. The two children over all parents give the next CM layer, with equal multiplicities. Consequently
```math
\bar b_1=\bar b_0+3\log2,\qquad
 2\bar b_{a+1}+\bar b_{a-1}=3\bar b_a+6\log2\quad (a\ge1).
```
Thus $`\bar b_a\le\bar b_0+6a\log2`$ with $`\bar b_0=b(i)<7`$.

Choose fundamental domain representatives. The source lattices up to similarity are
```math
L_s=\{u+iv:v\equiv su\bmod Q\},\qquad
                         Q=2^a,\quad s\bmod Q\text{ even}.
```
Indeed the conductor-one source is a principal Gaussian lattice, and after scaling it to $`\mathbb Z[i]`$ the class representatives at two run over all units modulo scalars and $`i`$. For each $`s`$, $`y`$ is $`Q`$ divided by the squared length of a shortest nonzero vector. For $`t\ge1`$, a vector witnessing $`y\ge t`$ can be written $`2^j(u+iv)`$, with $`u,v`$ not both even, and $`2^j\le\sqrt{Q/t}<Q`$. Hence $`u`$ must be odd, and there are at most $`2^j`$ admissible $`s`$. For this $`j`$ there are at most $`9Q/(t4^j)`$ possible vectors by the enclosing square. Summation and division by $`D=Q/2`$ give proportion at most $`\min(1,36/t)`$. Thus the mean of $`\log^+ y`$ is at most $`1+\log36<5`$.

The CM invariant is integral. By the same $`E_4`$ estimate used for (8), $`\log^+|j(z)|\le b(z)+6\log^+ y+5`$ on the fundamental domain. This proves (12). Finally $`H(Y_a)<h(x(Y_a))+1`$ by the upper duplication bound, and $`H(R)\le4H(Y_a)`$ by the triangle inequality. Together with (11) these imply (7).

## 6. The first eighteen levels

For completeness we give a uniform small-level bound requiring no long coefficient computations. Let $`\mathcal L`$ be the mean of $`L'(E/K,\chi,1)`$ over the primitive characters of $`\langle\sigma\rangle`$. By (8) of [`dyadic-reflection.md`](dyadic-reflection.md) and Fourier orthogonality,
```math
H(R)=4\mathcal L/\mathcal A_E .
```
There are $`D/2`$ primitive characters and the height of their unnormalized point sum for each character equals $`2D L'(E/K,\chi,1)/\mathcal A_E`$. The factor $`1-\epsilon`$ acts by two on exactly these components.

Use (4) of [`dyadic-octic.md`](dyadic-octic.md) with $`D`$ in place of 8. The primitive conductor on $`K`$ is $`2^a\mathbb Z[i]`$, with induced conductor $`4\cdot 2^{2a}`$. The two nonzero averaged classes have slopes $`0,D\bmod 2D`$ with signs $`+,-`$. Write $`c=\pi/\sqrt{389}`$. With $`K_0`$ now the Bessel function, the mean is
```math
4\sum_{\substack{x>0\ {\rm odd}\\h\in\mathbb Z}}
 (-1)^h \frac{a_u}{u}
    \sum_{d\ge1,\ (d,2N)=1}
         \frac{\chi_{-4}(d)}d K_0(cd\sqrt u/D),
                           \qquad u=x^2+D^2 h^2 .
```
The full odd $`d`$-sum is alternating with decreasing term moduli. The omitted multiples of $`389\equiv1\bmod4`$ give another nonnegative sum, bounded by $`K_0(389c\sqrt u/D)/389`$. Both quantities lie between zero and $`K_0(c\sqrt u/D)`$, so the absolute value of the displayed inner sum is at most this last bound. Use $`|a_u|\le\sqrt u\,\tau(u)`$ for the divisor function $`\tau`$.

### The terms with $`h=0`$

Here $`\tau(x^2)\le\tau_3(x)`$ by prime powers, where $`\tau_3`$ counts ordered triples of factors. Use
```math
K_0(v)=\int_0^\infty e^{-v\cosh t}\,dt
       \le\int_0^\infty e^{-s}\log^+(2s/v)\,ds .
```
This follows by using $`\cosh t\ge e^t/2`$ and integrating in the other order. For $`u\ge1`$, $`\sum_{j\le u,\ j\ {\rm odd}}1/j\le1+\tfrac12\log u`$, by integration on the intervals $`[j-2,j]`$ for $`j\ge3`$. Thus the odd harmonic measure in $`\log j`$ is dominated on decreasing nonnegative functions by a unit mass at zero plus half Lebesgue measure on the positive axis. Applying this three times to the truncated logarithm, the diagonal is bounded by
```math
4\int_0^\infty e^{-s}
                  (L+3L^2/4+L^3/8+L^4/192)\,ds ,
                       \quad L=\log^+(2Ds/c).
```
For $`D\le2^{17}`$, $`L\le15+s/2`$. Expanding the moments gives a bound below 3862.

### The remaining terms

For $`h\ge1`$ let $`\rho_h(t)`$ count roots of $`x^2\equiv-h^2\bmod t`$ for odd $`t`$. Define
```math
A(h)=\prod_{p^b\parallel h,\ p\ {\rm odd}}
                              (1+2/p+\cdots+2/p^b).
```
We use
```math
\sum_{t\le X,\ t\ {\rm odd}}\rho_h(t)\le A(h)X,\qquad
                           \sum_{h\le X} A(h)\le(5/3)X.             \tag{13}
```
For $`h=1`$, $`\rho_1(t)`$ is bounded by one quarter of the number of representations of $`t`$ as two squares by the Gaussian divisor formula. Counting pairs $`u>0,v\ge0`$ of opposite parity in the enclosing square with side $`\lfloor\sqrt X\rfloor`$ gives at most $`X`$. For $`p^b\parallel h`$, $`p`$ odd, the local series of root counts is
```math
(1+z)\sum_{j=0}^{b-1}p^j z^{2j}
                  +p^b z^{2b}\sum_{j\ge0}\rho_1(p^j)z^j.
```
Indeed for exponents through $`2b`$ the right side of the congruence is zero, and later one divides out $`p^{2b}`$. This series is bounded coefficientwise by the $`\rho_1`$-series times the polynomial
$`(1+z)\sum_{j=0}^{b-1}p^j z^{2j}+p^b z^{2b}`$.
At $`z=1/p`$ that polynomial equals the $`p`$-factor of $`A(h)`$. Convolution proves the first estimate. For the second, expand $`A(h)=\sum_{d\mid h,\ d\ {\rm odd}}2^{\omega(d)}/d`$, where $`\omega`$ counts distinct prime divisors. Its mean is at most
```math
\prod_{p\ {\rm odd}}(1+2/(p^2-1))
             \le\exp\left(\sum_{j\ge3,\ j\ {\rm odd}}2/(j^2-1)\right)
             =e^{1/2}<5/3 .
```

For $`V\ge1`$, sum $`\tau(u)`$ over positive odd $`x`$ and positive $`h`$ with $`\sqrt u/D\le V`$. Pair divisors about $`\sqrt u`$, keeping odd divisors $`t\le DV`$. For each such divisor the number of admissible $`x`$ for fixed $`h`$ is at most $`\rho_h(t)(DV/(2t)+1)`$, since $`D`$ is a unit modulo $`t`$. By (13) and partial summation the total is at most
```math
(5/3)D V^2\bigl(3+\log D+\log V\bigr).
```
Since $`\log D\le12`$ and $`\log V\le V/e<3V/8`$, we can use
```math
(5/3)D V^2(15+3V/8)
```
as a cumulative bound for **all** $`V>0`$, since the actual sum is zero for $`V\le1`$. Integrate this majorant against $`-d(K_0(c V)/V)`$ from zero. The boundary terms vanish by the logarithmic growth of $`K_0`$ at zero and exponential decay at infinity. The two signs of $`h`$ and the factor $`4/D`$ give the upper bound
```math
\frac{40}{3}\int_0^\infty
               (30+9V/8)\,K_0(cV)\,dV
         \ <\ \frac{40}{3}(30\cdot10+9\cdot40/8)=4600 .
```
Indeed the two integrals with weights $`1,V`$ are $`\pi/(2c)<10`$ and $`1/c^2<40`$, directly by the integral for $`K_0`$. Hence $`\mathcal L<8600`$, and
```math
H(R)<4\cdot8600/9\qquad(3\le a\le18).      \tag{14}
```

## 7. Comparing the bounds

For $`\ell\ge53`$, (3) contradicts (14) since $`53^2\cdot2\log2>4\cdot8600/9`$. It also contradicts (7) through $`a=99`$. For $`a\ge100`$ combine (6) and (7), using $`53^2\cdot0.57>460`$ and $`53^2\cdot0.00167>4.53`$. Thus no prime $`\ell\ge53`$ permits (2), at any level. Section 1 and the cited small-prime checks prove (1).

This comparison controls saturation when the whole point would have to divide. At $`\ell\equiv\pm1\bmod8`$, the real trace polynomial can have several factors. Individual factor divisibility still needs a separate argument. In particular this does not prove $`J_a=s_a`$ in general or determine the absolute rational leading coefficient.
