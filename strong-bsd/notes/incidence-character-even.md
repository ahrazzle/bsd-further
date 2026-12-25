# A second height bound on rational rank-two twists with one prescribed point

Let $`E:y^2=x(x-10)(x-17)`$. We construct a family of rational quadratic twists with a primitive point of full logarithmic height $`\log X+O(1)`$. In a second independent direction the orthogonal component has squared length at least $`(4-o(1))\log X`$ for a density-one subset, and the regulator is at least $`(4-o(1))(\log X)^2`$. This is a lower bound on the actual rational regulator, obtained without an analytic leading formula for these twists. The method also gives an asymptotic for the first points of the twists.

We use the elementary two-descent of [`incidence-character-quartic.md`](incidence-character-quartic.md), with different local data. To force rank two we assume finiteness of the two-primary Tate–Shafarevich groups, as supplied conditionally by the pinned finiteness results, and use the Cassels–Tate alternating pairing. The size of the family uses the fixed finite-complexity prime-counting theorem specified in that note. The upper bound on short representatives of the old class is independent of both these assumptions. Its proof uses elementary determinants, standard basic facts about algebraic curves and adjunction on smooth surfaces. The details of the uniformity in the quartic surfaces are included below.

## 1. The count and the rank

Keep $`S=\{2,3,5,7,17\}`$, $`M=57120`$ and the endpoints $`\alpha,\beta`$ of the quartic note. Use
```math
\begin{gathered}
 X\le u<2X,\qquad \alpha\le9v/u\le\beta,\qquad
                 (u,v)\equiv(29,4561)\pmod M,\\
     (p_1,p_2,p_3,p_4)=(u,v,9v-10u,(9v-17u)/4)\quad\text{all prime},\\
 D=p_1p_2p_3p_4,\qquad E_D:y^2=x(x-10D)(x-17D).
 \end{gathered}                                                     \tag{1}
```
The primes have ordered residues $`5,1,7,3\bmod8`$, so $`D`$ determines the tuple. They are all comparable with $`X`$. Write $`\mathcal D(X)`$ for these $`D`$. The prime asymptotic of the quartic note gives
```math
|\mathcal D(X)|
        \sim\frac{\kappa(\beta-\alpha)}6\frac{X^2}{(\log X)^4},       \tag{2}
```
where $`\kappa`$ is unchanged since all four forms are still units at each prime of $`M`$. The area follows by integrating the interval in $`v`$.

Let $`H_D`$ be full canonical logarithmic $`x`$-height and $`R_D`$ its regulator over $`\mathbb Q`$. The point
```math
Q_D=(9Dv/u,6D^2/u^2)
```
is nontorsion and primitive modulo torsion for all sufficiently large $`X`$. Indeed the torsion order is four by inertia at two distinct new primes. The Kummer pair in the first two coordinates $`x,x-10D`$ is $`(p_3p_4,p_2p_4)`$, independent of the torsion by the new valuations. Every nontorsion point has height at least $`\tfrac14\log D-O(1)=\log X-O(1)`$ by the twist height argument of the quartic note, whereas
```math
H_D(Q_D)=\log X+O(1).                   \tag{3}
```
Since adding torsion does not change the height, no proper multiple modulo torsion can have (3).

This time $`D`$ is a square at every old place $`2,5,7,17,\infty`$. Besides the two torsion vectors and $`Q_D`$ we have the independent **old class**
```math
Y=(5,35)\quad\text{from }(45,210)\in E(\mathbb Q).
```
In fact 5 and 35 are both squares at each new prime, by the fixed residues. Thus $`Y`$ remains a Selmer class of $`E_D`$. Old and twisted Selmer conditions agree away from the new primes by local splitting or unramified good odd reduction.

Here is the full dimension check. Use the 18 columns and reciprocity rule of §2 of the quartic note, replacing the representative by $`(29,4561,40759,10139)`$. At 7 adjoin $`(1,-1)`$, from $`(1,12)`$ on $`E`$, to the span of the two torsion vectors. This gives the full dimension two there, since the second torsion vector has a nonzero valuation and the added vector is a nonsquare unit in its second entry. At $`2,5,17`$ use the same generators as in that note with this $`D`$. At the four new primes the relations are unchanged in form. The cumulative row ranks at $`\infty,2,5,7,17,p_1,p_2,p_3,p_4`$ are
```math
1,4,6,8,9,11,13,14,14
```
for either nonsquare bit $`b=[v]_u`$. With the first column as bit zero a certificate of nine old rows is
```math
\mathtt{00001,\ 00189,\ 00402,\ 24924,\ 00804,\ 0341e,\ 00008,\ 01195,\ 3d810}.
```
Five further independent rows are
```math
\begin{array}{c|ccccc}
 b=0&\mathtt{00032}&\mathtt{06420}&\mathtt{08150}&\mathtt{2a000}&\mathtt{22280}\\
 b=1&\mathtt{001d2}&\mathtt{3a420}&\mathtt{080b0}&\mathtt{16000}&\mathtt{1e280}.
 \end{array}
```
The Selmer dimension is exactly four. Thus the rank is at least one and at most two. Under the finiteness input the dimension of the subgroup killed by two in the Tate–Shafarevich group is even, by the perfect alternating pairing on its finite two-primary part. The rank is therefore two and this part vanishes.

## 2. Short representatives of the old class

The key estimate is the following. For fixed $`0<\eta<1`$ and every $`\epsilon>0`$,
```math
\boxed{\displaystyle
   \#\{D\in\mathcal D(X):\ \exists P\in E_D(\mathbb Q),\
         \delta_2 P=Y,\quad H_D(P)\le (5-\eta)\log X\}
                         \ll_{\eta,\epsilon} X^{2-3\eta/16+\epsilon}.} \tag{4}
```
Here $`\delta_2`$ denotes the two-Kummer map. The elementary bound for every representative is $`H_D(P)\ge\log D-O(1)`$. Indeed the three factors $`x,x-10D,x-17D`$ of such a point have even valuations at each new prime. The corresponding geometric coordinate $`t=x/D`$ has odd valuation there, and so does $`t-10`$. They cannot both have positive valuation. Thus the denominator of $`t`$ is a multiple of $`D`$. Estimate (4) improves this for almost all of the family.

To pass to a surface, write
```math
x=5a^2,\qquad x-10D=35b^2,\qquad x-17D=7c^2
```
with rational $`a,b,c`$, using (6) of the quartic note to exclude torsion. With $`s=b/a`$, $`r=c/(5a)`$ we find
```math
17s^2-50r^2=1,\qquad t=\frac{10}{1-7s^2}.
```
Taking lines through $`(1/3,2/15)`$ on the conic gives
```math
\begin{gathered}
 J=17m^2-50n^2,\qquad A=17m^2-40mn+50n^2,\qquad
 H(m,n)=(9J^2-7A^2)/2,\\
          s=-A/(3J),\qquad r=(34m^2-170mn+100n^2)/(15J),\qquad
                               t=45J^2/H(m,n).
 \end{gathered}                                                     \tag{5}
```
Take $`m,n`$ coprime integers. The tangent direction includes the original conic point. The binary quartic $`H`$ is integral with no rational projective root. Its two quadratic factors $`3J\pm\sqrt7 A`$ have nonzero discriminant $`18000`$ and no common root, since $`J,A`$ have none. In particular $`H`$ is separable and $`45J^2,H`$ are coprime forms. The height formula for a fixed morphism of $`\mathbb P^1`$ now gives
```math
H_D(P)=4\log\max(|m|,|n|)+O(1).
```
Equivalently, the real norm of the two forms is bounded above and away from zero on the unit sphere, and the common integer divisor on primitive pairs is bounded by their resultant.

The first equation $`x=5a^2`$ implies $`H=Dw^2`$ with $`w>0`$ rational, hence integral by squarefreeness of $`D`$. Define
$`F(u,v)=u v(9v-10u)(9v-17u)`$.
Then
```math
4H(m,n)=w^2 F(u,v),\qquad
           w\ll X^{(1-\eta)/2},\qquad
           \max(|m|,|n|)\ll X^{(5-\eta)/4}.                       \tag{6}
```
The identity $`H=Dw^2`$ alone does not give the stronger bound $`\max(|m|,|n|)\ll X\sqrt w`$ when $`[m:n]`$ is near a real root of $`H`$. We handle this issue next.

## 3. Lattice boxes and the geometric exceptions

For fixed $`w`$, the primitive pairs with $`w^2\mid H(m,n)`$ lie in $`O_\epsilon(w^\epsilon)`$ integer lattices of determinant $`w^2`$, on each of which all values of $`H`$ are divisible by $`w^2`$. Indeed one lattice comes from each projective root modulo $`w^2`$. At good primes the number of roots at any power is at most four by simplicity. At each bad prime it is bounded by a fixed constant. To see this in either affine chart use a Bézout identity with integral right side $`c\ne0`$ for the polynomial and its derivative. At a root modulo $`p^k`$ with $`k>2v_p(c)`$, the derivative has valuation at most $`v_p(c)`$. Hensel lifting gives a characteristic-zero root congruent modulo $`p^{k-v_p(c)}`$, bounding the number of residues independently of $`k`$. The smaller powers are fixed. Combine by the Chinese remainder theorem.

For each lattice cover the region in (6) by $`O(\log X)`$ parallelograms centered at zero as follows. Use a square of side $`O(X\sqrt w)`$ for the inner region. For dyadic shells $`\max(|m|,|n|)\asymp U`$ with $`U\gg X\sqrt w`$, use the real root directions of $`H`$. Separability and $`|H|\ll X^4w^2`$ put each admissible point at distance
```math
O(V),\qquad V=X^4w^2/U^3
```
from one of these lines, by factoring $`H`$ or using simple zeros on the unit circle. Shells within a fixed factor of the inner region can be absorbed in it. Thus we have boxes of length $`O(U)`$, width $`O(V)`$, with $`U^3V=X^4w^2`$ and $`UV\ll X^2w`$, including $`U=V=X\sqrt w`$. In the norm given by scaling the two axes to unit size, homogeneity and the vanishing along the chosen real line give
```math
|H(z)|\ll X^4 w^2\|z\|_*^4 .
```
The inner box satisfies this directly. Every nonzero lattice vector has $`|H(z)|\ge w^2`$ since $`H`$ has no rational zero. Thus the shortest scaled length is $`\gg X^{-1}`$.

Choose a reduced basis of the lattice in the scaled Euclidean metric. For example take a shortest vector and reduce the parallel component of a complementary basis vector to at most half its length. The sine of the resulting angle is bounded below, and the lengths $`L_1,L_2`$ have product $`\asymp w^2/(UV)`$. In the original integral coordinates write
```math
(m,n)=T(a,b),\qquad |\det T|=w^2,\qquad
       |a|\le A_1,\quad |b|\le A_2,\qquad
       1\le A_i\ll X,\quad A_1A_2\ll X^2/w .                       \tag{7}
```
In fact one may take $`A_i=\max(1,c/L_i)`$ with a fixed $`c`$, using $`w\ll\sqrt X`$ when a bound is raised to one. The matrix $`T`$ has integer entries. All real changes of scale were only for choosing the basis. Primitivity of $`m,n`$ implies $`\gcd(a,b)=1`$.

In coordinates $`[a:b:u:v]`$ the surface
```math
4H(T(a,b))=w^2F(u,v)                     \tag{8}
```
is a smooth quartic surface. For a separable binary quartic the two partial derivatives vanish simultaneously only at the origin in characteristic zero. This observation on the two coordinate pairs proves smoothness, and it also proves good reduction at all large primes not dividing $`w`$. The surfaces over $`\mathbb C`$ are linearly isomorphic to a single surface by undoing $`T`$ and rescaling one coordinate pair. These transformations preserve the distinguished line $`\mathscr L`$ given by $`a=b=0`$, which meets the surface in four points.

There are no rational lines on (8). If both projections to the two binary spaces have rank two on a line, the identity of the two pulled-back quartics gives a rational projective equivalence of their root sets, impossible since $`H`$ has no rational roots and $`F`$ splits. If just one has rank two it cannot match a fourth power or zero. If both have rank at most one, both must be nonzero and the two linear forms on the line independent. This forces both quartics to vanish on the image directions, again impossible for $`H`$.

We detail the bounded-degree exceptions needed for the determinant argument. All constants in these statements are uniform over (8), by the isomorphism of the surfaces with marked line. Use any fixed bound on curve degrees.

* There are only finitely many geometrically rational irreducible curves of the bounded degrees on the complex surface. Indeed maps from $`\mathbb P^1`$ of a fixed degree into the surface are parametrized by a finite-type variety of four binary forms with no common zero satisfying the surface equation. Each rational curve has such a normalization map of its degree. Infinitely many distinct images would yield an irreducible family whose evaluation map dominates the surface. On a smooth open set of the parameter variety, the evaluation differential has rank two generically in characteristic zero. Its restriction to the source $`\mathbb P^1`$ direction is nonzero generically. Taking a smooth parameter curve through a general point in a complementary tangent direction would give a dominant map from a product of that curve and $`\mathbb P^1`$. This is impossible. Adjunction gives a nowhere vanishing two-form on the quartic surface, while on such a product any regular two-form vanishes, by restricting the cotangent factor in the $`\mathbb P^1`$ direction. The argument also works on an open parameter curve.
* Apart from plane curves, an integral curve of degree three has arithmetic genus at most zero, and one of degree four has arithmetic genus at most one. Indeed its general plane section is a reduced set spanning the plane. If the section lay in a line, two independent linear forms on the curve would cut the same degree divisor and be proportional there, contradicting nonplanarity. Three or four such points have Hilbert function at least three in degree one and full size from degree two on, by products of lines. Successive increments of the curve Hilbert function dominate the section Hilbert function by the hyperplane exact sequence for the coordinate ring. Comparison with the Hilbert polynomial gives the stated bounds. A rationally defined plane cubic on the surface would have a rational residual line in its plane section, which was excluded.
* Among nonplanar geometrically integral degree-four curves of positive geometric genus, only finitely many pass through any of the four marked points. They are smooth of genus one by the preceding bound. Each is the complete intersection of two quadrics. Riemann–Roch gives at least two independent quadrics, neither can be reducible since the curve is nonplanar, and Bézout gives the complete intersection of degree four. Such pairs of quadrics up to span lie in a finite-type Grassmannian, with the conditions of smooth intersection on the surface and incidence with the fixed point. At a member $`C`$ through $`P`$, the first-order deformations on the surface fixing $`P`$ are contained in $`H^0(C,N_{C/S_0}(-P))`$, where $`S_0`$ denotes the quartic surface. This follows by varying its local defining equations to first order. The tangent on the Grassmannian injects into this space, since a variation inducing zero normal variation restricts the varying quadrics to zero on $`C`$, hence they are already in the defining span. The space is zero by adjunction, $`N_{C/S_0}\simeq\omega_C\simeq\mathcal O_C`$. Thus the parameter locus is zero dimensional and finite.

These exceptions will be counted once per lattice box, even if they occur in many auxiliary intersections.

## 4. A determinant estimate with two primes

We prove the following bound per box (7) for the tuples from (6), with $`w\le\sqrt X`$:
```math
O_\epsilon(X^{29/16+\epsilon}w^{-5/8}).    \tag{9}
```
Here and below we count points in projective space. The primitive pair $`u,v`$ and its positive signs ensure that passing to projective coordinates loses no information about $`D`$.

### A local divisibility rule

Consider an evaluation matrix of $`h`$ homogeneous monomials of the same degree on $`h`$ primitive integral representatives of points on a hypersurface in one projective residue class modulo a prime $`p`$. Take a common unit coordinate as affine denominator. Dividing rows by its powers does not affect their determinant valuation. Shift the remaining coordinates to belong to $`p\mathbb Z_p`$. If the equation is primitive at $`p`$, its affine reduction is nonzero. In this chart let $`\mu`$ denote the least degree of a nonzero term of the shifted reduction.

Modulo any given power $`p^K`$, all the columns are generated over $`\mathbb Z_p`$ by the monomial columns avoiding divisibility by a single monomial of degree $`\mu`$. In fact take the quotient of the polynomial ring over $`\mathbb Z_p`$ by the shifted equation and all monomials of degree at least $`K`$. Modulo $`p`$, use a leading monomial of least degree, breaking ties by a fixed lexicographic order. Elimination increases degree or advances the tie order and terminates in this truncated ring. The surviving monomials generate the finite module by Nakayama's lemma, and evaluation modulo $`p^K`$ factors through it. For a generator of degree $`j`$, the entire column is divisible by $`p^j`$. By multilinearity a nonzero term needs distinct generators, so one may sum the $`h`$ lowest available degrees to lower-bound the determinant valuation, taking $`K`$ arbitrarily large.

For a smooth residue on a surface in $`\mathbb P^3`$, $`\mu=1`$, leaving $`j+1`$ monomials in degree $`j`$. Thus the bound is
```math
\frac{2^{3/2}}3 h^{3/2}-O(h).
```
For a plane curve of degree $`e`$ there are at most $`\mu\le e`$ survivors per degree. This gives $`h^2/(2e)-O(h)`$ at an arbitrary residue, and $`h^2/2-O(h)`$ at a smooth one. In particular the first prime of the curve estimate below does not require smooth reduction of the auxiliary curve.

### Cutting the surface

Take a small fixed $`\rho>0`$ and a prime
```math
p\asymp X^{3/4+\rho}w^{-1/4}.
```
One may take $`0<\rho<1/20`$. This prime is larger than $`w`$ and smaller than any of the $`p_i`$ for large $`X`$, so (8) is smooth modulo $`p`$. It has $`O(p^2)`$ projective residues by the polynomial zero bound on affine charts.

Use the coordinates $`a,b,U,V`$ with $`u=U,\ v=U+V`$ in the surface determinant. The $`U^4`$ coefficient of (8) is nonzero since $`F(1,1)\ne0`$. In large fixed degree $`k`$ the monomials with exponent of $`U`$ at most three are independent modulo (8), with count $`h=2k^2+2`$. Their determinant in any one residue class has logarithm of absolute value, when nonzero, at most
```math
hk(\log X-\tfrac13\log w)+O(h\log X+hk+\log(h!)).
```
Indeed at each fixed $`U`$-exponent the other three exponents have equal sums, and the product of their coordinate bounds is $`O(X^3/w)`$ by (7). The lower bound from divisibility is
```math
\big(\tfrac43 kh-O(h)\big)
                        \big((\tfrac34+\rho)\log X
                                   -\tfrac14\log w+O(1)\big).
```
For $`k`$ sufficiently large in terms of $`\rho`$, then $`X`$ large, this exceeds the upper bound. All such determinants vanish. Hence each occupied class is contained in an auxiliary hypersurface of degree $`k`$ not containing (8), by taking a rational column relation. The intersection consists of curves of total degree at most $`4k`$ by Bézout.

### Preliminary curve bounds

An irreducible component not defined over $`\mathbb Q`$ has $`O_k(1)`$ rational points by intersecting it with a distinct conjugate. For any geometrically integral rationally defined curve of degree $`e\ge2`$ in $`\mathbb P^3`$ the number of rational points of ordinary multiplicative height $`O(X)`$ is $`O_{e,\rho}(X^{2/e+\rho})`$ uniformly in the curve. We give the details used here.

One can first project birationally to a plane with integral linear forms of coefficients bounded in terms of $`e`$. For instance avoid the closed cone of lines from a fixed smooth point of the curve to other points of the curve, including tangent limits. It is a surface of degree at most $`e`$, by projecting from the smooth point, and contains the curve. A bounded integral center outside it exists by the polynomial zero bound on a grid. Projection from that center is finite on the curve, with a singleton unramified fiber there, hence birational by passing to normalizations. The image has degree $`e`$, and each fiber has bounded size.

For a plane curve take its primitive integral equation $`G`$ of degree $`e`$. If there are more than $`e^2`$ points under the bound, Bézout makes the equation unique up to scale among forms of degree $`e`$ through them. Minors of the evaluation matrix therefore bound its coefficients by $`X^{O_e(1)}`$. The partial derivatives at the counted points have the same type of bound. The $`O_e(1)`$ singular points can be counted separately by Bézout. Each remaining point reduces smoothly at one of a fixed number, depending only on $`e,\rho`$, of distinct primes $`q\asymp X^{2/e+\rho}`$. Indeed a nonzero integer derivative cannot be divisible by all of them. At each such prime there are $`O_e(q)`$ projective residues since the reduced equation is nonzero.

In degree $`l`$ take the $`h=el+O_e(1)`$ monomials avoiding a leading monomial of $`G`$. Their logarithmic determinant bound is $`hl\log X+O(hl+\log(h!))`$. In a smooth class the divisibility exponent is $`h^2/2-O(h)`$ at $`q`$, so sufficiently large fixed $`l`$ makes all determinants vanish. The resulting form is independent of the equation and Bézout gives at most $`el`$ points in that class. This proves the preliminary bound. It counts all the finitely many exceptional curves of §3 together in $`O_{k,\rho}(X^{1+\rho})`$ per box.

### Curves in a specified surface class

Continue with any remaining geometrically integral rationally defined component $`C`$. Then $`e=\deg C\ge4`$. If $`[a:b]`$ is constant, there is at most one $`D`$ from the box on $`C`$. Indeed the primitive pair $`m,n`$ is then fixed up to simultaneous sign, and $`D=H(m,n)/w^2`$.

Otherwise project by
```math
[a:b:u:v]\longmapsto[a:b:U],
                         \qquad U=u+c v
```
with a bounded integer $`c`$ chosen so the map is birational on $`C`$ with center outside the surface. To see there are only boundedly many forbidden choices, take a general point of $`C`$ where the nonconstant function $`[a:b]`$ is unramified. Its fiber for this function has size at most $`e`$. Each other point of that fiber rules out at most one center on $`\mathscr L`$ by the joining line, and only four centers lie on the surface. The remaining choices give a singleton fiber with ramification index one on the normalization, proving the assertion. At each counted point $`a,b`$ are coprime, so the specified $`p`$-class on the surface gives one $`p`$-class on the projected curve.

Write $`G(a,b,U)`$ for the new plane equation of degree $`e`$. Let $`j`$ be its degree in $`U`$, equivalently the degree of the map $`[a:b]`$ on the normalization, by taking a general fiber. Then
```math
j\ge3\ (e=4),\qquad
                   j\ge2\ (e=5),\qquad j\ge1\ (e\ge6).             \tag{10}
```
A degree-one map would give a rational curve already counted. If $`e=4`$ and $`C`$ is nonplanar, all the remaining curves avoid $`\mathscr L`$ by §3, so have $`j=4`$. A plane quartic is the full section by its plane. That plane cannot contain $`\mathscr L`$, since $`[a:b]`$ varies. Expressing $`u,v`$ linearly in $`a,b,U`$ on the plane, the top $`U^4`$ coefficient comes from $`F`$. If it vanishes, exactly one of the four distinct linear factors of $`F`$ has zero $`U`$ coefficient. Its linear form in $`a,b`$ is nonzero, since otherwise the plane section would be $`H(T(a,b))=0`$, a union of lines. This gives degree three in $`U`$ and proves (10).

Use again the preliminary plane argument, taking enough distinct auxiliary primes
```math
q\asymp X^{5/16+\rho}w^{-1/8}
```
to ensure smooth reduction at one of them for each nonsingular point. This works because $`q\gg X^{1/4+\rho}`$, and the coefficient bound only required $`>e^2`$ points, the smaller case being immediate. Every $`q`$ here differs from $`p`$. In each smooth $`q`$-class we also have the fixed $`p`$-class.

For the determinant in degree $`l`$, choose a leading monomial of $`G`$ with $`U`$-exponent $`j`$, and use the $`h=el+O_e(1)`$ monomials avoiding its multiples. Write $`A_1,A_2`$ for the bounds of (7). The total exponent of each of $`a,b`$ over these monomials is at least
$`j l^2/2-O_e(l)`$, since those with $`U`$-exponent below $`j`$ all occur. As $`A_1,A_2\ll X`$ and $`A_1A_2\ll X^2/w`$, we obtain the upper bound
```math
\log|\det|
       \le hl\left(\log X-\frac{j}{2e}\log w\right)
                      +O_e(h\log X+hl+\log(h!)).
```
The divisibility bound for a nonzero determinant is
```math
\log|\det|\ge \left(\frac{h^2}{2e}-O(h)\right)\log p
                          +\left(\frac{h^2}2-O(h)\right)\log q.
```
To compare, put $`z=(\log w)/(\log X)\in[0,1/2]`$. The required inequality without the extra $`\rho`$ is
```math
\frac34-\frac z4+e\left(\frac5{16}-\frac z8\right)
                                  \ \ge\ 2-\frac{j}{e}z .
```
It is linear in $`z`$. At zero it holds for all $`e\ge4`$, and at $`1/2`$ it follows from (10) for $`e=4,5`$ and from $`e\ge6`$ alone otherwise. The extra $`\rho`$ gives strict slack. For $`l`$ sufficiently large in terms of $`k,\rho`$ and then $`X`$ large, the determinants vanish. Bézout again bounds each smooth class by $`el`$ points. Counting the $`O_{k,\rho}(q)`$ classes for the bounded number of auxiliary primes gives the desired curve bound in a fixed $`p`$-class.

There are $`O(p^2)`$ such surface classes and $`O_k(1)`$ curves in each. Including the exceptional curves only once yields
```math
O_\rho(X^{1+\rho}+X^{29/16+3\rho}w^{-5/8}).
```
Taking $`\rho`$ sufficiently small proves (9). This proof of the bound used $`w`$ only through the inequalities in (7), the invertibility of $`T`$ at $`p`$ and the uniform geometry in §3.

### Completion of the count

There are $`O_\epsilon(w^\epsilon\log X)`$ boxes at $`w`$. Summing (9) up to $`w\ll X^{(1-\eta)/2}`$ proves (4), since
```math
\frac{29}{16}+\frac{3(1-\eta)}{16}
                                     =2-\frac{3\eta}{16}.
```
The exponents denoted by $`\epsilon`$ in the ingredients may be taken smaller than the final one. Counting surface points is an upper bound even if several conic parameters give the same twist.

## 5. Consequences for the full lattice

Now assume the finiteness input of §1. For a twist outside the exceptional set of (4), complete $`Q_D`$ to a free basis $`Q_D,P`$. Modulo torsion and doubles, the classes of $`Q_D`$ and $`Y`$ are a basis by §1. Adding a suitable multiple of $`Q_D`$ and a torsion point to $`P`$ therefore gives a representative $`P'`$ of $`Y`$. We can still add any even multiple of $`Q_D`$ while retaining $`Y`$. For the bilinear pairing attached to the full height this gives
```math
|\langle P',Q_D\rangle|\le H_D(Q_D).
```
In particular (4) and (3) give
```math
\begin{split}
 \frac{R_D}{H_D(Q_D)}
      &=H_D(P')-\frac{\langle P',Q_D\rangle^2}{H_D(Q_D)}
                             \ge (4-\eta)\log X-O(1),\\
                      R_D&\ge (4-\eta)(\log X)^2-O(\log X).         \tag{11}
 \end{split}
```
Every point independent of $`Q_D`$ has a nonzero integral multiple of this orthogonal projection, so its height is at least the first lower bound. This proves the asserted density-one lower bounds, meaning that every fixed loss in the displayed constants is admissible with relative exceptional proportion tending to zero.

For instance, for any fixed $`1<c<4`$ the number of rational points on $`E_D`$ with $`H_D\le c\log X`$ is exactly twelve outside an exceptional set of relative size $`o(1)`$. They are the four torsion points and the four shifts of each of $`Q_D,-Q_D`$. No larger multiple fits by (3), and (11) excludes all independent points on choosing $`0<\eta<\min(1,4-c)`$.

The count also has a weighted version. Let $`N_D(c)`$ be this number of points. For fixed $`Y>1,\theta\ge0`$ use the positive product $`G_{Y,\theta}`$ of the quartic note. Then
```math
\begin{split}
 \lim_{X\to\infty}
 \frac{9(\log X)^4}{12\kappa\log2}
      \sum_{D\in\mathcal D(X)}
            \frac{N_D(c)}{\sqrt D}G_{Y,\theta}(D)
       =\Omega_E^+\prod_{\substack{p\le Y\\p\notin S}}
                        (1-a_pp^{-1-\theta}+p^{-1-2\theta}).
                                                                    \tag{12}
 \end{split}
```
Indeed even on the exceptional set $`N_D(c)=O_c(1)`$, by packing disks in rank at most two using the lower bound $`\log X-O(1)`$ on nonzero squared lattice lengths. The fixed product is bounded and $`D\asymp X^4`$, so (4) permits replacing $`N_D(c)`$ by twelve. The remaining weighted integral and sign count agree with §4 of the quartic note because at primes outside $`S`$ all the same projective residues occur. In particular, assuming the analytic rank and prime estimate there, taking $`\theta=(\log Y)^{-1/2}`$ and multiplying the inner limit by $`\theta^2/L_S(1)`$ gives $`\Omega_E^+/C_E`$ as $`Y\to\infty`$, where $`C_E=L''(E,1)/2`$.

This gives an absolute count of short points on rational rank-two twists. It leaves the height of the second generator beyond the lower bound undetermined. The twelve points in the leading term of (12) lie entirely in the one prescribed direction and its torsion shifts. No evaluation of $`C_E/(\Omega_E^+\operatorname{Reg}(E/\mathbb Q))`$ by the Tate–Shafarevich order follows here.

The companion file [`incidence-character-even-check.py`](../checks/incidence-character-even-check.py) checks both row certificates, two realized prime tuples, the conic formulas on 624 pairs, the monomial counts and the endpoint inequalities. The prime-counting, determinant and density arguments are proofs in the text and are not verified by these finite tests.
