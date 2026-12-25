# From rounded odd-denominator periods to exact central values

Proof attempt. This is an additional use of [`cassels-full-analytic.cc`](../checks/cassels-full-analytic.cc) on
```math
E:y^2=x(x-10)(x-17),\quad N=19040,\quad D=4822161.
```
Write $`\omega=\Omega_E/2`$ for the primitive positive real period. The claims are
```math
\boxed{\displaystyle
    L(E,1)=0,\qquad
    \sqrt D\, L(E_D,1)/\Omega_E=1024,\qquad B_K=16 B_{\mathbb Q}.}  \tag{1}
```
Here $`K=\mathbb Q(\sqrt D)`$ and the $`B`$'s are the normalized second derivatives of [`cassels-full-analytic.md`](cassels-full-analytic.md). This gives an alternative to the rank-zero implication for proving the first vanishing. The last equality does not determine $`B_{\mathbb Q}`$.

The proof uses standard modularity, the compatibility of Hecke operators on cohomology and on differentials, the weight-two valence bound, the optimal elliptic quotient and integrality of the Manin constant, and Mazur's list for rational prime-degree isogenies. The use of Manin integrality is only that a modular parametrization formed from the optimal quotient followed by a rational isogeny pulls back a minimal differential to an **integer** multiple of the normalized differential. There is no assumption that the optimal Manin constant is one. These inputs and the argument below require independent review.

## 1. A finite bound on all the edges

Use $`F(z)=\sum_{n\ge1}a_n e^{2\pi i n z}/n`$ and $`f`$ of the full-analytic note. On an oriented Farey edge $`x\to y`$ with both denominators odd put
```math
r(x,y)=\Re(F(y)-F(x))/\omega .
```
With the two denominators $`c,d`$ as in (3) of that note, $`r`$ depends only on the bottom row $`(c,d)`$ up to multiplication by a unit modulo $`N`$. Indeed both widths and the two reduced ratios in that formula are unchanged. There are 13,824 possible classes. Normalize $`c=1\bmod32`$ and let $`d`$ run through the 16 units there. At each odd $`p\mid N`$ take $`c=1`$ and any $`d\bmod p`$, or $`c=0,\ d=1`$. The count is $`16\cdot6\cdot8\cdot18`$.

The same ball Fourier tables as in the evaluation of the twist give
```math
|r(x,y)-b(x,y)|<\epsilon=2^{-143}
                     \quad\text{for some } b(x,y)\in\mathbb Z.    \tag{2}
```
More precisely the code multiplies the edge by 256 in these units, encloses the Fourier tails before the scaling, obtains a unique integer after enlarging by $`2^{-136}`$, and tests absolute difference below $`2^{-135}`$. The gcd of all 13,824 resulting integers was 256, with 10,140 nonzero entries. Division by 256 proves (2). This is a bound on edge values. A priori it is not an integrality statement about the periods themselves.

## 2. An integral character of the modular group

Let $`\Gamma=\Gamma_0(N)`$. The graph on rational numbers of odd reduced denominator, with Farey edges, is a tree. Connectivity follows by integer translation, reflection and the continued fractions of the full-analytic note §3. To see acyclicity, draw a hypothetical finite simple cycle in the Farey triangulation. Its edges cannot cross. The ideal polygon inside is triangulated by Farey triangles: there is no further boundary point of the upper half-plane inside that polygon, so all vertices of the enclosed triangles are cycle vertices. Equivalently each triangle adjacent to the inside of a side must have its third ideal point among those vertices. Yet no three pairwise adjacent fractions have odd denominators, since their numerator parities would have to be pairwise distinct. This rules out a cycle.

The weights $`b(x,y)`$ are antisymmetric and $`\Gamma`$-invariant by uniqueness of rounding, since the exact differential is invariant. The action preserves the graph. Define characters on $`\Gamma`$ by
```math
h(g)=\sum_{0\to g0} b(x,y),\qquad
  r(g)=\Re(F(gz)-F(z))/\omega
```
with the unique path in the sum. For $`h`$, concatenating paths and canceling backtracking proves additivity. For $`r`$ invariance gives independence of $`z`$, so one may take $`z=0`$. For the maximum absolute matrix entry $`\|g\|`$,
```math
|h(g)-r(g)|\le 3\|g\|\epsilon .              \tag{3}
```
Indeed $`g0=b/d`$ for entries of $`g`$, with odd $`d`$. Move to the nearest integer by unit edges, then use the odd-denominator continued fraction or its reflection on the remainder. Integer translation uses at most $`|b|+1`$ edges, and Euclidean division on the remainder uses at most $`|d|`$ by strictly decreasing absolute remainders. This also works when the remainder vanishes.

Represent each coset $`\Gamma\backslash{\rm SL}_2(\mathbb Z)`$ by a matrix of norm at most $`N^2`$. To see this lift the bottom row class first with $`1\le d\le N`$. Choose $`1\le c\le Nd`$ in its residue class, additionally $`1\bmod p`$ at primes dividing $`d`$ away from $`N`$, by the Chinese remainder theorem. Then $`(c,d)=1`$. Complete by Bézout with the stated bound, and take the identity for the trivial coset. A cusp stabilizer up to conjugacy in $`\Gamma`$ is generated modulo signs by $`\tau T^w\tau^{-1}`$ for one of these representatives and $`1\le w\le N`$, with $`T`$ the unit translation. This matrix has norm at most $`4N^5`$. Its true period is zero by evaluating at its fixed cusp. By (3) the integer $`h`$ vanishes there too. Torsion elements are automatic. Thus $`h`$ defines an integral cohomology class of the compact modular curve. The same representatives and the usual generators of the full modular group give Schreier generators of $`\Gamma`$ of norm at most $`4N^4`$.

## 3. Hecke comparison on small generators

Use representatives $`\alpha_i=\left(\begin{smallmatrix}a&b\\0&d\end{smallmatrix}\right)`$ with $`ad=n,\ 0\le b<d,\ (a,N)=1`$ in the standard formula for $`T_n`$ at level $`N`$, including the bad-prime operators. For each $`g\in\Gamma`$ write $`\alpha_i g=g_i\alpha_{\pi(i)}`$, where $`g_i\in\Gamma`$ and the indices are permuted. The action on additive characters is $`(T_n h)(g)=\sum_i h(g_i)`$. Indeed this is the pullback and trace on paths, with endpoint ambiguities canceling under the permutation. For the actual integrals it follows directly by summing the primitives $`F(\alpha_i z)`$, whose derivative is $`a_n`$ times the original one. Thus $`T_n r=a_n r`$.

There are at most $`n^2`$ representatives. The entries of $`\alpha_i`$ are at most $`n`$ and those of $`\alpha_i^{-1}`$ at most one in magnitude. Hence $`\|g_i\|\le4n\|g\|`$. On the small Schreier generators (3) gives
```math
|(T_n h-a_nh)(g)|
                    \le12N^4(4n^3+2n)\epsilon<1
                              \qquad(n\le6912).
```
The rightmost bound is below $`2\cdot10^{-13}`$ at the endpoint. The left side is an integer, so all these identities hold exactly.

The level index is $`41472`$. In the decomposition of complex cohomology into holomorphic and antiholomorphic classes these eigenidentities leave only the lines of $`f`$ and $`\bar f`$. Indeed on a holomorphic differential the first Fourier coefficient of $`T_n`$ is its $`n`$-th coefficient. Thus up to $`41472/6=6912`$ its coefficients agree with those of a scalar multiple of $`f`$. The weight-two valence bound applied to the difference proves equality, and conjugation handles the other part. Reflection $`z\mapsto-\bar z`$ acts on the tree and preserves the rounded edge values, since $`f`$ has real coefficients. Its invariant line in this two-dimensional cohomology space is the real period line. Consequently $`h`$ and $`r`$ are proportional over $`\mathbb R`$.

The character $`r`$ is nonzero, for instance by the positive value in (4) of the full-analytic note and the equivalence of $`a/D`$ to 0 for $`(a,D)=1`$. To see also that $`h\ne0`$, sum $`h`$ instead of $`r`$ along the very paths computing the twist. The total error is bounded by $`2\cdot90119762\epsilon`$ since opposite numerators are paired. Each such path ends at $`g0`$ for some $`g\in\Gamma`$, and the weighted sum for $`r`$ is within $`10^{-40}`$ of 2048. Thus $`h\ne0`$. Write $`r=\lambda h`$. There is a small Schreier generator with nonzero integer $`h(g)`$; using (3) gives
```math
|\lambda-1|\le 12N^4\epsilon<10^{-23}.       \tag{4}
```

## 4. Controlling the scale

Here a bound on the degree of a cyclic **isogeny** suffices. No bound on the modular degree of $`E`$ is used. The curve has no rational cyclic isogeny of degree greater than two. First there is no invariant cyclic subgroup of order four, since the mod-four image in [`cassels-full-two.md`](cassels-full-two.md) §5 is the full kernel modulo two. An invariant subgroup generated by $`v`$ would require $`H\bar v`$ to be in the line of $`\bar v`$ for every binary matrix $`H`$. For odd primes in Mazur's list the following good Frobenius tests give irreducible characteristic polynomials modulo each candidate. In each row the discriminant $`a_p^2-4p`$ is a nonsquare modulo all the listed primes.

| $`p`$ | $`a_p`$ | Candidate degrees excluded |
|---:|---:|---|
| 3 | 0 | 5, 11, 17 |
| 11 | -4 | 3, 13, 19 |
| 19 | 4 | 7, 37, 43, 67, 163 |

Choose the optimal elliptic quotient $`E_0`$ of the modular Jacobian for this form and a rational isogeny $`E_0\to E`$ with cyclic kernel. One exists by starting with an isogeny and removing full multiplication subgroups from its kernel. Its degree $`m_0`$ is at most two by the same bound applied to the dual isogeny. The optimal quotient has connected kernel, hence its complex integral homology map is onto by the homology sequence of complex tori. The Abel–Jacobi map from the curve induces the integral homology isomorphism to the Jacobian. Therefore for the composed parametrization $`\phi:X_0(N)\to E`$ the period image in the elliptic lattice has index $`m_0`$.

Take the positive integral Manin multiplier $`c_\phi`$, changing sign on the target if necessary. The real projection of the full elliptic lattice is $`\omega\mathbb Z`$, since the three roots are real and the lattice is rectangular. Periods of $`F`$ on the modular curve are precisely obtained from paths representing elements of $`\Gamma`$; the cusp loops contribute zero. Projecting the index-$`m_0`$ sublattice to the real axis therefore gives
```math
c_\phi\, r(\Gamma)=b_0\mathbb Z,\qquad
                              1\le b_0\le m_0\le2 .
```
If $`h(\Gamma)=g_0\mathbb Z`$ with $`g_0`$ a positive integer, this reads $`c_\phi\lambda g_0=b_0`$. The integral factors and (4) force **$`\lambda=1`$**. In particular all closed real periods in the chosen units are integers.

## 5. Exact conclusions

For $`q`$ prime to $`N`$, every reduced fraction $`a/q`$ is equivalent to 0 under $`\Gamma`$. Thus
$`\Re(F(a/q)-F(0))/\omega`$ is integral. Since the character sum at $`D`$ has total mass zero, the normalized twist value in (4) of the full-analytic note belongs to $`\tfrac12\mathbb Z`$. The interval proves it is exactly 1024. The same argument gives exact normalized central values $`0,0,0,16`$ at the four control twists $`29,41,53,101`$, respectively, using the original period in $`\sqrt q L(E_q,1)/\Omega_E`$.

At $`p=3`$ use the primitive Hecke identity
```math
a_3 F(0)=F(0)+\sum_{a=0}^2 F(a/3).
```
It follows by taking the limit at zero in the identity of primitives normalized at infinity. Since $`a_3=0`$, $`4F(0)/\omega`$ is integral. Here $`F(0)=L(E,1)`$ is real by the radial limit. The central ball in the full-analytic note forces this integer to vanish. Finally the period, regulator, torsion and component identities in §5 there give the exact factor 16 in (1). The second derivative has not been rounded to a rational value. No integrality or rationality assertion for that derivative divided by the real regulator is used or deduced.

The companion calculation is in [`cassels-period-path.cc`](../checks/cassels-period-path.cc).

The companion calculation is in [`cassels-period-table.txt`](../checks/cassels-period-table.txt).
