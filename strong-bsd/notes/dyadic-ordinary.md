# Specialization at the candidate prime in the split case

Use $`E:y^2+y=x^3+x^2-2x,\ N=389,\ K=\mathbb Q(i)`$ and the dyadic ring class fields, modular map $`\phi`$, points $`Y_a`$ and odd indices $`J_a`$ from [`dyadic-tower.md`](dyadic-tower.md) and [`dyadic-reflection.md`](dyadic-reflection.md). Let $`a\ge6`$, and suppose
```math
\ell\mid J_a,\qquad
             k=v_2(\ell^2-1),\quad e=k-1,\quad b=2^e.
```
Here $`\ell`$ is prime. We have $`\ell>47,\ e\ge4`$ by [`dyadic-fricke.md`](dyadic-fricke.md). In particular $`\ell\ne N`$. For $`\ell\equiv1\bmod4`$ we prove
```math
2^{a-e}\le\frac{390}{64}\,b^2\ell(\ell-1).
                                                                    \tag{1}
```
For the first open split class this implies
```math
a\ge46,\quad\ell\equiv17\bmod32
                        \quad\Longrightarrow\quad\ell\nmid J_a.     \tag{2}
```

The case $`a<2e`$ of (1) is immediate. Assume $`a\ge2e`$, put $`n=a-e`$, and take the $`b`$ leaves of a depth-$`n`$ CM parent. The real trace factor argument of [`dyadic-marked.md`](dyadic-marked.md) §1, with $`h=k`$, provides a pair of primitive frequencies at which the Fourier sums of the leaves vanish modulo $`\ell`$ after extension of scalars. More explicitly, it gives an integral group-ring combination in $`\ell E(H_a)`$ and the same for all its translates. Thus one may first apply any additive character on the local points killed by $`\ell`$ in the sense that it annihilates $`\ell`$ times the local group. The same two Fourier sums then vanish on the character values. In the parent frame the cyclic kernels are $`\langle A+jB\rangle`$ in a basis of the $`b`$-torsion, up to the fixed odd reindexing of [`dyadic-marked.md`](dyadic-marked.md) §3, which is absorbed into the choice of primitive frequencies.

## 1. The unramified local character

Let $`R=W(\overline{\mathbb F}_\ell)`$ be the Witt ring and $`\sigma_\ell`$ its arithmetic Frobenius, inducing $`x\mapsto x^\ell`$ on the residue field. For $`Q\in E(R)`$ put
```math
C_\ell(Q)=(\sigma_\ell^2-a_\ell\sigma_\ell+\ell)Q,\qquad
       \Psi(Q)=\frac{t(C_\ell(Q))}{\ell}\bmod\ell ,
                    \qquad t=-x/y ,
```
where $`a_\ell`$ is the trace of Frobenius on the elliptic curve. The first point reduces to the origin by the characteristic polynomial of Frobenius. In the formal group the last formula is additive, depends only on $`Q\bmod\ell^2`$, and vanishes on $`\ell E(R)`$. If two lifts of the same point differ by a formal point with $`t=\ell v\bmod\ell^2`$, their character values differ by
```math
v^{\ell^2}-a_\ell v^\ell .                \tag{3}
```
This formula uses arbitrary lifts. Only the identification in §2 below uses the split hypothesis. The fields $`H_a`$ are unramified at $`\ell`$, so $`\Psi`$ applies to our divisibility.

## 2. Ordinary CM and a rational function

In this section assume $`\ell`$ splits in $`K`$. Every CM source in the tower has ordinary reduction, since $`\mathbb Q_\ell(i)`$ is split and cannot embed in the local division algebra at a supersingular reduction. All reductions can be taken over the unramified ring above, by starting at the Gaussian elliptic curve and lifting its prime-to-$`\ell`$ finite subgroups.

At conductor $`2^j`$ the reduced endomorphism ring is exactly $`\mathcal O_j=\mathbb Z+2^j\mathbb Z[i]`$. Indeed it is a commutative order in $`K`$ containing $`\mathcal O_j`$, and at two the integral action must preserve the original Tate lattice by good reduction. Its multiplier ring at two is $`\mathcal O_j\otimes\mathbb Z_2`$ by the CM lattice description. At odd primes the order is already maximal. Consequently distinct source classes at this conductor stay distinct on reduction. To see this, represent their difference by an invertible ideal prime to $`2\ell`$. If the quotient by the ideal kernel returned to an isomorphic reduced curve, the composite would be an endomorphism of that curve and hence the reduction of an element of $`\mathcal O_j`$. Its degree is prime to $`\ell`$. The kernel then identifies the ideal as principal, by the prime-to-$`\ell`$ torsion comparison and the original invertible CM lattice.

On the ordinary locus modulo $`\ell^2`$ there is a morphism $`\Phi`$ taking the quotient by the canonical connected subgroup of order $`\ell`$ and transporting the level. Indeed the component of the identity in the $`\ell`$-torsion of the special fiber lifts uniquely as an open-and-closed finite flat subgroup by lifting idempotents. One may do this on fine charts and descend. Modulo $`\ell`$ the morphism on the modular curve is Frobenius. At the Tate cusp it sends $`q`$ to $`q^\ell`$.

For a CM pair $`z`$ here, $`\Phi z=\sigma_\ell z`$ modulo $`\ell^2`$. The two $`\ell`$-ideal factors give complementary subgroups in the CM model, and the one with connected special fiber is the canonical subgroup just described. Its quotient thus belongs to the same CM set and keeps the $`N`$-orientation. Arithmetic Frobenius also preserves this set and its orientation, since it is over $`K`$ at a split prime. Both pairs have identical reduction. Injectivity on the source classes and uniqueness of the level line of the specified orientation prove the claim. This also applies to the next iterate.

Write $`f=\sum_{j\ge1}a_j q^j`$ for the normalized weight-two newform, taking the sign of $`\phi`$ with $`\phi^*\omega_E=f\,dq/q`$. On the ordinary special fiber the function
```math
\frac1\ell\,t\big(\phi\circ\Phi^2-
                         a_\ell\phi\circ\Phi+\ell\phi\big)\bmod\ell
```
is regular, since the point-valued morphism reduces identically to the origin. At our CM reductions it gives $`\Psi(\phi(z))`$. Its expansion at the Tate cusp is
```math
\sum_{\ell\nmid j}\frac{a_j}{j}q^j.           \tag{4}
```
In fact the elliptic formal logarithm of $`\phi`$ there is $`w(q)=\sum a_j q^j/j`$. One can replace $`t`$ by the logarithm on the displayed difference, since they agree modulo $`\ell^2`$ for formal parameters divisible by $`\ell`$. At this cusp the canonical quotient works over the full Witt ring. Before reduction the logarithmic expression is
```math
\frac{w(q^{\ell^2})-a_\ell w(q^\ell)+\ell w(q)}{\ell}.
```
Terms with $`\ell\mid j`$ cancel by the Hecke recursion, proving (4).

This function is the restriction of a rational function $`F_\ell`$ with poles bounded by $`\ell`$ times the Hasse divisor. Here are details of the weight and denominator. Write $`A`$ for the normalized Eisenstein series of weight $`\ell-1`$; it has $`\ell`$-integral expansion congruent to $`1`$. Indeed in the Bernoulli recurrence the numbers through index $`\ell-2`$ are $`\ell`$-integral and $`\ell B_{\ell-1}\equiv-1\bmod\ell`$, which gives the assertion by the Eisenstein expansion. Its reduction is the Hasse invariant by the $`q`$-expansion principle. For an integral form $`V`$ of weight $`w`$ use
```math
\Theta V=A\,q\frac{dV}{dq}
                -\frac{w}{\ell-1}V\,q\frac{dA}{dq}.
```
The extra terms in the differentiated modular transformation cancel, giving a form of weight $`w+\ell+1`$, integral at $`\ell`$ by the expansion principle at good level. Its reduced expansion is the ordinary $`q`$-derivative multiplied by $`q`$. After $`\ell-2`$ steps starting from $`f`$ the weight is $`\ell(\ell-1)`$. Hence
```math
F_\ell=\frac{\Theta^{\ell-2}f}{A^\ell}
                     \pmod\ell
```
has the stated pole bound and expansion (4), using Fermat's theorem. Equality on the ordinary locus follows from the expansion on the irreducible modular curve. The same calculation may be made after adding auxiliary full level prime to $`\ell N`$ to work entirely with line bundles on smooth curves.

## 3. The full frame curve

The following geometric details work for either splitting behavior at $`\ell`$. Over $`\overline{\mathbb F}_\ell`$ let $`\mathcal C_b`$ be the compactified modular curve of elliptic curves with cyclic level $`N`$ and a basis $`A,B`$ of the $`b`$-torsion. Here $`A,B`$ denote torsion points. Fixing their Weil pairing specifies a geometrically connected component. These are smooth good-level modular curves, since $`\ell\nmid bN`$; connectedness for a fixed pairing also follows by the connected characteristic-zero curve for $`\Gamma_0(N)\cap\Gamma(b)`$ and smooth proper reduction. The degree over the $`j`$-line on a component is
```math
\mu=390\cdot\frac{|{\rm SL}_2(\mathbb Z/b)|}2
                        =390\cdot\frac{3b^3}8 .
```
Indeed the only generic identifications of bases are the simultaneous two signs. There are $`b/2`$ components. The Hodge bundle has degree $`\mu/12`$ on each by the modular discriminant, whose divisor consists of the cusps counted with widths.

Let $`p_j`$ be the morphism to $`X_0(N)`$ given by quotienting by $`\langle A+jB\rangle`$ with the level line transported. Fix a primitive $`b`$-th root $`\xi`$ in $`\overline{\mathbb F}_\ell`$. Two useful expressions are the rational function and the regular differential
```math
F_\xi=\sum_{j\bmod b}\xi^j p_j^* F_\ell,\qquad
          \omega_\xi=\sum_{j\bmod b}\xi^j p_j^*\phi^*\omega_E .
                                                                    \tag{5}
```
The first uses the modular form expression of §2. Both are nonzero on every component.

To check this, use a Tate curve with $`q=t^b`$, level line $`\mu_N`$, and basis $`A=t,\ B=\zeta^w`$, with $`\zeta`$ a primitive $`b`$-th root and $`w`$ odd chosen for the specified component. Replace $`A,B`$ by $`vA,v^{-1}B`$ for an odd unit $`v\bmod b`$, in additive notation. The $`j`$-th quotient then has Tate parameter $`t\zeta^{w j v^{-2}}`$ by taking a generator with first exponent one. For a basis at a cusp these choices may be viewed on a punctured formal disk, which suffices to test nonvanishing. Write $`\xi=\zeta^d`$. Choose $`s\in\{1,3,5,7\}`$ representing $`-d/w\bmod8`$ and choose $`v^2\equiv-ws/d\bmod b`$, possible since the right side is one modulo eight. Then the coefficient at $`t^s`$ in the first expression is $`b a_s/s`$ by (4), and that of $`t^s\,dt/t`$ in the second is $`b a_s`$. The four $`a_s`$ are $`1,-2,-3,-5`$, all nonzero modulo $`\ell`$.

On each component the pole divisor of $`F_\xi`$ has degree at most
```math
\ell(\ell-1)\mu/12 .
```
Indeed all summands have the same bound by $`\ell`$ times the Hasse divisor on the source. The isogenies have degree prime to $`\ell`$, hence identify Hodge lines compatibly with the Hasse invariant by functoriality of Verschiebung. There are no additional poles at cusps by the modular form expression. The zero divisor of $`\omega_\xi`$ has degree at most $`\mu/6`$, since the bundle of differentials allowing simple poles at the cusps is the square of the Hodge bundle by Kodaira–Spencer.

## 4. Counting the split zeros

Return to split $`\ell`$ and take $`\xi`$ to give one of the vanishing frequencies, with the constant odd reindexing absorbed. The opposite frequency vanishes as well. For each depth-$`n`$ parent this gives a zero of $`F_\xi`$ for a compatible basis. On the same underlying pair there are at least $`b^2`$ choices of basis giving a zero, counting the components together. Indeed translations and reversal $`j\mapsto\pm j+c`$ give $`2b`$ projective changes of basis permuting the list up to these operations. An additional projective matrix outside that subgroup is the change of slope
```math
z\longmapsto(1+b/2)z/(1+(b/2)z),
```
which fixes every slope in the chart since $`z^2-z`$ is even. This gives at least $`4b`$ projective changes. Each has $`b/2`$ scalar lifts, with the two signs identified, and there are no further automorphisms since the reduced order has units $`\{\pm1\}`$.

There are $`2^{n-1}`$ distinct parent sources by §2. Fricke at $`N`$ gives another $`2^{n-1}`$ pairs with the opposite $`N`$-orientation. They are disjoint since the two horizontal lines are distinct and cannot be exchanged by complex multiplication. The vanishing persists, since the level-$`N`$ quotient transports the basis, commutes with the prime-to-$`N`$ quotients, and negates $`\phi`$, hence also $`\Psi\circ\phi`$. All these reductions are ordinary and the functions have no poles there. Therefore
```math
2^n b^2\le\frac b2\ell(\ell-1)\frac\mu{12}.
```
This is (1).

Finally, when $`\ell\equiv17\bmod32`$, we have $`e=4`$. By [`dyadic-reach.md`](dyadic-reach.md) a prime divisor in this class would have $`W_a=\ell`$. Equations (1), (2) and (4) of [`dyadic-fifth.md`](dyadic-fifth.md) give
```math
\ell< \big((2379/1640)(1.965a+53)\big)^2
                                                  \qquad(a\ge29).
```
At $`a=46`$ this gives $`\ell<43266`$ while $`2^{42}>1560\cdot43266^2`$, contradicting (1). Thereafter the fourth power of the linear bound increases by a factor at most $`(1+1/46)^4<2`$ per step. This proves (2).
