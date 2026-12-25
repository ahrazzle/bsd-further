# A quartic test for the two-primary group of rational twists at 389

**Research draft, 20 December 2026.** This is a proposed arithmetic argument for the two-primary group. The accompanying program checks local signs and examples at 416 eligible primes up to 10,000. The density and the identification of the pairing require the argument below. The note has no Lean verification or external review.

Let
```math
E:y^2+y=x^3+x^2-2x,\qquad g(x)=4x^3+4x^2-8x+1,\qquad
 P_1=(0,0),\quad P_2=(1,0).
```
Use the rational basis and two-descent of [`descent-radii.md`](descent-radii.md), so that $`\operatorname{Sel}_2(E/\mathbb Q)`$ has basis the Kummer classes of these two points. Write $`X=E^{(d)}`$, where $`d>1`$ is odd and squarefree. Require that at each $`p\mid d`$ we have $`p\ne389`$ and $`g`$ has **no root** modulo $`p`$. This is equivalent to $`E(\mathbb F_p)`$ having odd order. Put
```math
D_1(t)=(t^2-4)^2+128-32t,\qquad
   b(p)=\left(\frac{2(t_p-2)}p\right),\qquad
   b(d)=\prod_{p\mid d} b(p),                                      \tag{1}
```
where $`t_p`$ is the **unique** root of $`D_1`$ modulo $`p`$.

**Proposed result.** All these twists have the same two-Selmer group in the common cohomology space. The Cassels–Tate pairing of its two basis images in $`\mathrm{Ш}(X/\mathbb Q)[2]`$ has value zero for $`b(d)=1`$ and $`1/2`$ for $`b(d)=-1`$. In the latter case
```math
\boxed{\quad X(\mathbb Q)=0,\qquad
               \mathrm{Ш}(X/\mathbb Q)[2^\infty]\simeq(\mathbb Z/2)^2.\quad} \tag{2}
```
For prime $`d`$ the two signs each have natural density $`1/6`$ among all primes. In particular the negative sign occurs for $`5,7,13,19,41,59`$, and the positive sign for $`67`$. The formulas give a test also for products, for instance the sign for $`35`$ is positive and that for $`455`$ is negative. The positive sign alone does not determine the rank.

The argument uses the divisor definition of the Cassels–Tate pairing, local norms and Chebotarev. It uses no analytic rank or leading-term formula. For $`d=7`$ the odd-primary and analytic calculations in [`dyadic-base-direct.md`](dyadic-base-direct.md) give the full leading formula, also without a low-corank BSD input. Section 5 records what can be transferred back to the original rank-two curve.

## 1. Norms and the common Selmer space

Put $`F=\mathbb Q(\sqrt d)`$. At every place of $`\mathbb Q`$ the local norm on $`E`$ from $`F`$ is onto. At split places this is immediate. At unramified finite places the reduction is connected, including type $`I_1`$ at 389. Use Lang's theorem on the connected special fiber, or equivalently the vanishing of the cyclic first cohomology there and the norm formula for finite modules. On the successive formal quotients use the residue trace and completeness. At odd ramified places the whole group over the ground field is uniquely two-divisible, by the assumption on $`g`$ and odd residue characteristic. Doubles of points over the ground field are norms.

At two the only remaining case is a ramified quadratic extension $`L/\mathbb Q_2`$ of discriminant exponent two since $`d`$ is odd. Reduction has order five. For $`n\ge1`$ the trace of $`\mathfrak m_L^{2n-1}`$ is $`2^n\mathbb Z_2`$, and the trace of $`\mathfrak m_L^{2n}`$ is $`2^{n+1}\mathbb Z_2`$, by the inverse different. In the formal parameter $`-x/y`$ the group law has no quadratic term since $`a_1=0`$. For a parameter of valuation at least $`2n-1`$ the norm therefore agrees with the trace modulo $`2^{n+1}`$, since the error has ground-field valuation at least $`\lceil3(2n-1)/2\rceil`$. This proves surjectivity by successive lifting, as in [`dyadic-even-reflection.md`](dyadic-even-reflection.md).

Identify $`E[2]=X[2]`$. A norm $`P=R+\tau R`$ from a nonsplit local quadratic extension gives the same Kummer class as $`R-\tau R`$ on $`X`$, with $`\tau`$ its nonidentity automorphism and twist coordinates taken on $`E`$. Indeed if $`2B=P`$, use $`B-\tau R`$ as the half on $`X`$. The two coboundaries agree on the quadratic subgroup and on its other coset, using the negative action on the latter. Thus the Kummer image for $`E`$ is contained in that for $`X`$. Equality follows from the local index of doubling, since the two-torsion modules are identical and the archimedean places split. This proves the Selmer assertion. The same calculation with the roles exchanged shows that a common class comes from a norm on either side. More explicitly, over any ground field $`k`$ of characteristic zero, the image of the Kummer class of $`P\in E(k)`$ in $`H^1(k,X)`$ is the inflated cocycle with value $`P`$ at $`\tau`$. Subtract the twisted coboundary of $`B`$ to see this. The kernel on points is exactly the group of norms.

Write $`\alpha_j`$ for the two images in $`\mathrm{Ш}(X/\mathbb Q)`$. They span $`\mathrm{Ш}(X/\mathbb Q)[2]`$ by the Selmer calculation.

## 2. A pairing with only one slope to evaluate

The torsor of $`\alpha_1`$ is the smooth projective model
```math
C:\quad d z^2=D_1(t).
```
Indeed, in coordinates $`w=2y+1,\ w^2=g(x)`$ intersect the cubic with $`w=tx-1`$, the pencil through $`-P_1`$. The remaining quadratic is $`4x^2+(4-t^2)x-8+2t=0`$. Its discriminant is $`D_1`$. Over $`F`$ the double cover is $`E`$, with descent $`U\mapsto P_1-\tau U`$. This agrees with the cocycle just computed. The branch points of the pencil are the four halves of $`P_1`$. Its poles are $`O,P_1`$. The fiber at $`t=2`$ consists of $`P_2,P_1-P_2`$, with $`D_1(2)=64`$. The discriminant of $`D_1`$ is $`2^{20}\cdot389`$. At an eligible odd prime, the reduction of the pencil is still separable of degree two with these four geometric branch points. Exactly one half of $`P_1`$ is rational over $`\mathbb F_p`$, since doubling is bijective. This proves the uniqueness in (1).

For arbitrary local points with finite slopes $`t_v\ne2`$ the formula for the pairing is
```math
\exp(2\pi i\langle\alpha_1,\alpha_2\rangle)
                             =\prod_v(d,t_v-2)_v,                  \tag{3}
```
using the quadratic Hilbert symbol. Here are details of the cochains in the divisor definition. On $`C_F`$ in the $`E`$ coordinates let $`D=[P_2]-[O]`$. Under the descent action on divisors,
```math
D+\tau D=\operatorname{div}(t-2).
```
The class of $`D`$ is $`P_2`$ in the degree-zero Picard group, with the negative twist action on this group. Thus the cocycle for $`\alpha_2`$ in that group lifts to the divisor cochain sending $`\tau`$ to $`D`$, and zero at 1. The coboundary lifts to the normalized function cocycle with value $`t-2`$ at $`(\tau,\tau)`$. It is already a cocycle since $`t`$ is fixed.

At a nonsplit place take $`B`$ with $`B+\tau B=P_2`$ in the original point action and put $`D_0=[B]-[O]`$. Then $`D=D_0-\tau D_0+\operatorname{div}(a)`$ for a local rational function over the quadratic extension, since the two sides without the principal divisor agree in the Picard group. Removing the coboundary of the local function cochain leaves the scalar $`(t-2)/(a\,\tau a)`$. The local term in the divisor definition is the invariant of this scalar cyclic algebra, up to the irrelevant sign on an element killed by two. Evaluating at the local point changes the scalar by a norm. This proves (3), including independence of the point. At a split place the cocycle restricts to zero. One can always avoid the finitely many excluded points by smoothness. This computation is also the norm obstruction used in [`dyadic-real-quartic.md`](dyadic-real-quartic.md).

## 3. Evaluation and the full two-primary group

At a nonsplit odd prime outside $`d`$, the slope is integral since the leading coefficient of $`D_1`$ is one. Moreover $`t_v-2`$ is a unit since $`D_1(2)=64`$ and $`d`$ is a nonsquare unit. Thus the unramified symbol is one, including at 389 if relevant. At $`p\mid d`$ a negative slope valuation would contradict parity in the equation. Hence $`t_v`$ is integral, reduces to $`t_p`$, and $`t_v-2`$ is a unit. Its symbol is $`((t_p-2)/p)`$.

At two the following exact choices have $`D_1(t)/d`$ a square, as seen by the even valuation and the odd part modulo eight.

| $`d\bmod8`$ | $`t`$ | $`v_2(D_1(t))`$ | odd part modulo eight | $`(d,t-2)_2`$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 4 | 1 | 1 |
| 3 | 14 | 6 | 3 | $`-1`$ |
| 5 | 10 | 6 | 5 | $`-1`$ |
| 7 | 6 | 6 | 7 | 1 |

The last column is $`(2/d)`$, using the Jacobi symbol. The real symbol is one. Substitution proves (1) and (3).

For the negative sign, the two classes are independent by alternation. They exhaust the two-Selmer dimension, so $`X`$ has rank zero. Its torsion is zero, since a rational point of prime order on the twist would give a rational invariant line on $`E`$ at that prime, excluded in the base inputs of [`dyadic-tower.md`](dyadic-tower.md). No nonzero element of $`\mathrm{Ш}(X/\mathbb Q)[2]`$ is twice a class in Sha, since such a double would annihilate the entire two-torsion under the pairing. Any element of order at least four in the two-primary group would contradict this. This proves (2) without assuming that Sha is finite.

## 4. Distribution, including congruence conditions

The splitting field of $`D_1`$ has Galois group $`S_4`$. Its action on the halves of $`P_1`$ projects to the full $`S_3`$ on $`E[2]`$ since $`g`$ is irreducible with nonsquare discriminant of squareclass 389. The translation kernel is nonzero. Otherwise $`P_1`$ would have Kummer class inflated from $`H^1(S_3,E[2])=0`$, by the normal subgroup of order three and its zero invariants. The class is nonzero by the basis calculation. The kernel is therefore the full translation group by irreducibility, proving the assertion.

For the roots $`t_j`$ of $`D_1`$ adjoin all four square roots of $`2(t_j-2)`$. Their product up to sign is $`32`$, so the kernel over the quartic splitting field is contained in the even-weight sign changes. It is the entire group of order eight. Indeed at 331 the roots are $`36,182,185,259`$ with respective signs $`+,-,-,+`$ for these four radicands. Frobenius thus gives a weight-two change. The reductions are distinct and nonzero for the radicands, so this prime is unramified in the enlarged field. The $`S_4`$-conjugates generate all the even-weight changes.

The subgroup of sign changes lies in the commutator subgroup. Commuting a weight-two change with a lift of a permutation taking its pair to a pair with one common element produces another weight-two change, and all are conjugate. Thus the maximal abelian subextension is exactly $`\mathbb Q(\sqrt{389})`$. Eligible primes act as three-cycles on the four roots, a proportion $`8/24`$. On the unique fixed root the sign of the square root is exactly (1). Multiplication by the central simultaneous sign change pairs the two alternatives, proving the stated densities by Chebotarev.

More precisely, within any reduced residue class modulo $`h`$ with $`389\nmid h`$, the two conditional densities are still $`1/6`$ each. When $`389\mid h`$ both vanish in nonsquare classes modulo 389, and each equals $`1/3`$ in square classes. Indeed the intersection with the cyclotomic field is determined by the abelian subextension just computed. The latter case restricts the permutations to the even ones, of which eight out of twelve are three-cycles.

## 5. Return to the rank-two curve

Suppose $`b(d)=-1`$. Then $`E(F)=E(\mathbb Q)`$, since for each point the difference from its conjugate lies in $`X(\mathbb Q)=0`$. In fact
```math
\mathrm{Ш}(E/F)[2^\infty]=0 .                              \tag{4}
```
To see this take a class in $`\operatorname{Sel}_2(E/F)`$ and view it on $`X/F`$. Corestrict it to $`\mathbb Q`$. Its image in $`\mathrm{Ш}(X/\mathbb Q)[2]`$ pairs to zero against $`\alpha_1,\alpha_2`$ by restriction-corestriction adjunction of Cassels–Tate, since both classes restrict to zero. By (3) this image vanishes. Thus corestriction on Selmer classes is zero, since $`X(\mathbb Q)=0`$. On the common module restriction of corestriction is $`1+\tau`$, so every class is invariant.

The two-torsion has no $`F`$-point other than zero by irreducibility of the cubic. Inflation-restriction therefore gives the invariant classes by restriction uniquely from $`H^1(\mathbb Q,E[2])`$. The resulting classes are locally Kummer over the ground field. Indeed the kernel of restriction on the local Weil–Châtelet group of $`E`$ at a nonsplit place is the quotient of the local $`X`$-points by norms, which is zero by the common Kummer images in §1. Thus the two-Selmer group over $`F`$ consists of the rational classes, proving (4).

Write $`\Delta`$ as in [`dyadic-reflection.md`](dyadic-reflection.md). Without any finiteness assumption on the odd-primary groups we have
```math
\begin{aligned}
       \Delta_E(F)&=\Delta_E(\mathbb Q)\,\Delta_X(\mathbb Q)/4,\\
       \mathrm{Ш}(E/F)_{\rm odd}&\simeq
        \mathrm{Ш}(E/\mathbb Q)_{\rm odd}\oplus\mathrm{Ш}(X/\mathbb Q)_{\rm odd}.
 \end{aligned}                                                       \tag{5}
```
For the second identity use restriction and the two character projections away from two. For the first let $`D_F`$ be the field discriminant and $`\omega_+`$ the primitive positive real period of $`E`$. The periods over $`\mathbb Q`$ are $`2\omega_+,2\omega_+/\sqrt{D_F}`$. Their product is the period over $`F`$, since the original model stays minimal. All finite component numbers are one. At odd primes dividing $`d`$ the twist has type $`I_0^*`$ with irreducible residual cubic by the test on $`g`$. At 389 use $`I_1`$. At two the twist is unramified if $`d\equiv1\bmod4`$, with the usual unramified twist differential scaling. If $`d\equiv3\bmod4`$, use
```math
Y^2=X_0^3+4d X_0^2-32d^2 X_0+16d^3,\qquad
       X_0=4d x,\quad Y=4d\sqrt d(2y+1).
```
It has type $`II^*`$ at two by the Tate steps given in [`dyadic-base-direct.md`](dyadic-base-direct.md), which work in this entire residue class. The differential scaling is $`1/(2\sqrt d)`$. The regulator over $`F`$ is four times the rational regulator by the relative height and equality of the lattices. Artin formalism gives (5).

At $`d=7`$ the companion note gives $`\Delta_X(\mathbb Q)=4`$ and trivial odd Sha. Consequently $`\Delta_E(F)=\Delta_E(\mathbb Q)`$ and restriction identifies the full Sha groups. This transfers the open rational coefficient exactly. It does not determine it.

The companion [`dyadic-norm-seven.py`](../checks/dyadic-norm-seven.py) checks the local table, discriminant, the sign change at 331 and the root tests through 10000. The density assertion is a Galois group computation, independent of the finite sample.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
