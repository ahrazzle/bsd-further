# The strict three-Selmer group as a quotient of two class groups

Argument pending review. In the example of [`cassels-three.md`](cassels-three.md), a point and a line through it give two norm correspondences between arithmetically equivalent octic fields. Their cokernels compute the two strict three-Selmer dimensions. The strict condition means that the class vanishes at three already with finite coefficients.

## 1. Statement

Let $`A/\mathbb Q`$ be an elliptic curve, $`V=A[3]`$ and $`V^\vee=\operatorname{Hom}(V,\mathbb F_3)`$. By the Weil pairing $`V^\vee\simeq A_{-3}[3]`$. Assume all geometric component groups away from three have order prime to three. This condition is the same for the twist since the twisting character is unramified away from three. Assume also that inertia at three acts transitively on both sets
```math
X=V\setminus 0,\qquad Y=V^\vee\setminus 0 .
```
Write $`L,L'`$ for the fields of the two sets. Both have a unique prime over three. Use $`C,C'`$ for the minus parts under negation of their ordinary ideal class groups at three, that is, first take the three-primary subgroup and then the $`(-1)`$-eigenspace.

The incidence algebra associated to $`\{(T,\lambda):\lambda(T)=1\}`$ has degree 24 over $`\mathbb Q`$ and degree three over either field. Extend ideals to this algebra and norm to the other side, using the product over any factors. This gives maps
```math
\rho:C\longrightarrow C',\qquad
                  \sigma:C'\longrightarrow C .
```
They satisfy $`\sigma\rho=3,\ \rho\sigma=3`$. Indeed three lines contain a given point. Two distinct points lie on one such line each unless they are opposite, in which case no line contains both. On the odd part, contributions from other pairs cancel. The same holds with the roles reversed. This identity holds for ideals including ramified primes. Extend to a common normal field, where extending a norm is taking the product over the corresponding embeddings, and use injectivity of extension on fractional ideals. Negating point and line together preserves incidence.

Write $`T(A)`$ for the kernel of localization at three on $`\operatorname{Sel}_3(A)`$. Then
```math
\boxed{\quad
 T(A)\simeq\operatorname{Hom}(C'/\rho C,\mathbb F_3),\qquad
 T(A_{-3})\simeq\operatorname{Hom}(C/\sigma C',\mathbb F_3).
 \quad}                                                            \tag{1}
```
Both quotients are killed by three. In particular the order in (1) uses the image of the whole class group, including elements of order higher than three.

## 2. The two modules of functions

For $`Z=X,Y`$ write $`M_Z`$ for the odd functions $`Z\to\mu_3`$, and $`D_Z`$ for the odd functions $`Z\to\mathbb F_3`$ with untwisted values. Use additive notation for $`\mu_3`$. Let
```math
I:M_X\longrightarrow M_Y,\qquad
       If(\lambda)=\sum_{\lambda(T)=1}f(T).
```
Its kernel is the linear functions on $`V`$, identified with $`V`$ by the Weil pairing. Indeed oddness and the line sums give additivity as in [`cassels-three.md`](cassels-three.md) §1. Its image has dimension two, since each module has dimension four.

Over $`\mathbb Q`$, the kernel on $`H^1`$ is exactly $`H^1(V)`$. The division group contains the scalar minus one by transitivity, as in that note. The scalar acts by minus one on all the modules in the sequence, including the image and cokernel. Restriction to the absolute group over the division field identifies each $`H^1`$ with equivariant homomorphisms, where the kernel statement follows immediately. For local use, $`H^1(V)\to H^1(M_X)`$ is injective over any extension by the point-stabilizer argument of §2 of the same note. In particular it detects restrictions to inertia even if the action of inertia has order divisible by three.

For any of these modules $`W`$, let $`T(W)`$ impose unramifiedness away from three and vanishing at three. At infinite places the degree-one groups vanish. The component hypothesis gives $`T(V)=T(A)`$ by the local Kummer calculation in the same §2. The injectivities just proved give
```math
T(A)=\ker(T(M_X)\xrightarrow{I} T(M_Y)).              \tag{2}
```

## 3. Reciprocity and the direction of the map

Temporarily choose a primitive cube root $`\zeta`$. Define $`\lambda_T(U)`$ by $`e_3(T,U)=\zeta^{\lambda_T(U)}`$. Send $`f\in M_X`$ to $`F\in D_Y`$ by $`F(\lambda_T)=\log_\zeta f(T)`$. Similarly send $`h\in M_Y`$ to the function on $`X`$ with value $`\log_\zeta h(\lambda_T)`$ at $`T`$. The maps are independent of the choice since changing the root changes both signs. They are equivariant since $`g\lambda_T=\chi_3(g)\lambda_{gT}`$, where $`\chi_3`$ is the mod-three cyclotomic character. Alternation gives
```math
(IF)(T)=-\sum_{\lambda(T)=1} F(\lambda)
```
in these coordinates. In fact the points $`U`$ with $`\lambda_T(U)=1`$ give $`\lambda_U(T)=-1`$.

By Shapiro, $`T(D_Y)`$ consists of odd unramified cubic characters of $`L'`$ split at the prime above three. To check unramifiedness, restrict the permutation module to a local inertia group and apply Shapiro on each orbit. The stabilizers are exactly the intersections with that inertia group. The same argument uses the whole decomposition group for splitting. The splitting condition is automatic for an odd everywhere unramified character since negation fixes the unique prime above three. Thus class field theory identifies this group with $`\operatorname{Hom}(C',\mathbb F_3)`$. Similarly $`T(D_X)=\operatorname{Hom}(C,\mathbb F_3)`$.

Pulling a character back to the incidence algebra and summing to the point field is restriction followed by corestriction. Under class field theory restriction precomposes with norm and corestriction precomposes with extension of ideals. Equivalently, for a prime unramified in the common normal field one sums over Frobenius orbits above the prime and evaluates each character at the relative Frobenius. Such primes generate the ideal class groups. Consequently the arrow in (2) is precomposition by $`-\rho`$, proving the first assertion of (1). Interchanging the roles gives the second assertion.

## 4. A criterion for computing the full Selmer group

The local space $`H^1(\mathbb Q_3,V)`$ has dimension two by local duality and the Euler characteristic, since there are no local invariants. Its local Tate pairing using Weil pairing is nondegenerate symmetric. The Kummer image $`U`$ is a self-annihilating line. If there is a global class $`z`$ satisfying the conditions away from three with $`z_3\notin U`$, then
```math
\operatorname{Sel}_3(A)=T(A).                \tag{3}
```
Indeed a Selmer class pairs trivially with $`z`$ away from three, so global reciprocity forces its localization at three into $`z_3^\perp`$. This intersects $`U=U^\perp`$ trivially. Conversely, if even one point class has nonzero localization, the strict group has codimension one in Selmer. In this case all classes satisfying the other local conditions already satisfy the condition at three.

## 5. Application to 15121

Let $`A=E_{15121}`$ as in [`cassels-three.md`](cassels-three.md). The slope and line polynomials there give $`X,Y`$. Their Newton polygons give total ramification and hence both transitivity hypotheses. For the line set, each affine line of the vector space missing zero has equation $`\lambda(T)=1`$ for a unique covector $`\lambda`$, and the collinearity description is equivariant. The geometric component condition holds by the reduction types in that note.

For a relaxed class $`z`$ take $`R(s)`$ from [`cassels-lines.gp`](../checks/cassels-lines.gp). The script reuses the two fields of the preceding verifier. It checks the two incidence identities, the ideal valuations $`6,3`$, and
```math
R(s)\equiv 1-u-u^2\pmod {u^3},\qquad u=s^3/3,\quad v(u)=1.
```
Thus it gives a cohomology class satisfying all conditions away from three. Every unit cube is congruent to $`1`$ or $`-1`$ modulo $`u^3`$, since the residue field has three elements and $`v(3)=8`$.

Here is the corresponding necessary congruence for the Kummer line. The curve has good reduction at three with four residue points. For a choice of the square root of $`D=15121`$ in $`\mathbb Q_3`$, take the point $`P=(-8D,12D\sqrt D)`$ in short coordinates. Its reduction is a point of order two. The doubling slope has 3-adic valuation $`-1`$, since its numerator $`3X(P)^2+a`$ is a unit. Thus $`2P`$ has formal parameter of valuation one, as does $`4P`$. Multiplication by three on the formal subgroup sends it into depth at least two. If $`P`$ were three times a local point, multiplying that point by four would put it into the formal subgroup, a contradiction. This proves $`P`$ generates the local quotient.

By the usual Tate pairing via a function of divisor $`3(T)-3(O)`$, pairing the Kummer class of $`P`$ against the point of slope $`s`$ gives, up to inversion, the tangent value
```math
Y(P)-sX(P)-(a-s^4/3)/(2s).
```
Indeed the tangent has this divisor and leading coefficient $`-1`$ in the parameter $`-X/Y`$, a cube. This uses the Kummer pairing after restriction to the point field. Multiply by the cube $`u^3`$. Since $`v(s)=3`$ and
```math
u^3/s=s^8/27=a^2-4bs^2-(2a/3)s^4\equiv a^2\bmod u^3,
```
the resulting unit is $`-a^3/2\bmod u^3`$. In particular it is a rational unit modulo $`u^3`$ and is congruent to $`1`$ or $`-1`$ there. The same condition holds for every unit representing a class on the local Kummer line by taking powers and multiplying by unit cubes. The relaxed class fails this necessary condition.

Combining (1), (3), and rank zero with no rational three-torsion proves the following without any class-group computation:
```math
\mathrm{Ш}(A/\mathbb Q)[3]\simeq\operatorname{Hom}(C'/\rho C,\mathbb F_3).
                                                                    \tag{4}
```
In particular $`C'/\rho C`$ has dimension at least two by the two explicit classes. Equality in dimension here would still leave the question of division in the nine-Selmer group.

To reproduce all three certificates run

```bash
gp -f -q cassels-lines.gp
```
