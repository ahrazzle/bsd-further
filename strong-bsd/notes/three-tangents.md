# One finite table for the real coefficient and the regulator

Proof proposal. Take $`E:y^2=x^3+x^2-25x+39`$, $`K=\mathbb Q(\sqrt{-151})`$ and $`p=5`$. Write $`P=(-1,8)`$, $`Q=(7,16)`$ and $`R=(-303/49,60\sqrt{-151}/343)`$. The construction below uses three simultaneous first Heegner moments at **one** squarefree conductor. A table of 31 real minima built from them determines both the entire normalized modular form and the full real regulator.

The arithmetic inputs are the conjugate Kummer pairing and its finite cup calculation in [`leading-unit.md`](leading-unit.md) §§2–3, the finite conductor-1088 witness and its unit conclusion in degree one, and the lattice proof in the companion [`real-1088.md`](real-1088.md). The arithmetic hypotheses here are proposed inputs under review. The argument needs no formula for the leading coefficient in positive rank. It uses an exact newspace calculation for modular forms.

The three primes are specified by finite Frobenius conditions, with existence by Chebotarev. They have not been enumerated. The numerical primes in [`mixed-1088.md`](mixed-1088.md) give explicit height directions independently. They are not asserted to realize the three special Frobenius conditions below. In particular there is no claim to have evaluated this table by constructing the full ring class field.

## 1. An elementary residual calculation

Put $`T=E[5]`$, write $`\rho`$ for its action and $`e`$ for the Weil pairing in a fixed basis of $`\mu_5`$. Choose Kummer cocycles $`x_P,x_Q,y`$ for $`P,Q,R`$ over $`K`$. The first two can be chosen invariant under complex conjugation and the third anti-invariant. On the kernel of $`\rho|_{G_K}`$ they are ordinary homomorphisms. For $`\sigma\in G_K`$, conjugation on this kernel carries their evaluations to their images under $`\rho(\sigma)`$. For $`\sigma`$ outside $`G_K`$ the same holds with an extra minus sign on $`y`$.

At the prime of $`K`$ over 3191 with $`\sqrt{-151}\equiv1473`$, the reduced curve has order $`3200=128\cdot25`$. Direct finite arithmetic gives
```math
[128]P=(2182,1771),\qquad [128]R=(2449,1192),\qquad
  [128]Q=(1038,1934).
```
The first two are independent five-torsion points, and the third is four times the first plus twice the second. Thus $`T`$ is entirely rational on this residue field. The point classes of $`P,R`$ are a basis modulo five there, since multiplication by 128 is a projection up to a unit onto the full five-primary plane. Let $`\xi`$ be arithmetic Frobenius at that place. The finite-field Kummer isomorphism evaluated at Frobenius gives
```math
\rho(\xi)=1,\qquad u=x_P(\xi),\quad w=y(\xi)
       \ \text{independent},\qquad x_Q(\xi)=4u+2w.               \tag{1}
```
No choice of a splitting of the five-division fields of $`P,Q,R`$ affects (1).

Fix $`\sigma_0`$ in inertia at 151 inducing the nonidentity automorphism of $`K`$. It acts trivially on $`T`$ by good reduction. The element
```math
\eta=(\xi(\sigma_0\xi\sigma_0^{-1})^{-1})^3
```
has evaluations $`0,0,w`$ on $`x_P,x_Q,y`$. Choose $`h\in G_K`$ with $`\rho(h)w=u`$. This is possible since the residual image contains $`\operatorname{SL}_2(\mathbb F_5)`$. Indeed multiplicative inertia at 17 gives a transvection since the discriminant valuation is one, and residual irreducibility over $`K`$ gives a conjugate with a different fixed line. The elementary matrices on the two lines generate the indicated group. For $`a,b\in\mathbb F_5`$, define $`\eta_{a,b}`$ by
```math
\eta_{a,b}=(h\eta h^{-1})^a\eta^b
```
using any integer representatives. It has evaluations $`0,0,au+bw`$.

For $`\ell=3,7`$ choose an arithmetic Frobenius lift at $`\ell`$, multiplying by $`\sigma_0`$ if needed to obtain $`s_\ell\in G_K`$. Its matrix still has determinant $`\ell`$ and trace $`a_\ell`$ modulo 5. Put
```math
\xi_\ell=(s_\ell\xi s_\ell^{-1})
                             (s_\ell^{-1}\xi s_\ell)^\ell .
```
The Cayley–Hamilton identity $`A+\det(A)A^{-1}=(\operatorname{tr}A)1`$ shows that all three evaluations on $`\xi_\ell`$ are the evaluations on $`\xi`$ times $`a_\ell`$. This group word requires no value of $`a_\ell`$ as an input.

## 2. Three Frobenius prescriptions

Work at one fixed scalar precision, modulo five. For a row $`x=x_P,x_Q`$, take an unramified-outside-support scalar primitive $`U_x`$ of $`x\cup y`$, anti-invariant under conjugation. Its existence and the local compact cup formula are those in [`tangent-recovery.md`](tangent-recovery.md) §1. In the cyclotomic kernel at an admissible element $`g`$, the corrected scalar is
```math
F_x(g)=U_x(g)-e\big((\rho(g)-1)^{-1}x(g),y(g)\big).
```
Admissibility here means $`\rho(g)-1`$ invertible. The mixed entry for a new logarithm trivial at the old support is $`F_x(g)`$ times a common unit. Normalize the new logarithms in their respective chosen places using the same fixed basis of $`\mu_5`$ and the same residue cup normalization. In particular one must keep a place above each prime, not merely its unmarked Frobenius conjugacy class.

Let $`\delta`$ be a Frobenius at a place of $`K`$ above 11 and set $`\gamma=\delta^5`$. The prime 11 splits, is one modulo five and has $`a_{11}=-2`$. Thus $`\rho(\gamma)=-1`$, since $`(\rho(\delta)+1)^2=0`$ modulo five. Also $`\gamma`$ fixes the fifth roots of the fixed support generators by the fifth power, since $`\delta`$ fixes $`\mu_5`$. We have $`F_x(\gamma)=0`$ for both rows. Indeed on the subgroup generated by $`\delta`$, $`x=dV`$ with $`V=(\rho(\delta)-1)^{-1}x(\delta)`$. The scalar $`U_x-V\cup y`$ is a homomorphism there. At $`\gamma`$ it is exactly the corrected scalar, so its value vanishes.

Use the commutator convention $`[v,z]=vzv^{-1}z^{-1}`$. For $`v,z`$ in the kernel of $`\rho|_{G_K}`$, the degree-one cocycles vanish on their commutator and
```math
F_x(\gamma[v,z])
               =-e(x(v),y(z))+e(x(z),y(v)).                     \tag{2}
```
This follows directly by evaluating $`dU_x=x\cup y`$ on the two product orders. The commutator fixes all the designated radicals since both elements act by translations on fifth roots over the cyclotomic field. Thus the individual translations in (1) need not themselves fix those radicals.

For $`v=\xi,z=\eta_{a,b}`$, (2) gives the two entries
```math
(J_P,J_Q)=(-b,\,2a-4b)e(u,w)
```
up to the common unit. The signed rational column in the three-dimensional alternating model is $`(J_Q,-J_P)`$. Prescribe three distinct primes with the following Frobenius elements.

| Slot | Element | Signed column, omitting the common factor |
|---|---|---|
| $`0`$ | $`\gamma[\xi,\eta_{3,0}]`$ | $`(1,0)`$ |
| $`3`$ | $`\gamma[\xi_3,\eta_{2,1}]`$ | $`(0,a_3)`$ |
| $`7`$ | $`\gamma[\xi_7,\eta_{0,1}]`$ | $`(a_7,a_7)`$ |

For existence take a common finite Galois quotient retaining the cocycles and the scalar primitives, the residual representation, the fixed radicals, and their conjugates. For example the cocycle law in [`tangent-recovery.md`](tangent-recovery.md) §5 gives a finite group containing each row of data. All three prescribed elements have determinant one, act by $`-1`$ on $`T`$, and fix the relevant fifth radicals. Chebotarev gives good split primes and choices of places with these Frobenius values. They are one modulo five and have point count prime to five. The class number of $`K`$ is seven, so the normalized split logarithms extend and are trivial at the fixed places.

Let $`s`$ be the product of the three primes, $`H_s`$ its ring class field, $`Z_s`$ the oriented CM point mapped to $`E`$, and $`\lambda_i`$ the three logarithms with values represented by $`0,\ldots,4`$. Use the actual weighted points
```math
Y_i=\sum_{\alpha\in\operatorname{Gal}(H_s/K)}
                     \lambda_i(\alpha)\,Z_s^\alpha.
```
Each belongs to the corresponding degree-five field $`L_i/K`$. Put $`L=L_0 L_3 L_7`$, a Galois extension of $`\mathbb Q`$. The three fields are independent over $`K`$ by the separate inertia coordinates.

By the finite Kummer unit comparison in degree one, **one and the same** $`\mu\in\mathbb F_5^\times`$ satisfies
```math
(Y_0,Y_3,Y_7)\equiv
                    \mu\,(P,\ a_3Q,\ a_7(P+Q))\pmod{5E(L)}.       \tag{3}
```
Indeed the zero constant matrix and primitive Pfaffian comparison give a common scalar on all linear coefficients in the single tuple. In the signed basis $`P,Q,R`$ the mixed entries give exactly the last column of the table. The third coordinate vanishes to first order. Restricting the Kummer identity to the ring class field and descending division to $`L`$ gives (3), since there is no five-torsion in this abelian extension of $`K`$. This common scalar assertion would not follow by comparing three unrelated generators or choosing three independent scales. If a slot were zero, the same conclusion holds by adjoining mixed controls and specializing them away.

## 3. A table of real minima

For $`t=(t_0,t_3,t_7)\in\mathbb F_5^3`$ nonzero, choose any integral lifts and write $`Y(t)=\sum_i t_iY_i`$. Let $`H`$ be the absolute canonical height with the $`x`$-height normalization. Define
```math
D([t])=\min_{\substack{A\in E(L),\ 1\le j\le4\\
       5(\sigma-1)A=j(\sigma-1)Y(t)
                        \text{ for all }\sigma\in\operatorname{Gal}(L/\mathbb Q)}}
                         \big(25H(A)-j^2 H(Y(t))\big).             \tag{4}
```
This uses a single field of degree $`250`$ over $`\mathbb Q`$. Equivalently the height of $`Y(t)`$ can be computed as $`\sum_i t_i^2 H(Y_i)`$, since the $`Y_i`$ lie in pairwise independent fields and have torsion trace. The torsion of the CM trace follows from the constant-term argument of [`mixed-1088.md`](mixed-1088.md) §3. In particular every $`Y(t)`$ is orthogonal to the rational points.

As in the proof of the three separate minima in that note, (4) is the minimum of $`H(X)`$ for rational $`X=5A-jY(t)`$ with reduction lying among the nonzero scalar multiples of
```math
(t_0+a_7t_7)P+(a_3t_3+a_7t_7)Q
                              \pmod{5E(\mathbb Q)}.               \tag{5}
```
If (5) vanishes, the allowed residue is zero. All such $`X`$ occur by (3). This proves that (4) is attained, is independent of the integral representatives and is a function of the projective class, giving 31 entries.

The zeros of (4) are exactly the projective kernel of (5), since the rational torsion order is prime to five. For the present curve the unique zero is
```math
[1:2:4].                          \tag{6}
```
One can verify the prediction (6) independently by point counting at 3 and 7, which gives $`a_3=-2,\ a_7=-4`$. Conversely if the table is supplied, its unique zero $`[t_0:t_3:t_7]`$ with all entries nonzero **recovers**
```math
a_3=t_0/t_3,\qquad a_7=-t_0/t_7
                                                  \quad\bmod5.
```
Thus (6) recovers $`a_3\equiv3,\ a_7\equiv1`$. Rational two-torsion makes the good odd traces even, and the Hasse bounds give the unique integers $`-2,-4`$. The elementary script [`three-tangents.py`](../checks/three-tangents.py) checks the residue calculations and these predicted bits. It does not compute the large CM field.

For the three coordinate vectors $`e_i`$, the same proof as [`mixed-1088.md`](mixed-1088.md) §4 gives
```math
D([e_0])=H(P),\qquad D([e_3])=H(Q),\qquad
           D([e_7])=H(P+Q).
```
Indeed the classes are nonzero, and $`H(xP+yQ)>.35(x^2+y^2)`$ off zero suffices to check the shortest representatives of those three residue lines. Thus with $`d_i=D([e_i])`$,
```math
\operatorname{Reg}_E
                    =d_0d_3-\tfrac14(d_7-d_0-d_3)^2.             \tag{7}
```

## 4. Why two traces suffice for this curve

The rational newspace of weight two, level $`1088`$, and trivial character has dimension 32. Its $`T_3=-2`$ kernel has dimension five. On this kernel
```math
\det(X-T_7)=(X-4)(X-2)^2X(X+4).
```
These exact arithmetic assertions are checked using the PARI/GP modular-forms routines in [`three-tangents.gp`](../checks/three-tangents.gp). The script computes the two Hecke matrices on the full newspace, constructs a rational basis of the first kernel, verifies the restriction identity for $`T_7`$, and checks its characteristic polynomial. In particular the joint eigenspace at $`(-2,-4)`$ is a line. Let $`f_D`$ be its generator normalized to have first Fourier coefficient one, using the traces recovered from (6). Modularity and the conductor computation give $`f_D=f_E`$.

Write $`a_n(D)`$ for its coefficients and $`Q_0=\sqrt{1088}/(2\pi)`$. With $`W(x)=\frac12\int_x^\infty e^{-u}\log^2(u/x)\,du`$, the sign and rank argument of [`real-1088.md`](real-1088.md) gives
```math
\frac{L''(E,1)}2=2\sum_{n\ge1}\frac{a_n(D)}n W(n/Q_0).
                                                                    \tag{8}
```
In particular a single table of real heights suffices for both (7) and (8). No extension of a five-adic scalar to the real numbers occurs. The level and the modularity and newspace computations are necessary context for this particular finite reconstruction.

There is an important limit. Formula (8) uses which entry of (4) vanishes. Formula (7) uses three actual positive lengths. The zero pattern would not change if one multiplied the height pairing by an arbitrary positive scalar, while (7) would change by its square. The canonical height normalization and an additional argument comparing these actual lengths to (8) are therefore essential for an exact regulator formula. The interval calculation in [`real-1088.md`](real-1088.md) bounds the quotient by the full real period times (7), and leaves the exact equality open.
