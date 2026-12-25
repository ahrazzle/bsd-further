# The full relative formula at the first real cubic layer

Proof attempt pending independent review. The cohomology and integral zeta inputs are those of [`three-bound.md`](three-bound.md), [`companion-three.md`](companion-three.md) and [`prime-selmer.md`](prime-selmer.md), with the changes for characters of order three and coefficient primes different from three described below. The two-descent is independent of those comparisons.

Let
```math
E:y^2=x(x-10)(x-17),\qquad F=\mathbb Q(\mu_9)^+.
```
I claim, conditional on the specified inputs,
```math
\boxed{\quad E(F)=E(\mathbb Q),\qquad
      \operatorname{res}:\mathrm{Ш}(E/\mathbb Q)\xrightarrow{\ \sim\ }\mathrm{Ш}(E/F),
      \qquad \mathcal B_F(E)=\mathcal B_{\mathbb Q}(E).\quad}            \tag{1}
```
Both ranks are two over both fields. The map on the primary groups in (1) makes sense without a finiteness assumption. Thus if either field satisfies strong BSD then so does the other. The exact absolute rational leading coefficient is still unknown here.

## 1. A cubic two-descent and an exact period ratio

Use the field and squareclass basis of [`cassels-cyclotomic-cubic.md`](cassels-cyclotomic-cubic.md) §2. This time the two coordinates are $`x,x-10`$. The torsion images used at each finite place are $`(170,-10),(10,-70)`$. The three real conditions say the first coordinate is positive at all embeddings. To supplement the torsion images at 2, use abscissae
```math
-3-t-2t^2,\quad -3-t+2t^2,\quad -2-3t-3t^2,
                \qquad t=2\cos(2\pi/9).
```
At 7 use $`-3-3t+t^2`$. The torsion images suffice elsewhere in the set. The local square tests and ranks in [`cassels-cyclotomic-cubic.py`](../checks/cassels-cyclotomic-cubic.py) give 16 independent constraints on the 20 variables. As two independent points already exist over the rationals, the rank over $`F`$ is two and $`\mathrm{Ш}(E/F)[2^\infty]=0`$. The rational two-primary group also vanishes by odd-degree restriction.

At the two completely split good primes 19 and 73 the orders are 16 and 84. Hence $`E(F)_{\rm tors}=E[2]`$ by reduction. For any point in $`E(F)`$ its Galois differences are torsion because the rank has not increased. Since this torsion is rational these differences define a homomorphism from the group of order three to $`E[2]`$, necessarily zero. Thus all points are rational.

Take the two even primitive characters $`\chi,\bar\chi`$ of conductor nine, with $`\xi=\chi(4)`$ a primitive cube root. In the units of [`cassels-cyclotomic-four.md`](cassels-cyclotomic-four.md) §3 the coefficient vector is $`(4,-8,4)`$. Consequently
```math
\Theta_\chi=\tau(\bar\chi)L(E,\chi,1)/(\Omega_E/2)
        =4(\xi^{-1}-1)^2,\qquad
 \Theta_\chi\Theta_{\bar\chi}=144,\qquad
 \frac{L(E,\chi,1)L(E,\bar\chi,1)}{\Omega_E^2}=4.                    \tag{2}
```
The exact vector uses the real period argument in [`cassels-period-proof.md`](cassels-period-proof.md). Both new values are nonzero. The analytic rank over the rationals was computed in [`cassels-full-analytic.md`](cassels-full-analytic.md). Since the rational point basis persists, the regulator ratio is nine. The differential stays minimal and the period ratio $`\Omega_{E/F}/\Omega_E^3`$ is $`1/9`$ from the discriminant 81. Of $`2,5,7,17`$ only 17 splits, and all places above these primes have local number two. Thus the Tamagawa ratio is four, canceling (2). This proves the real comparison in (1).

## 2. The prime three

The preceding tower argument gives $`\ell_1(E)=0`$ by (7) of [`cassels-cyclotomic-four.md`](cassels-cyclotomic-four.md). Here is the shorter specialization using only (2). Use the same minimal complexes and signed minors, and the plus local points in (2) of that note. For every column $`y`$ of localization the class $`y_0\bmod3`$ is finite by reciprocity with a rational point generating the local Kummer line. Thus
```math
P_1(y;1)=P_0(y)\in3\mathbb Z_3.
```
Its evaluation at $`\xi`$ has valuation at least one in units of $`\xi-1`$. The zeta evaluation has valuation two by (2). The signed minors therefore force the global row to have exactly two columns and $`z\notin(3,X)^2`$ in the complex, since two independent points already exist. As in (7) of [`cassels-cyclotomic.md`](cassels-cyclotomic.md) this gives $`M=[X,0]`$ and $`z=Xw`$. At zero $`\mathrm{Ш}[3^\infty]=0`$.

Now $`P_1(\operatorname{loc} w;1)=0`$ integrally since $`w_0`$ is finite. Its primitive evaluation has valuation one. Hence dividing this polynomial by $`Z-1`$ gives a unit in $`\mathbb Z_3[Z]/\Phi_3(Z)`$. The dual of the local pairing after removing the two rational points is generated there by this quotient, by the augmentation computation in [`cassels-cyclotomic-groups.md`](cassels-cyclotomic-groups.md) §1. Thus the pairing has index one. The finite-coefficient kernel consists exactly of the rational points at every power of three. This proves the assertion for the three-primary parts.

## 3. A correction at coefficient primes away from six

Fix a prime $`p\ge5`$ and either character $`\chi`$ in (2). Let $`\mathcal O`$ be the ring of integers of $`H=\mathbb Q_p(\xi)`$, unramified over $`\mathbb Q_p`$, and let $`\ell`$ and $`v`$ denote length and valuation over $`\mathcal O`$, with $`v(p)=1`$. Use
```math
T=T_pE\otimes\mathcal O(\chi),\qquad
        T^\dagger=T_pE\otimes\mathcal O(\bar\chi),\qquad
        W^\dagger=T^\dagger\otimes_{\mathcal O}(H/\mathcal O).
```
The representations use arithmetic Frobenius for the character. The group $`\mathcal S(\mathbb Q,T^\dagger)`$ below is Kato's discrete group with unramified conditions away from $`p`$ and the image of the rational finite condition at $`p`$. We want
```math
\ell\mathcal S(\mathbb Q,T^\dagger)
                    \le v(\Theta_\chi)=0.                              \tag{3}
```
The order of the character is a unit at $`p`$. Its reduction need not be trivial. In particular the local vanishing used for characters of order $`p`$ in [`prime-selmer.md`](prime-selmer.md) §2 need not hold here. We account for its replacement explicitly.

### 3.1 Integral input

Apply the specialization argument to $`f\otimes\bar\chi`$ of level $`81N,\ N=19040`$. The correspondence of §1 of the prime-Selmer note works with translation denominator nine. Sum over units modulo nine, with source $`X_1(81N)`$, using the marked points of orders 81 and nine. The prescribed Weil pairing determines the complementary nine-torsion point modulo the marked nine-torsion subgroup, as over a prime modulus. The cyclic kernel still contains the latter subgroup because the translation numerator is a unit. The Galois action sends $`u_a`$ to $`u_{a/b}`$ under $`\sigma_b`$. Primitivity gives the same differential factor $`\tau(\chi)`$ by Gauss summation. The local conductor exponent at three is four by twisting an unramified principal series by the primitive character. The nebentypus already generates the required coefficient field. This gives the same simultaneous comparison for $`T`$, its Betti lattice and the differential. The representation has the required large image by [`three-bound.md`](three-bound.md) §1 and passage to commutators, since both auxiliary characters are abelian. In particular both residual twists are absolutely irreducible with no global invariants.

Write $`M^j=H^j(\mathbb Z[1/p],T)`$ using $`j_*`$ away from $`p`$, let $`z`$ be the base zeta class, and put
```math
J_p=H^1(\mathbb Q_p,T)/H^1_f(\mathbb Q_p,T),\quad
 a:M^1\longrightarrow J_p,\qquad t_p=\ell H^0(\mathbb Q_p,W^\dagger).
```
Use the inverse image of the rational finite condition in defining $`J_p`$.

The local degree-two Iwasawa module on the trivial cyclotomic component is finite, which suffices for the height-one argument. Its dual consists of invariants of $`W^\dagger`$ over the local cyclotomic $`\mathbb Z_p`$-extension. Trivialize $`\chi`$ over the unramified extension $`K/\mathbb Q_p`$ cut out by its local restriction, of degree $`f_p=1`$ or 3. Over the composite with the cyclotomic layers the residue field remains $`\mathbb F_{p^{f_p}}`$, and the ramification indices are powers of $`p`$. The formal group has no points of order $`p`$ there. For finite height $`h`$ an order-$`p`$ parameter must have valuation $`1/(p^h-1)`$, by the first segment from $`pT`$ to the first unit term, impossible for such ramification. This covers good reduction and the multiplicative formal group. At the multiplicative primes the geometric component orders are prime to $`p`$ over $`K`$, but may grow after ramification. Here those primes $`5,7,17`$ are **nonsplit** multiplicative and stay nonsplit in these odd-degree local fields. Frobenius acts by inversion on the geometric cyclic component group, so the rational components still have no odd part. Reduction to the fixed finite nonsingular group now bounds the torsion uniformly. This proves the needed finiteness.

Consequently the kernel in Kato 13.4(3) and the entire global degree-two Iwasawa module agree at height one. Under the integral Euler-system and lattice inputs as in the cited §§1–2, specialization gives $`M^1`$ torsion-free of rank one, $`M^2`$ finite and
```math
\ell M^2\le\ell(M^1/\mathcal O z).
```
Indeed both conjugate central values are nonzero by (2), and the proof using the specialization kernel in Kato 14.14–15 is unchanged. The local evaluation below makes $`a`$ injective. Now keep the **last local term** in Kato (14.9.3), p. 240, https://www.numdam.org/article/AST_2004__295__117_0.pdf . Global dual invariants vanish, so the exact sequence is
```math
0\to J_p/aM^1\to\mathcal S(\mathbb Q,T^\dagger)^\vee
                   \to M^2\to H^2(\mathbb Q_p,T)\to0.
```
The right term has length $`t_p`$ by local duality. Hence
```math
\ell\mathcal S(\mathbb Q,T^\dagger)
                 \le\ell(J_p/\mathcal O a(z))-t_p.                     \tag{4}
```

### 3.2 The point lattice, including its torsion

Put $`\lambda=\chi(p)`$, and let $`F_p`$ denote arithmetic Frobenius on the unramified field $`K`$ above. Use $`\mathcal O`$ coefficients and take the $`\lambda`$-eigenspace of $`F_p`$ on points over $`K`$, written $`\mathcal P_\lambda`$ after $`p`$-completion. This is the summand for the **dual** coefficient lattice $`T^\dagger`$. Taking the eigenspace is integral since $`f_p`$ is a unit. Let
```math
U_\lambda=(\mathcal O_K\otimes_{\mathbb Z_p}\mathcal O)^{F_p=\lambda}.
```
It is free of rank one, and trace pairs $`U_\lambda,U_{\lambda^{-1}}`$ perfectly since $`K`$ is unramified and the two projectors are adjoint. This statement also applies when the tensor product has several factors. The formal logarithm identifies the formal subgroup of $`\mathcal P_\lambda`$ with $`pU_\lambda`$.

Write $`m_\lambda`$ for the length of the corresponding nonsingular reduction eigenspace after $`p`$-completion. Reduction is onto by smooth lifting, and the components at $`p`$ over $`K`$ have order prime to $`p`$. Then
```math
m_\lambda=v(p-a_p\lambda+\epsilon_p\lambda^2),\qquad
 \epsilon_p=\begin{cases}1&\text{good},\\0&\text{multiplicative}.\end{cases}           \tag{5}
```
For good ordinary reduction the geometric $`p`$-divisible points have corank one, with Frobenius acting by the unit root $`\alpha`$ of $`T^2-a_p T+p`$. The kernel of $`F_p-\lambda`$ on them is already fixed by $`F_p^{f_p}`$, so its length is $`v(\alpha-\lambda)`$. The other root has positive valuation, giving (5). For supersingular reduction there are no nonzero geometric $`p`$-power points and the right side is zero. At a multiplicative prime neither a torus over the finite residue field nor $`p-a_p\lambda`$ contributes a factor of $`p`$.

The torsion of $`\mathcal P_\lambda`$ has length $`t_p`$ by restriction to $`K`$. Consequently the logarithm lattice of all points modulo torsion contains $`pU_\lambda`$ with index of length **$`m_\lambda-t_p`$**. Indeed the logarithm kills exactly the torsion, which intersects the formal subgroup trivially. Local Kummer theory and duality therefore identify $`J_p`$ with the integral dual of this lattice, using the logarithm and dual exponential. To see the integral assertion directly, the Kummer group from points tensored with $`\mathbb Q_p/\mathbb Z_p`$ is the image of the rational finite condition on the dual side. Taking the annihilator in integral cohomology gives precisely $`H^1_f(\mathbb Q_p,T)`$. Passing to $`K`$, projecting, and using the trace pairing introduces at most the unit $`f_p`$. Thus in the differential coordinate
```math
\exp^*(J_p)=p^{m_\lambda-t_p-1}U_{\lambda^{-1}}\eta .
                                                                         \tag{6}
```

By the comparison in §3.1, Kato 12.5(1) for the trivial cyclotomic character gives, after restriction to $`K`$,
```math
\exp^* a(z)=u\frac{\Theta_\chi}{\tau(\bar\chi)}
                       \frac{p-a_p\lambda+\epsilon_p\lambda^2}{p}\eta
```
for a coefficient unit $`u`$. The omitted Euler factor is essential here. The inverse Gauss sum generates $`U_{\lambda^{-1}}`$. Indeed the Frobenius action on the Gauss sum is by $`\lambda`$, the product with its conjugate is nine, and the corresponding integral vector is a unit in every unramified tensor factor. One can first form it in the full unramified field of ninth roots and then descend by $`F_p^{f_p}`$. The displayed image is nonzero, proving the injectivity used earlier. Comparing with (6) now gives
```math
\ell(J_p/\mathcal O a(z))=v(\Theta_\chi)+t_p.
```
Equation (4) cancels $`t_p`$ exactly. This proves (3) under the integral input.

The reduction correction really occurs. For example at $`p=13669`$, direct counting gives $`a_p=202,\ p\equiv7\bmod9`$, and
$`a_p^2+a_p+1=3p`$. The two local characters take the two nontrivial cube-root values. One has $`\lambda\equiv202\bmod p`$. The order $`p^3+1-(a_p^3-3p a_p)`$ over the cubic residue field has valuation one. This checks a nonzero $`m_\lambda`$, without assuming that its point lifts to torsion.

## 4. Descent and conclusion

For $`p\ge5`$ the three idempotents of $`\operatorname{Gal}(F/\mathbb Q)`$ split integral cohomology after unramified coefficient extension to $`\mathcal O`$. Each nonconstant component of the usual $`p^\infty`$-Selmer group over $`F`$ maps into the corresponding discrete group of (3). This follows by restriction and corestriction with degree invertible at $`p`$. At $`p`$ the rational local finite condition descends by the same projectors. Away from $`p`$, local points tensored with $`\mathbb Q_p/\mathbb Z_p`$ give zero, so these classes are locally zero and descend to locally zero classes, also at the ramified prime three. The trivial component is exactly the base Selmer group. It follows that restriction induces an isomorphism on the $`p`$-primary parts of Sha, using Kummer exactness and faithful flatness of the coefficient extension. Together with §§1–2 this proves the proposed (1).

The calculation (3) uses the upper bound only on new characters of rank zero. No claim about an upper bound on the entire odd part of the base group follows. In particular (1) would still be meaningful if the base had nontrivial or infinite odd-primary Sha.
