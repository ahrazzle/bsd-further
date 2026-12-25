# An odd-prime upper bound for all three twists at conductor 19040

This proof attempt uses Kato's cyclotomic Euler system and the integral-period argument in [`cassels-period-proof.md`](cassels-period-proof.md). It does not use the October rank-zero formula, an absolute class group computation or the conjecture on the original curve. The input at three from [`cassels-three.md`](cassels-three.md) is a lower bound. The purpose here is to prove the matching upper bound, including at the supersingular prime and all primes of bad reduction. The lattice comparisons and application of the Euler system need independent review.

Write
```math
E:y^2=x(x-10)(x-17),\qquad A=E_D:y^2=x(x-10D)(x-17D).
```
For any nonzero squarefree integer $`D`$ prime to $`19040`$, the bound proposed here is
```math
L(A,1)\ne0\quad\Longrightarrow\quad
   \operatorname{length}_{\mathbb Z_p}\mathrm{Ш}(A/\mathbb Q)[p^\infty]
         \le v_p\!\left(\frac{L(A,1)}{\Omega_A}\right)
             \qquad(p\text{ odd}).                                      \tag{1}
```
The period is the full integral of the absolute minimal differential on the real locus. The central quotient in (1) is rational by modularity and the torsion of cusp differences.

For the three particular $`D`$'s in the table the resulting groups on the rational twists and the additional groups over the quadratic fields are as follows. Put $`K=\mathbb Q(\sqrt D)`$. Write $`C_n=\mathbb Z/n\mathbb Z`$.

| $`D`$ | $`L(A,1)/\Omega_A`$ | $`\mathrm{Ш}(A/\mathbb Q)`$ | Additional group $`H_D`$ |
|---:|---:|---|---|
| 4822161 | 1024 | $`C_2^2`$ | $`C_4^2`$ |
| 86367369 | 16384 | $`C_2^2`$ | $`C_2^4\oplus C_4^2`$ |
| 15121 | 576 | $`C_2^4\oplus C_3^2`$ | $`C_3^2`$ |

Here the assertion on the quadratic fields is an isomorphism of abelian groups
```math
\mathrm{Ш}(E/K)\simeq \mathrm{Ш}(E/\mathbb Q)\oplus H_D.                 \tag{2}
```
Only the two-primary calculation on the base curve is used. In particular (2) makes sense without assuming finiteness of the odd part on the base. With $`B`$ the normalized analytic coefficient in [`cassels-full-analytic.md`](cassels-full-analytic.md), one obtains
```math
B_K=(\#H_D) B_{\mathbb Q}.
```
Thus the same uncomputed absolute factor remains on both sides in rank two.

## 1. Two local and global hypotheses

Fix any odd $`p`$. We first check
```math
A(\mathbb Q_p)[p]=0,\qquad
 \rho_{A,p}\bigl(G_{\mathbb Q(\mu_{p^\infty})}\bigr)
                         \supseteq {\rm SL}_2(\mathbb Z_p)               \tag{3}
```
on the Tate module.

At a good prime the reduction has all four points of order dividing two. If its order were divisible by $`p`$ it would be at least $`4p`$, contrary to $`(\sqrt p+1)^2<4p`$. The formal group over $`p\mathbb Z_p`$ has no torsion by its logarithm. At $`5,7,17`$ reduction is multiplicative of type $`I_2`$, since the discriminant has valuation two and the reduced cubic has precisely one double root. Neither the component group nor the torus order $`p\pm1`$ contributes $`p`$-torsion.

At $`p\mid D`$ identify $`A`$ with $`E`$ over the ramified extension $`M=\mathbb Q_p(\sqrt D)`$. A rational $`p`$-torsion point gives an anti-invariant point on the good curve $`E/M`$. Its reduction equals its negative because the residue action is trivial. Hence it is in the formal group. If $`p\ge5`$ the logarithm is injective there since every parameter in the maximal ideal has valuation at least $`1/2>1/(p-1)`$. At $`p=3`$ we have $`a_3(E)=0`$, so on the special fiber Frobenius squared is $`[-3]`$. In the parameter $`-x/y`$ this gives $`[3](t)\equiv-t^9\bmod3`$. If $`v_3(t)\ge1/2`$ and $`t\ne0`$, the term $`3t`$ in $`[3](t)`$ has strictly smaller valuation than every higher term. This deals also with the two twists divisible by three.

For the second assertion first work with $`E`$. A line in $`E[p]`$ would give a rational cyclic isogeny. Using Mazur's prime-degree list, the following tests exclude every odd possibility. For each row $`a_q^2-4q`$ is a nonsquare modulo each listed degree, and $`q`$ is good and different from those degrees.

| $`q`$ | $`a_q`$ | Excluded primes |
|---:|---:|---|
| 3 | 0 | 5, 11, 17 |
| 11 | −4 | 3, 13, 19 |
| 19 | 4 | 7, 37, 43, 67, 163 |

Irreducibility is unchanged by quadratic twist. Take a prime in $`5,7,17`$ different from $`p`$. Over the unramified splitting field, Tate uniformization gives the full upper unipotent subgroup on inertia in a suitable basis. Indeed the Tate parameter has valuation two, a $`p`$-adic unit, and the unramified twist does not change inertia. The same holds on $`A`$. A conjugate of the fixed primitive vector has independent reduction by irreducibility. Taking these two vectors as a basis, the two inertia subgroups are all upper and all lower elementary matrices over $`\mathbb Z_p`$. They generate $`{\rm SL}_2(\mathbb Z_p)`$ by elimination. All have determinant one, which by the Weil pairing puts the corresponding Galois elements in the cyclotomic kernel. This proves (3) also for $`p=3`$, with no lifting assertion from a residual image.

## 2. Which integral bound is needed

Use [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295 (2004), 117–290](https://www.numdam.org/article/AST_2004__295__117_0.pdf). Page numbers below refer to the printed article. Use the rational newform of $`A`$, of weight two. Set
```math
T=T_pA,\quad V=T\otimes\mathbb Q_p,\quad W=A[p^\infty],\quad
 M^i=H^i(\mathbb Z[1/p],T)
```
with the $`j_*`$ convention of Kato §§8.2 and 12.2 away from $`p`$. Use $`T(-1)`$ as the lattice of the untwisted modular representation and the Weil pairing $`T^*(1)\simeq T`$.

Here is the specialization that will be used. In the Betti realization of $`T(-1)`$ take a rational vector $`\gamma`$ giving an integral basis of the plus line at $`p`$. Let $`z`$ be the specialization at $`\mathbb Q`$ of Kato's $`z_\gamma^{(p)}`$ after the twist by one of Theorem 12.5(1). Then
```math
\operatorname{length}_{\mathbb Z_p} M^2
                  \le \operatorname{length}_{\mathbb Z_p}
                           (M^1/\mathbb Z_p z).                         \tag{4}
```
We explain the specialization, since the displayed statement of Theorem 14.5(3) on p. 236 assumes potentially good reduction in weight two. Its cross-reference to the large-image condition in 12.5(4) is to be read as (12.5.2) on p. 222. The argument below uses Theorem 13.4(3) on p. 226 for the **integral** length inequality, including the prime above $`p`$. This also avoids relying on the rational coefficient notation in the last display of 12.5(4).

Let $`\Delta`$ be the torsion subgroup of $`\operatorname{Gal}(\mathbb Q(\mu_{p^\infty})/\mathbb Q)`$. Twist to $`T`$ and then take the trivial $`\Delta`$-component. Denote the resulting Iwasawa ring by $`\Lambda=\mathbb Z_p[[X]]`$, where $`X`$ is a topological generator minus one. Use $`U,Y`$ for the degree-one and degree-two global Iwasawa modules in this component. Use $`Z\subset U`$ for the projected zeta module. By Theorems 12.4, 12.5(1),(2),(4) and (3) above, $`U`$ is free of rank one, $`Y`$ and $`U/Z`$ are torsion and $`Z`$ is integral. Its generator is the projected twisted $`z_\gamma^{(p)}`$. Indeed complex conjugation acts on the untwisted class by the **negative** of its action on the input, by 12.5(1). Twisting by one reverses that sign. Hence after projection the minus input vanishes, and the plus input is rank one over $`\mathbb Z_p`$.

For each height-one $`\mathfrak q\subset\Lambda`$ we claim
```math
\operatorname{length}_{\Lambda_{\mathfrak q}}Y_{\mathfrak q}
        \le \operatorname{length}_{\Lambda_{\mathfrak q}}(U/Z)_{\mathfrak q}.
                                                                          \tag{5}
```
Two details are important.

* Theorem 13.4 bounds the kernel of localization to local degree two. In this component the local target is **zero**. By local duality and the inverse limit in §12.2 its dual is $`W(\mathbb Q_p(\mu_{p^\infty})^\Delta)`$, where the notation denotes invariants over the indicated field. This is a pro-$`p`$ extension of $`\mathbb Q_p`$. Any nontrivial invariant torsion group would give a nonzero subspace of $`A[p]`$ on which a finite $`p`$-group acts. Such a subspace has a nonzero fixed vector. This contradicts (3). Thus even at multiplicative reduction there is no lost height-one factor on the component used here.
* To pass from the Euler systems in §13.3 to the projected generator, work first in the untwisted representation. By residual irreducibility all stable lattices are homothetic, as in §13.14. For Kato's modular lattice the systems in Theorem 12.6 generate a submodule with finite quotient in the zeta module. This gives equality at height one. The other conditions of Theorem 13.4 are given in §§13.3–13.7, with the required free rank-one cokernel supplied by the unipotent with upper right entry one in (3). To apply the theorem to a single system at a chosen prime, take one achieving the minimal local order among these generators. Add an integral linear combination of finitely many others to make it nonzero in every height-zero component. To do this, first choose the combination nonzero on each missing component by avoiding finitely many proper linear subspaces. Multiply it by an integer power of $`p`$ if necessary and by a nonzero divisor in the chosen height-one prime. The latter can be taken in the group ring, using a distinguished polynomial or $`p`$ in the chosen component and one elsewhere. Avoid the finitely many integer multipliers which cancel an already nonzero component. These operations on systems are allowed by the norm relations, after taking the union of the finite exceptional sets. They preserve the minimal local order. Since the global degree-one module is free, the ideal of evaluations in Theorem 13.4 is just the ideal of the coordinate in a basis. This gives (5) after the cyclotomic twist and projection. The local kernel and its ambient module are both transported by the twist.

For completeness, $`M^1`$ is torsion-free by $`W(\mathbb Q)=0`$, and the nonzero central value gives rank one and finite $`M^2`$ by Theorem 14.5(1). The specialization of $`z_\gamma^{(p)}`$ is nonzero by Theorem 12.5(1), or 14.5(2). As in (14.14.1)–(14.14.2) we have
```math
0\longrightarrow U/XU\longrightarrow M^1\longrightarrow Y[X]\longrightarrow0,
 \qquad Y/XY\simeq M^2.
```
In particular $`Y_{(X)}=(U/Z)_{(X)}=0`$. Apply the specialization length formula of Lemma 14.15 to (5). For each torsion module $`B`$ involved the relevant difference is
```math
\ell_{\mathbb Z_p}(B/XB)-\ell_{\mathbb Z_p}(B[X])
   =\sum_{\mathfrak q\ne(X)}
       \ell_{\Lambda_{\mathfrak q}}(B_{\mathfrak q})
       \ell_{\mathbb Z_p}(\Lambda/(\mathfrak q,X)),
```
summing over height-one primes. For $`B=U/Z`$ the $`X`$-kernel vanishes because this module is a quotient by a single element prime to the factor $`X`$. For $`B=Y`$ the kernel length goes to the right side and gives precisely the extra index of $`U/XU`$ in $`M^1`$. This proves (4).

## 3. The local index

Let
```math
J_p=H^1(\mathbb Q_p,T)/H_f^1(\mathbb Q_p,T),\quad
 a:M^1\longrightarrow J_p
```
be localization modulo the inverse image of the finite rational condition. The following length bound follows from (14.9.3) on p. 240 of Kato:
```math
\ell_{\mathbb Z_p}\mathrm{Ш}(A/\mathbb Q)[p^\infty]
                       \le \ell_{\mathbb Z_p}(J_p/\mathbb Z_p\,a(z)).
                                                                          \tag{6}
```
Indeed the group $`\mathcal S(\mathbb Q,T)`$ of §14.8 contains the usual $`p^\infty`$-Selmer group, by unramifiedness of Kummer classes away from $`p`$ with divisible coefficients and the Bloch–Kato finite condition at $`p`$. That Selmer group surjects onto the indicated part of Sha. The dual of $`\mathcal S`$ fits between the cokernel of $`a`$ and $`M^2`$ in (14.9.3). The map $`a`$ is injective because $`a(z)`$ is nonzero by reciprocity and $`M^1`$ is torsion-free of rank one. Thus (4) gives (6), with no need to identify the possible excess local conditions away from $`p`$.

Write $`\eta`$ for the minimal differential, and
```math
m_p=\#\widetilde A_{\rm ns}(\mathbb F_p)
   =\begin{cases}
          p+1-a_p &\text{good},\\
          p-a_p &\text{multiplicative},\\
          p &\text{additive}.
     \end{cases}
```
Here $`p\nmid c_p`$. This follows from good reduction, type $`I_2`$, or the ramified twist of a good curve at an odd prime. In the last case the geometric component group has order four. One direct check uses that the reduction is additive and all four two-torsion points are rational, hence distinct in the component group. Additive geometric component groups have order at most four. The model at such an odd prime has discriminant valuation six.

Let $`\log_\eta`$ denote the elliptic logarithm determined by $`\eta`$. The kernel of reduction has logarithm $`p\mathbb Z_p`$ since $`p`$ is odd. Passing to all points gives
```math
\log_\eta(A(\mathbb Q_p)^{\wedge}_p)=(p/m_p)\mathbb Z_p .
```
Indeed the index in the pro-$`p`$ completion is the $`p`$-part of $`c_p m_p`$ since (3) excludes $`p`$-torsion. Local Tate duality identifies $`J_p`$ with the integral dual of this point lattice. More explicitly the point group tensored with $`\mathbb Q_p/\mathbb Z_p`$ embeds by Kummer theory. Its annihilator is the inverse image of the rational finite condition. Taking its dual is exact and gives $`J_p`$. By the Bloch–Kato comparison for abelian varieties the logarithm is dual to the dual exponential under these identifications, with the principal polarization used for $`V`$. Therefore
```math
\exp^* J_p=(m_p/p)\mathbb Z_p\,\eta.             \tag{7}
```

To see the normalization of $`a(z)`$, identify the rational realizations of the modular form with those of $`A`$ by the same modular parametrization in Betti, étale and de Rham cohomology. More precisely, pull back from $`H^1(A)`$ and project onto the newform quotient of $`H^1(Y_1(N_A))`$. In weight two this is an isomorphism over the rational coefficient field by modularity and multiplicity one. Use the **image of the elliptic lattice** in this quotient and take $`\gamma`$ from its Betti lattice as in §2. The comparison makes sense even when the elliptic lattice differs from the original modular lattice. Both are homothetic locally by (3), and the zeta map is linear. Kato's §§4.10, 6.3 and 9.2–9.4 use integration of the same algebraic differential and the de Rham comparison. Thus a scalar on the pullback of $`\eta`$ occurs on both sides of the period comparison. No assertion about the Manin constant of the twist is needed.

The plus projection of the Betti period of $`\eta`$ is $`\pm(\Omega_A/2)\gamma`$, choosing the integral generator of the plus line. Indeed all three roots are real, so the lattice is rectangular and integration on a primitive real cycle gives the period of the identity component. The factor two is a unit throughout this argument. Now use Theorem 12.5(1) on p. 221 with $`k=2,r=1,n=0`$ and the trivial character. The complex power is zero and the sign is plus. The omitted Euler factor at $`p`$ gives $`L_{\{p\}}(A,1)=(m_p/p)L(A,1)`$. Consequently
```math
\exp^* a(z)\ \in\
      \mathbb Z_p^\times \cdot\frac{m_p}{p}
                   \frac{L(A,1)}{\Omega_A}\,\eta .
```
This contains the full factor $`4/3`$ when $`p=3`$ and $`D=15121`$. Equation (7) cancels it. Equations (6)–(7) prove (1).

## 4. Applying the bound

For all three positive $`D`$ in the table the twist is locally unchanged at $`2,5,7,17`$, and one has $`\Omega_A=\Omega_E/\sqrt D`$. The models are minimal since at every bad prime the discriminant valuation is at most six. The finite product is $`16\cdot4^{\omega(D)}`$, with $`\omega(D)`$ the number of prime factors. The torsion order is four by the rational two-torsion, (3) and the absence of a rational cyclic four-isogeny on $`E`$, which is unchanged by twist. For the last fact see [`cassels-period-proof.md`](cassels-period-proof.md) §4.

The three central values come from the period argument there and the paths in [`cassels-period-field.md`](cassels-period-field.md) and [`cassels-odd.md`](cassels-odd.md). The two-primary calculations are in [`cassels-full-pair.md`](cassels-full-pair.md), [`cassels-period-field.md`](cassels-period-field.md) and [`cassels-odd.md`](cassels-odd.md). The first two values are powers of two. For the third the odd part is nine, attained by the two independent classes at three. This proves the twist column and gives the exact rank-zero formula on each twist:
```math
\#\mathrm{Ш}(A/\mathbb Q)=
          \frac{L(A,1)}{\Omega_A}\,
          \frac{16}{16\cdot 4^{\omega(D)}}=4,\ 4,\ 144
```
in table order. These conclusions use the bounds for all odd primes, without a separate hypothesis that the full odd group is finite.

At every odd prime restriction and the sum of the two twist maps give the direct sum of the two rational groups on passing to $`K`$, since the two compositions with the dual maps are multiplication by two. At two the base group vanishes and the field groups have been computed separately. This proves (2). For $`D=15121`$ it also supplies the hypothesis $`\dim_{\mathbb F_3}\mathrm{Ш}(A)[3]=2`$ of [`cassels-incidence.md`](cassels-incidence.md) §3, independently of bounds on either octic class group.

The elementary finite data can be checked by running [`python3 -B three-bound-check.py`](../checks/three-bound-check.py). Pass the output file of the period path program as an optional argument to check the three inputs against it. The script checks finite residue and factor calculations. It cannot certify the cohomological comparisons, the period proof or the descent arguments.

## 5. The unramified quadratic step above a field of rank four

Use the letters of [`cassels-four.md`](cassels-four.md) for this section. In particular
```math
D=15121,\quad A=E_D,\quad B=E_{-3D},\quad C=E_{-3},\quad
 K=\mathbb Q(\sqrt{-3D}),\qquad L=K(\sqrt D).
```
The extension $`L/K`$ is unramified. The bound (1) applies to the negative twist $`C`$, too. In fact the computation of the path to $`1/3`$ in [`companion-three.md`](companion-three.md) §5 gives $`\operatorname{Im}F_E(1/3)=4\omega_E^-`$ under the imaginary period argument. Thus
```math
\sqrt 3 L(C,1)=2\operatorname{Im}F_E(1/3)=8\omega_E^-,
                  \qquad L(C,1)/\Omega_C=4.
```
This also follows by the real bounds in the rank-four note. By (1) the odd part of $`\mathrm{Ш}(C)`$ vanishes. Its two-primary part is zero by the two-descent there.

Splitting the odd parts by the rational sum isogenies, and using the two-primary groups in (1) of the rank-four note, gives
```math
\begin{aligned}
 \mathrm{Ш}(A/K)&\simeq C_4^4\oplus C_3^2,\\
 \mathrm{Ш}(E/K)&\simeq \mathrm{Ш}(E/\mathbb Q)\oplus\mathrm{Ш}(B/\mathbb Q),\\
 \mathrm{Ш}(E/L)&\simeq \mathrm{Ш}(E/K)\oplus C_2^4\oplus C_3^2 .
 \end{aligned}
```
Thus the order on the rank-zero curve $`A/K`$ is $`4^4\cdot9=2304`$, equal to the normalized analytic coefficient. The additional group for $`E/L`$ has order $`2^4\cdot9=144`$, equal to the ratio of the normalized coefficients of rank four. Both statements still require the proofs and calculations identified above. Neither determines the absolute coefficient of rank four. The vanishing on $`B`$ at three from the separate conductor-27 argument would identify the remaining unknown factors in the rank-four formula as being supported at primes at least five on the arithmetic side.
