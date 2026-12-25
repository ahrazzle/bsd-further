# Four rational formulas at 389 from two class groups of order two

**Research draft, 20 December 2026.** The four rows below are proposed leading-term formulas. The [Python program](../checks/dyadic-base-direct.py) encloses the numerical quantities. An independent [PARI/GP check](../checks/dyadic-base-direct.gp) compares both periods and all four leading terms. The descent at odd primes and the trace argument still need review. The leading coefficient of the rank-two curve itself remains open. The note has no Lean verification or external review.

Let $`E:y^2+y=x^3+x^2-2x`$ and write $`X_b=E^{(b)}`$ for its quadratic twist. Use the normalization of [`dyadic-reflection.md`](dyadic-reflection.md). In particular the diagonal $`H`$ of the absolute height pairing is the full canonical abscissa height. The argument proposes the following table.

| $`b`$ | rational rank and analytic order | $`\Delta_{X_b}(\mathbb Q)`$ | $`\mathrm{Ш}(X_b/\mathbb Q)`$ |
| ---: | ---: | ---: | --- |
| $`2`$ | 1 | 1 | 0 |
| $`-2`$ | 0 | 1 | 0 |
| $`-1`$ | 1 | 1 | 0 |
| $`7`$ | 0 | 4 | $`(\mathbb Z/2)^2`$ |

**Scope.** The argument avoids a low-corank BSD theorem. The first three rows supply all the rational twist formulas used in the dyadic tower. In particular the CM point $`Y_2`$ of [`dyadic-tower.md`](dyadic-tower.md) equals $`\pm P'`$ below. The fourth row has a nontrivial obstruction at two.

We use the rational basis, two-descent, exclusion of prime isogenies and optimal differential multiplier $`\pm1`$ for $`E`$ in [`descent-radii.md`](descent-radii.md) and [`finite-tests.md`](finite-tests.md). Further inputs are modularity and its coprime twist formula, CM reciprocity, the split explicit Gross–Zagier theorem of Cai–Shu–Tian, Kummer theory, Chebotarev, local and global arithmetic duality, and the finite inequalities in §6. We give the two-primary calculation directly over $`\mathbb Q`$, then use the **same map of level 389** at both imaginary quadratic fields to handle the other primes. No higher-layer rank result is needed.

## 1. The rational two-Selmer groups

Keep $`P_1=(0,0),P_2=(1,0)`$ on the original model. Their Kummer classes form a basis of the rational two-Selmer group. The twists have no rational torsion, since a point of prime order would give an invariant line on the original curve. Identify their two-torsion modules by twisting. At a local field let $`L,L_b`$ denote the Kummer images of $`E,X_b`$. As in §1 of [`dyadic-norm-seven.md`](dyadic-norm-seven.md), $`L\cap L_b`$ is the image in $`L`$ of the norms from the quadratic algebra on $`E`$. Both spaces are maximal isotropic for local Tate duality with the Weil pairing. In particular they coincide at split and unramified finite places by the connected reduction of $`E`$.

The real image $`L`$ is a line, detected by the component. The point $`P_1`$ is on the nonidentity component, $`P_2`$ on the identity component. The norm from the complex points is the identity component, so $`L\cap L_b=0`$ there for $`b<0`$. At two the group of the reduction has order five, hence the local image $`L`$ is again a line. More explicitly, in the formal parameter $`t=-x/y`$ the doubling law is $`2t+O(t^3)`$ since $`a_1=0`$. It takes depth one onto depth two by consecutive lifting. Direct addition gives
```math
t(5P_1)=-9462/7003,\qquad t(5P_2)=-45026/184729 .
```
Thus each point has nonzero image in that line.

At two, for $`b=-1`$ the norm is onto by the discriminant-exponent-two calculation of [`dyadic-norm-seven.md`](dyadic-norm-seven.md). For $`b=\pm2`$ it consists exactly of doubles. To see this, it suffices to check the formal points after multiplying by five. A parameter $`u+v\sqrt b`$ of positive valuation has $`u\in2\mathbb Z_2,\ v\in\mathbb Z_2`$, so its trace is divisible by four. The error in the formal norm has degree at least three, and lies in the ground field, so is also divisible by four. This proves the assertion since all doubles are norms. Hence $`L\cap L_b=0`$ at two in these two cases.

For $`b=2,-1,-2`$ the changed places are now, respectively, $`\{2\},\{\infty\},\{2,\infty\}`$. In each case the rational classes of $`P_1,P_2`$ surject onto the sum of the old local lines at the changed places. Pair any twist Selmer class with these two classes and use global reciprocity. The other places contribute zero. At the changed places the class is therefore orthogonal to the full old lines, so lies in them, hence vanishes there. Conversely every old Selmer class vanishing there belongs to the twist Selmer group. The answers are the lines on $`P_1+P_2,P_2`$, and zero, respectively.

In coordinates $`(x,w)=(x,2y+1)`$ on the original curve take
```math
P'=(1/8,3/(8\sqrt2)),\qquad Z=(-13/4,33i/4).
```
They give nonzero points on $`X_2,X_{-1}`$, so the indicated ranks follow with vanishing two-primary Sha. Both points generate their rational groups by the height and small-abscissa argument of §1 of [`dyadic-base.md`](dyadic-base.md). That argument needs only rank one and the duplication polynomials. For $`b=7`$, the root $`t_7=1`$ in (1) of [`dyadic-norm-seven.md`](dyadic-norm-seven.md) gives $`b(7)=-1`$ in the notation of that note. Its §§1–3 give rank zero and the two-primary group in the table. This completes the two-descent independently of the CM points.

## 2. Volumes, signs and two exact central values

Let $`\omega_+,\omega_-`$ be the primitive positive real and imaginary lengths for $`E`$. Its lattice is rectangular by the three distinct real roots, with area integral $`\mathcal A_E=\int|\omega_E\wedge\bar\omega_E|=2\omega_+\omega_-`$. The full real periods of the twists are
```math
\Omega_2=\sqrt2\,\omega_+,\quad
       \Omega_{-2}=\sqrt2\,\omega_-,\quad
       \Omega_{-1}=\omega_-,\quad \Omega_7=\omega_+/\sqrt7.         \tag{1}
```
All finite component numbers are one. For $`b=\pm2`$ use $`v^2=u^3+b u^2-2b^2u+b^3/4`$ with $`u=bx,\ v=b\sqrt b\,w/2`$. Its type at two is $`II`$ by the constant term of valuation one. For $`b=-1,7`$ use
```math
Y^2=X^3+4b X^2-32b^2X+16b^3,\qquad
                  X=4bx,\quad Y=4b\sqrt b\,w .
```
At two the model has type $`II^*`$. In Tate's algorithm the intermediate cubic is $`T^3\bmod2`$ since $`a_2/2,a_4/4,a_6/8`$ are even. The next quadratic is $`T^2+1\bmod2`$. Replacing $`Y`$ by $`Y+4`$ gives $`a_3=8,\ a_4=-32b^2,\ a_6=16(b^3-1)`$, with $`v_2(a_6)=5`$. These are the final $`II^*`$ conditions and show minimality. They work for every $`b\equiv3\bmod4`$. At seven for $`b=7`$ the type is $`I_0^*`$ with irreducible cubic, since $`4x^3+4x^2-8x+1`$ has no root modulo seven. At 389 all four have type $`I_1`$. The differential pullbacks in the two models are $`\omega_E/\sqrt b,\ \omega_E/(2\sqrt b)`$, respectively. Each real curve has two components, giving (1).

Write $`D_b`$ for the fundamental discriminant and $`\chi_b`$ for its character. The conductors are $`389D_b^2`$ and the signs $`\chi_b(-389)`$ by the coprime twist rule and the sign $`+1`$ of $`E`$. Write $`L_b(s)=L(X_b,s)`$. The signs are positive for $`-2,7`$ and negative for $`2,-1`$.

For the two positive signs the Gauss sum of cusp integrals gives
```math
\frac{\sqrt8\,L_{-2}(1)}{\omega_-}\in\mathbb Z,\qquad
            \frac{\sqrt{28}\,L_7(1)}{\omega_+}\in\mathbb Z.
```
Indeed sum the integrals of $`2\pi i f(z)\,dz`$ from infinity to $`j/|D_b|`$ against $`\chi_b(j)`$ for the normalized newform $`f`$ of $`E`$. The sum is $`\tau(\chi_b)L_b(1)`$ by the primitive Gauss identity, for instance by Mellin continuation from the convergent range. All contributing cusps are equivalent to zero at level 389 since the denominators are prime to 389. Their common image cancels because the character is nontrivial. The multiplier has absolute value one, so this gives a period on the appropriate axis. The intervals in §6 isolate $`4,8`$ in that order. Consequently
```math
L_{-2}(1)=\Omega_{-2},\qquad L_7(1)=4\Omega_7.      \tag{2}
```

## 3. Two traces on the original curve

Use the two rows of the following table. In each row $`K`$ is the imaginary quadratic base, $`H`$ its ring class field of conductor four, and $`\chi`$ the nontrivial character of $`H/K`$. The two rational discriminants in the last column induce the same character over $`K`$.

| $`b`$ | $`K`$ | $`H`$ | $`D_b,D_{b'}`$ |
| ---: | --- | --- | --- |
| $`2`$ | $`\mathbb Q(i)`$ | $`K(\sqrt2)`$ | $`8,-8`$ |
| $`-1`$ | $`\mathbb Q(\sqrt{-7})`$ | $`K(i)`$ | $`-4,28`$ |

Both maximal orders have class number one. The ring class group has order two in both rows by the order class number formula, using ramification at two and unit index two in the first, splitting at two and unit index one in the second. The conductor-two groups are trivial. The indicated relative quadratic extension has conductor $`4\mathcal O_K`$ in each row. In the first use the relative discriminant of $`\mathbb Q(\zeta_8)/\mathbb Q(i)`$. In the second use the two split dyadic completions and the conductor of $`\mathbb Q_2(i)`$. Odd rational principal ideals prime to the conductor act trivially by their square norms. This verifies the claimed class fields and primitivity.

Take the optimal map $`\phi:X_0(389)\to E`$ sending infinity to zero. The level splits in both $`K`$, since $`389\equiv1\bmod4`$ and $`389\equiv4\bmod7`$. Contract a fixed prime over 389 into the order and call it $`\mathfrak n`$. Take a CM point $`y`$ on $`E`$ of this orientation and conductor four. In the first row use $`y=Y_2`$ from [`dyadic-tower.md`](dyadic-tower.md). Write $`\sigma`$ for the nontrivial element of $`\operatorname{Gal}(H/K)`$. Put
```math
T_b=y-\sigma y .
```
This is the full character sum up to sign. It gives a rational point on $`X_b`$. Indeed $`\sigma T_b=-T_b`$. Complex conjugation followed by Fricke preserves the orientation and takes the class of a lattice $`\mathfrak a`$ to the class of $`\overline{\mathfrak a}\,\overline{\mathfrak n}^{-1}`$. Thus complex conjugation acts on the projected point by $`-\chi(\mathfrak n)=-\chi_b(389)`$, since inversion fixes this character, the Fricke eigenvalue is $`-1`$, and the cusp correction cancels. These signs are $`+,-`$, respectively. Together with the rotation action they give exactly the two characters of the column $`D_b`$.

Use Cai–Shu–Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Theorem 1.1, https://arxiv.org/pdf/1408.1733v2 and https://doi.org/10.2140/ant.2014.8.2523 . The conductor is prime to the split level, the level is prime to the field discriminant $`D_K`$, and the order has units $`\{\pm1\}`$. In particular $`\mu=0,\ u=1`$ there. The conductor and $`D_K`$ may share the prime two in the first row, as detailed in §5 of [`dyadic-reflection.md`](dyadic-reflection.md). Induction of $`\chi`$ is the sum of the two rational characters in the last column. All finite factors are included. In the conventions of that section, $`8\pi^2(f,f)/\deg\phi=\mathcal A_E`$ and the height relative to $`K`$ is twice $`H`$. This gives
```math
L'_b(1)L_{b'}(1)
                =\frac{4\omega_+\omega_-}{4\sqrt{|D_K|}}\,H(T_b).   \tag{3}
```
Here the left side uses $`L_b(1)=0`$ from its sign. Equations (1)–(3) in both cases give the **same** relation
```math
\frac{L'_b(1)}{\Omega_b H(R_b)}
                   =\frac{H(T_b)}{4H(R_b)}
                   =\frac{k_b^2}{4},\qquad
       R_2=P',\quad R_{-1}=Z,\quad T_b=k_bR_b.                       \tag{4}
```
Section 6 puts both ratios strictly between $`0.99`$ and $`1.01`$, so $`|k_b|=2`$ and both leading quotients equal one. In the first row $`Y_2`$ has trace zero over $`\mathbb Q(i)`$ by the CM argument of §1 of [`dyadic-tower.md`](dyadic-tower.md). Thus $`T_2=2Y_2`$ and $`Y_2=\pm P'`$, as asserted. Only this last identification uses that vanishing trace.

## 4. Descent at every odd prime

Fix either row of §3. Let $`A=X_b`$, $`p`$ be any odd prime and $`V=A[p]`$. We show
```math
\operatorname{Sel}_p(A/K)=\mathbb F_p z_1,       \tag{5}
```
where $`z_1`$ is the Kummer class of $`T_b`$ transported to $`A`$. This class is nonzero by (4), primitivity of $`R_b`$ and restriction-corestriction of degree two. It has positive sign over $`K/\mathbb Q`$. The argument follows the two-prime descent of [`marked-59-descent.md`](marked-59-descent.md) §§2–4 and the twist transport in [`marked-59-genus.md`](marked-59-genus.md) §4. We detail the hypotheses, since the starting conductor here is four and the coefficient prime can ramify in the base.

**Image.** At 389 the Tate parameter of $`E`$ has valuation one. After adjoining $`\mu_p`$ its valuation is still prime to $`p`$, including for $`p=389`$, since then the ramification index is $`p-1`$. The Tate representation supplies a transvection. Absence of a rational invariant line supplies a conjugate with distinct fixed line, so the image contains both elementary subgroups in a suitable basis. This gives $`\operatorname{SL}_2(\mathbb F_p)`$ and the determinant gives $`\operatorname{GL}_2(\mathbb F_p)`$. The latter's commutator is the special linear group, including at three by commuting the elementary matrices with $`\operatorname{diag}(1,-1)`$. The scalar twist disappears on commutators. The image on $`V`$ over $`K`$ therefore contains $`\operatorname{SL}_2(\mathbb F_p)`$, because $`K/\mathbb Q`$ is abelian. We do not require the full general linear group over $`K`$, which would fail for $`p=7,\ K=\mathbb Q(\sqrt{-7})`$. The commutator of the two elementary matrices with off-diagonal entries one has trace three and determinant one, hence no nonzero fixed vector. There is no $`p`$-torsion over any abelian extension of $`K`$. The central scalar $`-1`$ also makes restriction of $`H^1(K,V)`$ to homomorphisms on $`G_{K(V)}`$ injective.

**Class fields and points.** Use auxiliary rational primes $`\ell>3`$ away from $`2\cdot7\cdot389p`$, inert in $`K`$, at which Frobenius on $`V`$ is conjugate to complex conjugation. Thus $`p\mid\ell+1,a_\ell(A),a_\ell(E)`$. For $`m=1`$, a single such prime or a product of two distinct ones, let $`\mathcal H_m`$ denote the ring class field of conductor $`4m`$, so $`\mathcal H_1=H`$. The order at conductor four already has units $`\{\pm1\}`$. The ring class sequence gives
```math
\operatorname{Gal}(\mathcal H_m/H)
            =\prod_{\ell\mid m}\langle\sigma_\ell\rangle,\qquad
                             |\sigma_\ell|=\ell+1 .
```
Each factor is inertia at its own prime. Away from $`2m`$ the extension is unramified over $`H`$. At two the relative inertia has order at most two. Indeed in the class group presentation by local units modulo rational units and the diagonal maximal-order units, the dyadic factors themselves are unchanged. An element in their image mapping to the identity at conductor four must come from the maximal-order units, modulo rational units. Their quotient by $`\{\pm1\}`$ has order at most two. In particular for $`\mathbb Q(i)`$ the diagonal class of $`i`$ must be allowed for when $`m>1`$. The prime of $`K`$ over $`\ell\mid m`$ splits completely in $`\mathcal H_{m'}`$ for $`m'=m/\ell`$, since it is generated by the rational integer $`\ell`$.

Take the CM points $`y_m`$ on $`E`$ for these orders by contracting a compatible lattice and level ideal, starting with $`y_1=y`$ of §3. Let $`\iota:E\to A`$ be the twist isomorphism over $`H`$, and $`Q_m=\iota(y_m)`$. For $`m'=m/\ell`$ the relations are
```math
\operatorname{Tr}_{\mathcal H_m/\mathcal H_{m'}}Q_m
             =a_\ell(E) Q_{m'},\qquad
       \overline Q_m=\chi_b(\ell)\varphi_\ell^A\overline Q_{m'}.    \tag{6}
```
The bar denotes reduction above $`\ell`$, and $`\varphi_\ell^A`$ is the arithmetic Frobenius endomorphism on the reduced curve. Indeed at the lower conductor the $`\ell+1`$ cyclic quotients form the full relative orbit, by inertness and CM reciprocity. The Hecke sum gives the trace. At reduction the CM curve is supersingular after a good-reduction extension. The quotients are the Frobenius quotient with the transported level group. This gives the second relation on $`E`$, as in (6) of [`marked-59-descent.md`](marked-59-descent.md). The extra sign comes from $`\varphi_\ell^A\iota=\chi_b(\ell)\iota\varphi_\ell^E`$. It is the same at every conjugate place.

**Derivatives.** Put
```math
D_\ell=\sum_{j=0}^\ell j\sigma_\ell^j,\quad
 D(m)=\prod_{\ell\mid m}D_\ell,\qquad Z_m=D(m)Q_m .
```
By (6),
```math
(\sigma_\ell-1)Z_m
          =(\ell+1)D(m')Q_m-a_\ell(E)Z_{m'}\in pA(\mathcal H_m).
```
For $`g\in G_H`$ define $`t_g\in A(\mathcal H_m)`$ uniquely by $`pt_g=(g-1)Z_m`$. For $`pU=Z_m`$, let $`v_m\in H^1(H,V)`$ be represented by $`gU-U-t_g`$, and set $`z_m=\operatorname{Cor}_{H/K}v_m`$. At $`m=1`$ this recovers the class of (5), since $`\operatorname{Tr}_{H/K}\iota(y)=\iota(y-\sigma y)`$.

Away from $`m`$, $`v_m`$ is locally Kummer. Its torsor class dies over $`\mathcal H_m`$. Locally away from $`m`$ it already dies over the maximal unramified subextension there by restriction-corestriction, since the remaining degree divides two and $`p`$ is odd. Furthermore **over $`H`$** the curve $`A`$ is isomorphic to $`E`$, with connected reduction everywhere since 389 is unramified in $`H`$. The unramified first cohomology vanishes by Lang's theorem on the connected reduction and normal bases on the formal quotients followed by completeness. This applies at $`p`$ as well. Corestriction preserves the Kummer condition.

At $`\lambda\mid\ell\mid m`$ in $`K`$, let $`g`$ be a tame inertia generator on the indicated cyclic factor, mapping to $`\sigma_\ell`$. The residual module is trivial locally, since Frobenius over $`K`$ is the square of the indicated involution. Evaluate finite classes at arithmetic Frobenius $`\mathrm{Fr}_\lambda`$. Then
```math
z_m(g)=-\chi_b(\ell)\ell\,(\varphi_\ell^A)^{-1}
                               z_{m'}(\mathrm{Fr}_\lambda).         \tag{7}
```
Indeed before corestriction, at each of the two places of $`H`$ the singular coordinate is the reduction of $`-t_g`$. This is
```math
\chi_b(\ell)
    \left(\frac{a_\ell(A)}p-\frac{\ell+1}p\,\varphi_\ell^A\right)
                                      \overline Z_{m'} .
```
The coefficients are integral before reduction. Substitute a $`p`$-division point of $`Z_{m'}`$ and use the Frobenius polynomial in the form
```math
a_\ell(A)-(\ell+1)\varphi
                      =-\ell\varphi^{-1}(\varphi^2-1)
```
on geometric points. The lower field splits locally, so the last difference on the division point gives the lower finite coordinate. In corestriction both places have completion $`K_\lambda`$, with the same generator by abelianity and the same rational Frobenius operator. Adding proves (7). In particular one need not divide an auxiliary prime's relative degree by an assumed exact power of $`p`$.

## 5. The two signs in (5)

Here are the final steps to make explicit the strength needed from (7). The involution of $`K/\mathbb Q`$ acts by $`\varphi_\ell^A`$ on the finite coordinates and by $`\ell^{-1}\varphi_\ell^A=-\varphi_\ell^A`$ on singular coordinates, by its action on tame inertia. Each sign occurs once in each. Thus (7) interchanges signs, and the singular line of a given sign pairs perfectly with the finite line of the same sign by local Tate duality. The other sign pairs to zero.

For independent global eigenclasses on $`V`$, of signs $`\epsilon_j`$, the restricted homomorphisms $`u_j`$ on $`G_{K(V)}`$ are independent by the image argument. Their joint image is the full direct sum of copies of $`V`$ by simplicity, the scalar endomorphism ring and semisimplicity of that direct sum. For complex conjugation $`c`$ and $`h\in G_{K(V)}`$,
```math
u_j((hc)^2)=(1+\epsilon_j c)u_j(h).
```
The common kernel is normal over $`\mathbb Q`$. Chebotarev applied to $`hc`$ in the resulting finite quotient gives auxiliary primes with any prescribed zero or nonzero evaluations of these classes, since each indicated projection has rank one. Changing the choice of place preserves vanishing. This also works for classes ramified at earlier auxiliary primes by avoiding those primes.

If a nonzero negative Selmer class $`u`$ exists, take $`\ell`$ detecting both $`u,z_1`$. The class $`z_\ell`$ has a nonzero negative singular coordinate, giving a nonzero local pairing with $`u`$. Elsewhere both classes are Kummer. This contradicts reciprocity. If a positive class $`u`$ is independent of $`z_1`$, take $`\ell_1`$ detecting $`z_1`$ and killing $`u`$ locally. The negative projection of $`z_{\ell_1}`$ is nonzero by (7). Take $`\ell_2`$ detecting this projection and $`u`$. The positive singular projection of $`z_{\ell_1\ell_2}`$ at $`\ell_2`$ is nonzero. Pairing with $`u`$ gives the same contradiction since the localization of $`u`$ at $`\ell_1`$ is zero. This proves (5).

The Kummer sequence gives $`\mathrm{Ш}(A/K)[p]=0`$. Both rational twists in the same row of §3 are isomorphic over $`K`$. Degree-two restriction-corestriction proves vanishing of the odd-primary Sha groups for **all four twists**, including at the primes of the base discriminants. Together with §§1–3 this proves the table.

## 6. Finite inequalities

The companion [`dyadic-base-direct.py`](../checks/dyadic-base-direct.py) needs only the Python standard library. It encloses the following values strictly.

| quantity | lower bound | upper bound |
| --- | ---: | ---: |
| $`\omega_+`$ | 2.490 | 2.491 |
| $`\omega_-`$ | 1.971 | 1.972 |
| $`H(P')`$ | 2.342 | 2.344 |
| $`H(Z)`$ | 2.706 | 2.708 |
| $`L_{-2}(1)`$ | 2.788 | 2.789 |
| $`L_7(1)`$ | 3.764 | 3.765 |
| $`L'_2(1)`$ | 8.250 | 8.251 |
| $`L'_{-1}(1)`$ | 5.337 | 5.338 |

All endpoints use integer multiples of $`1/S`$, $`S=2^{128}`$, with products, quotients and square roots rounded outward. For $`\pi`$ use the two alternating inverse tangent series in Machin's formula. For the three roots $`e_1>e_2>e_3`$ of $`4x^3+4x^2-8x+1`$ use bisection. The two period lengths are $`\pi`$ divided by the arithmetic-geometric means of
```math
(\sqrt{e_1-e_3},\sqrt{e_1-e_2}),\qquad
       (\sqrt{e_1-e_3},\sqrt{e_2-e_3}),
```
respectively, by the two real integrals in §2 of [`dyadic-base.md`](dyadic-base.md). After seven iterations the geometric and arithmetic entries bound the mean. For each height apply the coprime integer duplication there five times. If $`M`$ is the larger absolute value of the last numerator and denominator, use
```math
4^{-5}\log M\ \le H\le\
                    4^{-5}(\log M+\tfrac13\log17).
```

The coefficients $`a_n`$ of $`E`$ through 2200 use point counts at primes, with $`a_2=-2,\ a_{389}=1`$, and the Euler recursion. The twisted coefficients are $`a_n\chi_b(n)`$. Put $`z=2\pi/(|D_b|\sqrt{389})`$. Splitting the completed Mellin integral at the symmetry point gives
```math
2\sum_{n\ge1}\frac{a_n\chi_b(n)}n\,W(nz),\qquad
    W(t)=e^{-t}\ \text{for the values},\qquad
    W(t)=\int_t^\infty e^{-x}\frac{dx}{x}\ \text{for the derivatives}.
```
For the latter integrate the logarithmic kernel by parts. The program checks $`0.011<z<0.080`$. It encloses $`q=e^{-z}`$ by degree 32 Taylor with the alternating remainder. For the central values stop at argument 24. For the derivatives stop at 16, enclosing each integral by
```math
\log(16/t)+\sum_{j=1}^{128}
                       \frac{(-16)^j-(-t)^j}{j!\,j}
                     +[0,10^{-8}]+[-1/S,1/S].
```
Indeed $`E_1(16)\le e^{-16}/16<10^{-8}`$ by the positive exponential series. Each integrated series has alternating tail in $`[-1/S,0]`$ by its first omitted term. For all logarithms remove powers of two, then use the 48-term odd series in $`v=(x-1)/(x+1)`$ for $`1\le x\le2`$, with tail at most $`3/(97\cdot3^{97})<1/S`$.

The cutoff $`n_0`$ uses the **upper** endpoint of $`z`$. Since $`|a_n|\le d(n)\sqrt n\le2n`$, the tail in the central value is bounded by $`4q^{n_0+1}/(1-q)`$. For the derivative divide this bound by $`(n_0+1)z`$. The script carries these errors into (2) and (4) before comparing with the discrete possibilities. The intervals only isolate the integer multiples. The exact assertions use the period lattice and (3).

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
