# Cyclotomic transfer at 11 for ramified characters

This note gives a proposed comparison for the two kinds of primes in [`tame-alternating.md`](tame-alternating.md). It uses an ordinary local pairing with Kato classes and a rank-zero twist to normalize that pairing. We state the inputs explicitly since the integral comparison, the ordinary Selmer complex and their changes of coefficients need independent review.

Take $`a\ge1`$ and set
```math
E:y^2=x(x-10)(x-17),\qquad N=19040,\quad p=11,\quad
  T=T_pE,\quad V=E[p],\quad O=\mathbb Z_p[\zeta_{p^a}],\quad\pi=\zeta_{p^a}-1.
```
Let $`M`$ be squarefree supported at good primes $`q\ne p`$ with $`q\equiv1\bmod p`$. Take a primitive character of order $`p^a`$ denoted by $`\chi`$ of conductor $`M`$, and put $`\lambda=\chi(p)`$ with no restriction on this value. We also allow $`M=1,\chi=1`$ for the power-series comparison. Write $`M_u`$ for the product of primes of $`M`$ with $`a_q\equiv2\bmod p`$. Put
```math
\Theta_\chi=\tau(\bar\chi)L(E,\chi,1)/\omega_E,\qquad
          d=\#\{q:q\mid M\},
```
where $`\omega_E`$ is the connected real period. The primitive value includes the Euler factor at $`p`$. All $`p`$-power roots of unity used together are chosen compatibly.

**Claim.** The ideal comparison (12) holds for all these characters. For the following valuation statement assume additionally that all primes of $`M`$ have **nonidentity unipotent** Frobenius on $`V`$, so $`M_u=M`$. Assume also that the local tame character at every $`q\mid M`$ has order $`p^a`$. Then the valuation $`v_\pi(\Theta_\chi)`$, with $`v_\pi(\pi)=1`$, is at least $`d`$. Equality is equivalent to vanishing of the residual Selmer group with the transverse lines at all $`q\mid M`$ specified in §6. This includes an exact nonvanishing criterion even when $`d\ge p`$.

In particular for $`a=1`$ take $`M`$ from the two detecting primes and $`k`$ further primes in [`tame-alternating.md`](tame-alternating.md), with invertible alternating matrix. Then
```math
v_\pi(\Theta_\chi)=2+k.                       \tag{1}
```
Writing $`F`$ for the degree-11 field of $`\chi`$, the ranks over $`F`$ remain two, using the rational analytic rank input for the analytic assertion. With the normalization of [`tame-towers.md`](tame-towers.md) this gives
```math
v_{11}(\mathcal B_F/\mathcal B_{\mathbb Q})
                 =k=v_{11}\#\mathrm{Ш}(E/F)[11^\infty].
```
The statement is relative. It gives neither the real base coefficient nor the actual residue of $`\Theta_\chi/\pi^d`$.

### Inputs

* Use the integral real period table of [`cassels-period-proof.md`](cassels-period-proof.md), the rational point and local reduction calculations of [`cassels-full-two.md`](cassels-full-two.md) and [`cassels-full-analytic.md`](cassels-full-analytic.md), and full image as in [`three-bound.md`](three-bound.md). In particular the base has two independent rational point classes at 11 and no residual torsion. For the application of the alternating matrix use the base primary Sha vanishing as in [`prime-selmer.md`](prime-selmer.md) at 11.
* Use Kato, *p-adic Hodge theory and values of zeta functions of modular forms* (2004), https://www.numdam.org/article/AST_2004__295__117_0.pdf, §§12–14. In particular we use 12.2, 12.4, 12.5(1),(4), with the integral elliptic lattice and period comparison of [`prime-selmer.md`](prime-selmer.md) §§1–2 and the primitive composite-conductor extension of [`prime-selmer-local.md`](prime-selmer-local.md) §1. We use the same assertions for the elliptic newform of $`A=E^{793}`$ with the calibration character of §3. Both curves have full image at 11, since the quadratic twist preserves the commutator subgroup and determinant. Both have good ordinary reduction at 11 and trace $`-4`$. The character twists used for Kato have trace $`-4\bar\lambda`$ at 11. Thus there is no potentially multiplicative exception in 12.5(4). Over the cyclotomic extension the commutators supply the required $`\mathrm{SL}_2`$. Here a character of smaller order uses extension of scalars to $`O`$, a finite free extension preserving the characteristic divisibility. On the chosen trivial finite cyclotomic component after twisting by one, the primitive plus Betti generator supplies the projected zeta module, by the sign in 12.5(1) and oddness of $`p`$.
* We use ordinary local duality, the Kummer comparison of the rational finite condition with local points, and the continuous cohomology and Shapiro descriptions of the compact complexes below. The proof does not assume a cyclotomic main conjecture or a leading-term formula over the mixed field.

## 1. The analytic power series and a finite witness

Write $`\Gamma=1+p\mathbb Z_p`$ and $`\langle a\rangle`$ for projection of a $`p`$-adic unit to $`\Gamma`$ by removing its Teichmüller part. Use
```math
\Lambda=O[[\Gamma]]=O[[X]],\qquad
                 1+X=[\langle2\rangle^{-1}].
```
The element $`2`$ generates the units modulo 121. Let $`K_n`$ denote the degree-$`p^n`$ subfield of $`\mathbb Q(\mu_{p^{n+1}})`$, also using $`K_{n,p}`$ for its unique completion at $`p`$. Put $`G_n=\operatorname{Gal}(K_n/\mathbb Q)`$. For $`n\ge0`$ define
```math
\Xi_{\chi,n}=\sum_{a\bmod Mp^{n+1}}^{*}
       \bar\chi(a)\frac{\Re F_E(a/(Mp^{n+1}))}{\omega_E}
                        [\langle a\rangle^{-1}]\in O[G_n].
```
Here $`F_E`$ is the modular primitive, $`F_E(0)=L(E,1)=0`$, and the star restricts to units. Use the same definition at $`M=1`$ with trivial character for $`E`$, and use the analogous definition for the calibration $`A`$ with its character. In each case keep the actual primitive values even when $`L(A,1)\ne0`$.

Let $`\alpha`$ be the unit root of $`Z^2-a_p Z+p`$ for the underlying elliptic curve. The Hecke distribution makes
```math
L_{\chi,n}=\alpha^{-(n+1)}
              (\Xi_{\chi,n}-\alpha^{-1}\nu_{n-1,n}\Xi_{\chi,n-1}),
                       \qquad n\ge1
```
compatible, where $`\nu`$ sums all lifts in the cyclic group rings. Indeed for $`n\ge2`$ the projection of $`\Xi_{\chi,n}`$ is $`a_p\Xi_{\chi,n-1}-\nu_{n-2,n-1}\Xi_{\chi,n-2}`$, since the last term in the Hecke sum at this denominator replaces $`F_E(pa/(Mp^n))`$ by $`F_E(a/(Mp^{n-1}))`$ without changing the tame weight. At $`n=1`$ the projection is $`a_p\Xi_{\chi,0}-(p-1)\Theta_\chi`$, and $`\Xi_{\chi,0}=(a_p-\lambda-\lambda^{-1})\Theta_\chi`$. Hence the inverse limit $`L_\chi`$ has values
```math
\begin{aligned}
       L_\chi(1)&=(1-\lambda/\alpha)(1-\lambda^{-1}/\alpha)\Theta_\chi,\\
       L_\chi(\rho)&=\alpha^{-(n+1)}
          \tau(\overline{\chi\rho}) L(E,\chi\rho,1)/\omega_E,
           &&\rho\text{ primitive of conductor }p^{n+1},\quad n\ge1.
 \end{aligned}                                                        \tag{2}
```
Here $`1`$ denotes the trivial character, or $`X=0`$.

In the untwisted $`E`$ series $`L_1`$, at denominator 121 the half sums in the eleven exponent classes of $`2`$, for exponents $`0`$ through $`54`$, are
```math
(6,0,2,-1,-8,-1,2,0,6,-3,-3).
```
Thus the full coefficients in degrees $`0,1,2`$ of $`\Xi_{1,1}`$ modulo 11 are $`0,0,1`$. The correction from the lower layer has degree at least ten modulo 11 since the lift of the identity is the group norm. It follows that the reduction of $`L_1`$ has order two in $`X`$.

For the tame character, reduction modulo $`\pi`$ drops its values on the unit residues. Projecting away the prime factors of $`M`$ by the Hecke relation, including in the transfer terms, gives
```math
L_\chi\equiv L_1\prod_{q\mid M}
           \left(a_q-[\langle q\rangle]-[\langle q\rangle^{-1}]\right)
                                   \pmod\pi .
```
For $`q\nmid M_u`$ the factor is a unit. At $`q\mid M_u`$ it reduces to the negative of
$`([\langle q\rangle]-1)^2/[\langle q\rangle]`$. Write
```math
s_q=v_p(q-1)-1,\qquad \Delta=2\sum_{q\mid M_u}p^{s_q}.
```
The image of $`q`$ in $`\Gamma`$ generates a subgroup of index $`p^{s_q}`$, so $`[\langle q\rangle]-1`$ has order $`p^{s_q}`$ modulo $`\pi`$. We have proved
```math
\operatorname{ord}_X\overline{L_\chi}=2+\Delta. \tag{3}
```

## 2. The ordinary local line

The ordinary filtration has end terms $`T^+`$ and $`T^-`$, with $`T^-`$ unramified of rank one with Frobenius a unit root and $`T^+=(T^-)^*(1)`$. Work locally with
```math
B=T^-\otimes O(\chi),\qquad
                  B^*=T^+\otimes O(\bar\chi)
```
where the star here includes the Tate twist. Only the unramified value $`\lambda`$ enters these modules. Neither residual line has invariants over $`K_{n,p}`$. For $`B`$ use $`\alpha\bmod p=-4\ne1`$ and $`\lambda\equiv1\bmod\pi`$, and for $`B^*`$ use the nontrivial finite tame part of the cyclotomic character.

Both local $`H^1`$'s are free over $`O`$ of rank $`p^n`$, with zero degree-two groups, by local duality and Euler characteristic. The image of $`H^1(B^*)`$ in $`H^1(T\otimes O(\bar\chi))`$ is saturated with quotient the cohomology of the corresponding minus line. It is the integral finite condition. Indeed the rational plus line has finite cohomology of dimension $`p^n`$ by the crystalline dimension formula, equal to its whole $`H^1`$. Its image is the rational finite condition by the same dimension calculation for the elliptic representation. Integral saturation gives the assertion. The analogous statement holds with the characters interchanged. The reductions of these ordinary quotients modulo $`\pi`$ recover the corresponding untwisted residual maps, since degree two vanishes on the lines.

The local $`H^1`$'s on the lines are free rank-one $`O[G_n]`$-modules. For example, the reduction modulo $`\pi`$ of $`H^1(B^*)`$ is the full $`H^1`$ on the residual line since degree two vanishes. Its $`G_n`$-invariants have dimension one by inflation–restriction and the base local dimension. Its coinvariants have the same dimension since $`G_n`$ is cyclic. Nakayama and the rank give freeness, and likewise for $`B`$. Corestriction is surjective at each step, by residual local duality and injectivity of restriction on the opposite line, followed by Nakayama. Thus we may choose corestriction-compatible generators $`P_n\in H^1(K_{n,p},B^*)`$. For the calibration curve with the same local character use their images $`P_n'`$ under the local twist isomorphism. This exists since $`793\equiv1\bmod11`$.

Local Tate pairing induces a perfect integral pairing of $`H^1(B)`$ with $`H^1(B^*)`$, by finite duality at every $`\pi`$-power level and absence of local invariants. Taking the pairing with all conjugates of $`P_n`$ therefore identifies the local quotient with the regular group ring. For a class $`z_n`$ use the coordinate
```math
\sum_{g\in G_n}\langle z_n,gP_n\rangle_{K_{n,p}}[g]^{-1}.
                                                                        \tag{4}
```
Use the inverse $`\Gamma`$-action on the Iwasawa modules, so this coordinate is linear. Equivalently one may apply inversion everywhere on the Iwasawa side. Projection of (4) is the same coordinate for the corestricted class by norm compatibility and local adjunction. The inverse limit is a generator coordinate on the local minus quotient over $`\Lambda`$.

## 3. Comparing Kato's scalar with (2)

Let $`z_\chi`$ be the projected Kato zeta element for $`T_\chi=T\otimes O(\chi)`$, with the lattice and period convention in the inputs. Denote by $`f_\chi\in\Lambda`$ its scalar (4) after localization. We prove
```math
(f_\chi)=(L_\chi)\quad\text{in }\Lambda .    \tag{5}
```
Here the unit is a power-series unit, so the assertion controls the trivial specialization as well.

### A calibration for every local value

Use $`A=E^{793}`$, write $`D=793`$ and $`\eta=(D/\cdot)`$. For any denominator prime to $`ND`$, the additive Gauss sum expression gives
```math
\frac{\Re F_A(x)}{\omega_A}
                =\sum_{b\bmod D}\eta(b)
                           \frac{\Re F_E(x+b/D)}{\omega_E}.
```
Indeed $`\tau(\eta)=\sqrt D`$ and $`\omega_A=\omega_E/\sqrt D`$ by positive twist scaling with the minimal differentials as in [`tame-ramified.md`](tame-ramified.md) §1. Thus the same integral period table applies. At $`x=0`$ the sum is 128. This finite check does not use any Sha calculation.

Choose a character $`\beta`$ of conductor $`m`$ prime to $`NDp`$ with $`\beta(p)=\lambda`$.

* If $`\lambda=1`$, take $`m=1,\beta=1`$.
* If $`\lambda`$ has order $`p`$, take $`m=23`$. We have $`11\ne\pm1\bmod23`$, so the order-11 characters realize all the nontrivial values, and $`a_{23}(A)=8`$.
* For order $`p^e`$, $`e>1`$, take a good prime $`m\equiv1\bmod p^e`$ with Frobenius $`-I`$ on $`A[p]`$ and $`p`$ not a $`p`$-th power modulo $`m`$. Indeed over $`k=\mathbb Q(\mu_{p^e})`$ the image on $`A[p]`$ is the full special linear group by the commutator argument, and $`k(p^{1/p})/k`$ is cyclic of degree $`p`$. It is nontrivial since $`\mathbb Q(p^{1/p})`$ is not Galois and $`k`$ is abelian over $`\mathbb Q`$. The two extensions are disjoint by perfectness of $`\mathrm{SL}_2(\mathbb F_{11})`$. Chebotarev gives the desired primes. The residue of $`p`$ generates the $`p`$-primary quotient of the residue units, so a character $`\beta`$ of order $`p^e`$ can take the specified value there.

For $`m>1`$, reducing the finite character sum modulo $`\pi`$ gives
```math
\Theta_{A,\beta}:=\tau(\bar\beta)L(A,\beta,1)/\omega_A
                     \equiv(a_m(A)-2)\cdot128\bmod\pi .
```
This is a unit in both cases. For $`m=1`$ take $`\Theta_{A,1}=128`$. Consequently $`L_{A,\beta}`$ from (2) is a unit, since both local factors there are units.

Also $`f_{A,\beta}(1)`$ is a unit. One way to verify the lattice point in this assertion is the local integral evaluation of [`prime-selmer.md`](prime-selmer.md) §§3–4. Over the unramified field cut out by $`\beta`$ the completed points are formal, since the residue extension has $`p`$-power degree and the residual point group on the base has order 16. The logarithm over this unramified field maps formal points onto $`p`$ times its integers. Corestrict the Kummer class of a point with logarithm $`p`$ times an integral normal basis generator, after tensoring with the opposite character. Its twisted logarithm is $`p`$ times a unit on the unramified character line. For a $`p`$-power character the resolvent of a normal basis generator reduces to its trace, a unit. The dual exponential of the zeta element at the base has de Rham coordinate
```math
u_A^{-1}\frac{\Theta_{A,\beta}}{\tau(\bar\beta)}
                       \left(1-\frac{a_p\lambda}p+\frac{\lambda^2}p\right)
```
up to a fixed unit sign, with the same period convention below. Since $`p-a_p\lambda+\lambda^2`$ is a unit and the tame Gauss sum is a unit, adjunction gives a unit local pairing. This proves that the coordinate against the generator $`P_0'`$ is a unit. For $`\beta=1`$ use the same calculation without a field extension. In particular $`f_{A,\beta}/L_{A,\beta}`$ is a unit of $`\Lambda`$.

### Common local resolvent

Let $`L/\mathbb Q_p`$ be the unramified extension cut out by the common local character. Over $`L K_{n,p}`$, with the characters trivialized, write $`b_{\chi,n}`$ for the de Rham coordinate of the localized zeta class in the elliptic differential convention of [`prime-selmer.md`](prime-selmer.md) §4, and $`x_n`$ for the logarithm coordinate of $`P_n`$. Extend $`G_n`$ trivially on $`L`$, and put $`R_\rho(b)=\sum_{g\in G_n}\rho(g)g b`$, holding coefficients fixed. By Kato 12.5(1) at weight two and $`r=1`$, with the plus period of the primitive lattice generator,
```math
R_\rho(b_{\chi,n})
                          =u_E^{-1}\frac{L(E,\chi\rho,1)}{\omega_E}
                                                                      \tag{6}
```
for nontrivial primitive $`\rho`$ as in (2), with equality read under the algebraic period comparison. Explicitly the twisted form is $`g=f_E\otimes\bar\chi`$, its dual in 12.5(1) supplies $`\chi\rho`$, the complex power is zero, and the Euler factor at $`p`$ of this twist is one. The de Rham coordinate uses the same correspondence as the Betti generator, whose plus period is $`u_E\omega_E`$, with $`u_E`$ a unit as in [`prime-selmer.md`](prime-selmer.md) §1. Thus the differential multiplier is not applied a second time. The unramified character line is read in the chosen embedding just as for the trivial cyclotomic specialization. The finite $`(p-1)`$-part of the cyclotomic expansion in 12.5(1) is summed by corestricting to $`K_{n,p}`$, which takes trace under the dual exponential. Use the identical formula for $`A,\beta`$. Fixed signs from the generators may be included in $`u_E,u_A`$.

The local adjunction of logarithm and dual exponential writes the local pairing in (4) as the trace from $`K_{n,p}`$ of $`b_{\chi,n}\,g x_n`$. The product belongs to the base local tensor algebra because the two unramified characters cancel. Equivalently after restriction to $`L K_{n,p}`$ both the pairing and the trace of this product are multiplied by $`[L:\mathbb Q_p]`$. This rational calculation does not require any integral averaging at that degree. Expanding the trace and changing the summation variable gives
```math
f_\chi(\rho)=R_\rho(b_{\chi,n})
                                        R_{\rho^{-1}}(x_n).
```
There is no division by $`p^n`$. The corresponding formula for $`f_{A,\beta}`$ uses $`x_n'=c x_n`$ with $`c=\pm1/\sqrt D`$ a fixed local unit. Finally
```math
\tau(\overline{\chi\rho})
         =\bar\lambda^{\,n+1}\bar\rho(M)\tau(\bar\chi)\tau(\bar\rho)
```
and similarly for $`\beta`$ with $`m`$ in place of $`M`$. The quotient $`\tau(\bar\beta)/\tau(\bar\chi)`$ is a unit in $`O`$. The tame sums are units and have identical unramified Frobenius action over $`\mathbb Q_p(\zeta_{p^a})`$, since the local character values agree.

Equations (2), (4) and (6) now give
```math
f_\chi(\rho)L_{A,\beta}(\rho)
          =\frac{u_A\tau(\bar\beta)}{c\,u_E\tau(\bar\chi)}
                    \rho(M/m)\,f_{A,\beta}(\rho)L_\chi(\rho).           \tag{7}
```
This cross multiplication uses no nonvanishing of individual complex values. Both sides are specializations of integral series, with $`\rho(M/m)`$ coming from $`[\langle M/m\rangle]`$. Equality on infinitely many distinct finite-order characters gives equality in $`\Lambda`$ by Weierstrass preparation. This proves (5).

## 4. An integral square presentation

Use the compact complex
```math
C_\chi=\operatorname{fib}\left(
 R\Gamma_{\rm Iw}(\mathbb Z[1/p],j_*T_\chi)
      \longrightarrow R\Gamma_{{\rm Iw},p}(B)\right).
```
Here $`j_*`$ means the ordinary direct image from the generic point, with inertia-invariant stalks, and the fiber is the shifted mapping cone. We take inverse limits over the $`K_n`$ with corestriction.

There is a distinction about reductions in this notation. Kato §8.2 first takes $`j_*`$ at finite coefficient levels and then the inverse limit of cohomology. At an inertia group $`I`$, the difference between $`(T_\chi^I)/p^j`$ and $`(T_\chi/p^j)^I`$ is $`H^1(I,T_\chi)[p^j]`$, with transition multiplication by $`p`$. It is zero at good unramified places and at the old bad places by the component argument in §5. At a prime of $`M`$ the difference system is pro-zero. Indeed a fixed inertia element acts by a scalar $`\chi(\tau)\ne1`$, so the invariants modulo $`p^j`$ are killed by $`\chi(\tau)-1`$ and their reduction to any fixed lower level vanishes for large $`j`$. This is uniform in the cyclotomic layers since their inertia here is trivial. Thus the inverse limits agree, while a derived reduction of the resulting compact complex uses the quotient of the compact stalk, as in (10).

 The local term is $`\Lambda[-1]`$ by §2 in the coordinate (4). Write $`U,Y`$ for the global Iwasawa cohomology in degrees one and two, and $`a:U\to\Lambda`$ for its map to the local term. By Kato 12.2, 12.4 and the inputs, $`U`$ is free of rank one, $`Y`$ is torsion, and there is no other global cohomology. We have $`a(z_\chi)=f_\chi\ne0`$ by (3),(5), so $`a`$ is injective. Thus $`C_\chi`$ has only degree-two cohomology, an extension of $`Y`$ by $`\operatorname{coker}a`$.

We detail the finite-level specialization being used. Write
$`\omega_n(X)=(1+X)^{p^n}-1`$. Derived reduction by $`\omega_n`$ gives the same fiber over $`K_n`$ with compact coefficients $`T_\chi`$ and the finite-level twisted local quotient. In fact one may compute with the regular cyclotomic coefficient $`\mathbb T_\chi=T_\chi\widehat\otimes_O\Lambda`$ with the cyclotomic action on the regular factor chosen for the inverse-action convention in §2. Reduction by $`\omega_n`$ gives the finite induced coefficient. The coefficient sequence is exact also after ordinary $`j_*`$, since inertia away from $`p`$ is trivial on the regular factor and the stalk is $`T_\chi^{I_v}`$ tensored with that factor. Thus the multiplication triangle gives the assertion by Shapiro. Equivalently this is the finite-layer version of the specialization in Kato 14.14. Continuous inverse limits can be used here since the finite-level compact cohomology groups have zero derived inverse limit in degree one, by compactness.

The fiber is perfect over $`\Lambda`$, since its cohomology is bounded and finitely generated and $`\Lambda`$ is regular local. It has a square presentation in degrees one and two. To see the lower end, reduce first at $`X=0`$. Degree zero vanishes and degree one embeds in $`H^1(\mathbb Q,T_\chi)`$, which has no $`\pi`$-torsion since $`V`$ has no global invariants. Reducing next by $`\pi`$ leaves no cohomology below degree one. There is none above degree two by the preceding description. A minimal finite free complex over $`\Lambda`$ has terms in just these degrees, and they have the same rank by torsion of the cohomology. Write its differential as a square matrix $`D_\chi(X)`$ and its determinant as $`d_\chi(X)`$ up to a unit. This matrix notation is separate from the modular correspondence in §3.

At every height-one prime of $`\Lambda`$, Kato 12.5(4) gives
```math
\operatorname{length} Y
                       \le\operatorname{length}(U/\Lambda z_\chi)
```
after localization, by the inputs at the start. Adding the length of $`\operatorname{coker}a`$ gives
```math
d_\chi\mid f_\chi \quad\text{in }\Lambda .     \tag{9}
```
Indeed the left length is then the valuation of the determinant and the right length that of $`a(z_\chi)`$. This uses the integral height-one inequality including at $`(\pi)`$.

## 5. Counting residual classes high in the tower

We spell out the effect of reducing the **compact** sheaf. On $`\operatorname{Spec}\mathcal O_{K_n}[1/p]`$ write $`\mathcal V_\chi=(j_*T_\chi)/\pi`$. There is an exact sequence
```math
0\to\mathcal V_\chi\to j_*V\to
                   \bigoplus_{v\mid M} i_{v*} V\to0,                 \tag{10}
```
where $`i_v`$ is the closed point and $`V`$ on the right is the unramified residue representation. At a ramified prime for $`\chi`$, the compact inertia invariants are zero because $`T`$ is unramified and the character is nontrivial. Elsewhere the inertia invariants reduce onto the residual ones. For good reduction this is immediate. At the old bad primes, inertia-invariant $`p`$-torsion points lift to compatible $`p`$-power torsion over the maximal unramified extension by divisibility of the connected subgroup and prime-to-$`p`$ geometric component order. This also explains why a ramified residual stalk cannot be computed just by reducing the character first.

Consequently degree one of the fiber after derived reduction by $`(\omega_n,\pi)`$ has an exact sequence
```math
0\to\bigoplus_{v\mid M}H^0(k_v,V)
       \to H^1(C_\chi\otimes^{\mathbf L}_\Lambda
                              \Lambda/(\omega_n,\pi))
       \to \operatorname{Sel}_{p,\mathrm{strict}\ M}(E/K_n)\to0.       \tag{11}
```
The last term uses the ordinary Kummer condition except that classes are required to be zero at all $`v\mid M`$. To check (11), use (10) and absence of global $`V`$-invariants, which persists over $`K_n`$ by the commutator argument. Degree one of $`j_*V`$ imposes the unramified condition away from $`p`$, by the low-degree sequence for the generic point. This equals the finite Kummer condition there by the component hypothesis. The maps to $`H^1(k_v,V)`$ are the unramified localizations. The local quotient at $`p`$ has no degree zero after reduction and imposes exactly the ordinary Kummer condition by §2. The local-invariant kernel from (10) is supported away from $`p`$, so imposing this last condition preserves it.

For sufficiently large $`n`$ the left-hand sum has dimension $`\Delta`$. There are $`p^{s_q}`$ places above $`q`$, with residue degrees $`p^{n-s_q}`$. For $`q\mid M_u`$ the residual Frobenius becomes the identity there. For $`q\nmid M_u`$ it has no fixed vector even after raising to a $`p`$-power, since it had none initially. The strict term has dimension at least two. Indeed the two base point classes restrict injectively by absence of residual torsion, and at $`q\mid M_u`$ an unramified residual class restricts by the sum of powers of Frobenius. At $`q\nmid M_u`$ the unramified group is zero. Writing $`U_q=1+N_q`$ with $`N_q^2=0`$, the sum of the first $`t`$ powers is
```math
t I+\binom{t}{2}N_q=0
                         \quad\text{if }p\mid t,
```
since $`p`$ is odd. The classes are therefore strict at the high levels.

The reduction of $`d_\chi`$ modulo $`\pi`$ is nonzero by (3),(5),(9). Using Smith form over $`\mathbb F_p[[X]]`$, the middle dimension in (11) equals the sum of the elementary exponents of $`\overline{D_\chi}`$ truncated at $`p^n`$, since $`\overline{\omega_n}=X^{p^n}`$. It is bounded above by $`\operatorname{ord}_X\overline{d_\chi}`$. Combining the inequalities gives
```math
2+\Delta\le\operatorname{ord}_X\overline{d_\chi}
             \le\operatorname{ord}_X\overline{f_\chi}=2+\Delta .
```
Thus the quotient in (9) is a unit at the maximal ideal. We have proved
```math
(d_\chi)=(f_\chi)=(L_\chi)                     \tag{12}
```
over $`\Lambda`$. In particular the determinant and $`\Theta_\chi`$ have the same valuation at $`X=0`$, with simultaneous vanishing allowed, since $`1-\lambda^{\pm1}/\alpha`$ are units.

Only the reduction modulo $`\pi`$ of the Hecke projection was used for the extra factors in (3). For an integral Euler comparison across several tame characters, the determinant at a removed good prime contains $`q`$ in its constant-to-leading coefficient ratio. Replacing $`q`$ by $`1`$ there is justified here only after reduction.

## 6. The transverse test at $`X=0`$

For this section assume all the residual Frobenius matrices at $`q\mid M`$ are nonidentity unipotent and every local character has order $`p^a`$. For $`q\mid M`$, write $`w_q`$ for the additive exponent of a nonzero ramified order-$`p`$ character of $`(\mathbb Z/q)^\times`$, also as a local Galois character. Define the transverse line in $`H^1(\mathbb Q_q,V)`$ by
```math
\{w_q v:v\in H^0(\mathbb Q_q,V)\}.
```
It is complementary to the unramified line since restriction to inertia detects it. The same line results from adding an unramified character to $`w_q`$, because the invariant line of the nonidentity unipotent $`U_q`$ equals $`(U_q-1)V`$, hence maps to zero in the unramified quotient $`V/(U_q-1)V`$. Let $`S^{\rm tr}_M`$ be the residual Selmer group using these lines and the usual finite conditions elsewhere.

At $`n=0`$, (11) shows that the nullity of $`D_\chi(0)\bmod\pi`$ is $`d`$ plus the strict dimension. Thus $`v_\pi(\Theta_\chi)\ge d`$, strictly if the strict group is nonzero. A nonzero strict group also implies $`S^{\rm tr}_M\ne0`$.

Assume now that the strict group is zero. The residual kernel consists of the tuples $`(v_q)`$ in the local invariant lines. A tuple lifts through $`\pi^2`$ in degree one of the specialized fiber exactly when there exists a global residual class finite off $`M`$, with local value at $`q`$ given by $`w v_q`$, where $`\chi=\zeta_{p^a}^{\widetilde w}`$ and $`w=\widetilde w\bmod p`$. A common sign in this description depends on the mapping cone convention.

For the cochain verification, reduce the compact sheaf modulo $`\pi^2`$ at $`X=0`$. Its generic representation is $`V\otimes\mathbb F_p[\varepsilon]/\varepsilon^2`$ acted on through the ordinary action times $`1+\varepsilon w`$, $`\varepsilon=\pi`$. The stalk at each $`q\mid M`$ is still zero. Thus the strict complex uses a global cochain and a specified trivialization of its restriction at each such $`q`$. More explicitly, remove the $`q`$'s from the base scheme and use the fiber of restriction to the local complexes at these punctures. This computes extension by zero, by the localization triangle for an open immersion, with the local term given by the cohomology of the punctured henselian trait. At the other places the compact sheaf imposes the ordinary unramified conditions, and at $`p`$ we use §2.

The reduction of the global class is zero. Subtract a global coboundary lifted from the residual module so that its cocycle is $`\varepsilon z`$ for a residual cocycle $`z`$. A local trivialization $`v_q+\varepsilon u_q`$ has coboundary
```math
\varepsilon\big((g-1)u_q+w(g)v_q\big)
                             \quad(g\in G_{\mathbb Q_q}).
```
Thus $`z`$ must have the stated local classes. Conversely those classes give just the required trivializations. Away from $`M,p`$, inertia in the deformation has the same action on both coordinates, so unramifiedness of $`\varepsilon z`$ is equivalent to that of $`z`$. At $`p`$ use the ordinary minus quotient. Multiplication from its residual line into its two-step deformation induces an injection on local $`H^1`$, since the residual line has no $`H^0`$. Consequently $`\varepsilon z`$ maps to zero in the deformed quotient precisely when $`z`$ maps to zero in the residual one. This proves the lift assertion.

The coefficient of inertia of $`w`$ is nonzero at every $`q\mid M`$. It follows that a nonzero tuple lifts if and only if $`S^{\rm tr}_M\ne0`$, since a transverse class with all local values zero would be strict. In Smith form over $`O`$, the nullity modulo $`\pi`$ counts all positive exponents including any infinite ones, and a nonzero residual kernel vector lifts through $`\pi^2`$ exactly when some exponent is at least two. By (12) this proves
```math
v_\pi(\Theta_\chi)=d
                    \quad\Longleftrightarrow\quad S^{\rm tr}_M=0.       \tag{13}
```

## 7. Alternating matrices and detectors

Take the construction in [`tame-alternating.md`](tame-alternating.md) at $`p=11`$, $`r=2`$ and use order-11 characters. Although not needed for (12) or (13), the additional requirement that 11 be an eleventh power modulo every selected prime is compatible with the Frobenius prescription. To see this adjoin $`\mathbb Q(\mu_p,p^{1/p})`$. Its intersection with $`\mathbb Q(E[p^2])`$ is $`\mathbb Q(\mu_p)`$. We verify the disjointness below. The point and old-cocycle coordinates remain jointly surjective on the subgroup fixing these radicals, since the quotient lost from their joint image would have trivial action of $`-I`$ on the radical side and negative action on the point and cocycle side, as in [`tame-bockstein.md`](tame-bockstein.md) §3. Thus the primes can still be chosen successively. This gives $`w_q(11)=0`$ for every direction at each selected prime.

In detail, the abelian quotient over $`\mathbb Q(\mu_p)`$ of $`\operatorname{Gal}(\mathbb Q(E[p^2])/\mathbb Q(\mu_p))`$ is given by the determinant. The kernel $`\mathrm{SL}_2(\mathbb Z/p^2)`$ is perfect at 11, as conjugating a transvection by $`\operatorname{diag}(2,1/2)`$ multiplies its upper parameter by four and its lower parameter by $`1/4`$, with both differences from one units. The transvections generate. Thus any subextension cyclic over $`\mathbb Q(\mu_p)`$ is contained in the abelian cyclotomic extension $`\mathbb Q(\mu_{p^2})`$, which excludes the nonabelian radical field. The prescribed Frobenius matrix at the selected primes has determinant one, as required.

By (2) of [`tame-alternating.md`](tame-alternating.md) the strict group is zero. The group with full conditions at the selected primes and ordinary ones elsewhere has a basis consisting of the rational point classes and the $`k`$ classes $`c_i`$ of that note. Indeed local reciprocity against the rational point classes forces all singular entries at the detectors to vanish. The other entries are realized by the $`c_i`$, and the common kernel is the ordinary base Selmer group. At a prime $`q_i`$ the local class of $`c_i`$ lies on its transverse line. To check this, its local self cup vanishes by reciprocity since every other localization is finite. Both transverse and unramified lines are isotropic and they pair perfectly by local duality. For the transverse line use the alternating pairing of the invariant vector with itself. The cup pairing in degree one is symmetric. Thus a class with nonzero transverse coordinate and self cup zero must have zero unramified coordinate, as $`p`$ is odd.

For a linear combination, the transverse conditions at the detectors solve uniquely for the rational point coefficients because their localization matrix is invertible. Those coefficients then have no effect at the $`q_i`$. The remaining unramified coordinates at the $`q_i`$ are exactly the alternating matrix of (5) in [`tame-alternating.md`](tame-alternating.md) applied to the coefficients of the $`c_i`$, after the chosen local coordinate identifications. Hence $`S^{\rm tr}_M`$ identifies with its radical. This proves (1). The Gauss and period calculation in [`tame-alternating.md`](tame-alternating.md) §6 now gives the asserted relative valuation, since the nonconstant character orbit has norm of valuation $`2+k`$ and the regulator contributes two.

### Multilinear interpretation

In the group ring of the elementary quotient at $`M`$, with one generator $`g_q`$ per prime, put $`X_q=[g_q]-1`$. The degree-$`d`$ value in (13) comes from just the coefficient of $`\prod_{q\mid M}X_q`$ in the bounded exponent expansion of the modular element. Indeed apply the integral norm on the augmentation ideal in [`tame-augmentation.md`](tame-augmentation.md) §1. Inductively each projection omitting $`q`$ has order at least $`d+1`$. Its Hecke factor has constant $`a_q-2`$ divisible by $`p`$, which raises positive orders by at least $`p-1`$, and its other terms start in degree two. For a single prime the projection is zero since $`L(E,1)=0`$. Thus all monomials missing a prime have weighted order at least $`d+1`$. Among the full-support monomials only the squarefree one can contribute in degree $`d`$. The coefficient modulo $`p`$ is the modular symbol sum weighted by the product of the additive exponents in the chosen coordinates. Its nonvanishing is precisely (13), with inversion of a coordinate changing only the corresponding sign.

The companion calculation [`tame-transfer.py`](../checks/tame-transfer.py) checks the calibration and the first coefficients using the period table and the reverse paths of [`prime-selmer.py`](../checks/prime-selmer.py).
