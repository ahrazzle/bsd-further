# An unramified order-five derivative for the rational rank-two curve

**Research draft, 20 December 2026.** The proposed vanishing at five uses a first moment over an unramified extension. The finite checks include its reduction at 1489 and an interval calculation with 420,000 Fourier coefficients. The descent and the interpretation of the complex multiplication point still need review. The note has no Lean verification or external review.

Let
```math
E:y^2=x(x-10)(x-17),\quad N=19040,\quad
 K=\mathbb Q(\sqrt{-119}),\quad A=E^{(-119)} .
```
Here is a proposed proof of
```math
\boxed{\quad \mathrm{Ш}(E/\mathbb Q)[5^\infty]
          =\mathrm{Ш}(A/\mathbb Q)[5^\infty]=0. \quad}                    \tag{1}
```
The mechanism also gives a general residual test in §2. A nonzero first moment in an unramified cyclic extension suffices even with no initial information about the minus Selmer group. At 7 and 17 we use ramified Heegner ideals. Both local Atkin–Lehner signs are positive.

The proof uses modularity and the integral multiplier bound in [`cassels-period-proof.md`](cassels-period-proof.md), complex multiplication, the elementary residual and cohomological inputs of [`marked-59-descent.md`](marked-59-descent.md) §§2–4, and the finite checks below. It also uses the rank-two rational point lower bound and sign $`+1`$ of $`E`$. There is no Kato or main-conjecture input to (1), and no Gross–Zagier identity is needed. The calculation does not evaluate the rational real leading coefficient.

## 1. Relative classes and their two projections

Here are sufficient general hypotheses for the test. Let $`E/\mathbb Q`$ have sign $`+1`$, with a rational parametrization from $`X_0(N)`$ taking infinity to zero and $`W_N`$ acting by $`-1`$ on the newform. Suppose an imaginary quadratic field $`K`$ with only two units has a cyclic level ideal of norm $`N`$. Allow primes ramified in $`K`$ to divide $`N`$ to exponent one. Write $`\mathcal H_m`$ for its ring class field of conductor $`m`$, $`H=\mathcal H_1`$. Fix an odd prime $`p`$ and a cyclic subextension $`L/K`$ of $`H/K`$ of order $`p`$. Write $`G=\langle\sigma\rangle=\operatorname{Gal}(L/K)`$, $`V=E[p]`$. Assume the following conditions.

* The image of $`G_K`$ on $`V`$ contains $`\operatorname{SL}_2(\mathbb F_p)`$, its commutator has no fixed vectors, and the geometric component groups over $`K`$ have order prime to $`p`$.
* There is a compatible family of CM points $`y_m\in E(\mathcal H_m)`$ for the fixed level orientation with the usual inert-prime norm and reduction relations. Use the image of the CM point after subtraction of the cusp at infinity. Require $`c y_m=-\delta_m y_m`$ up to torsion of order prime to $`p`$, with $`c`$ complex conjugation and $`\delta_m\in\operatorname{Gal}(\mathcal H_m/K)`$.

For our curve the first condition follows from the full residual image in [`marked-59-descent.md`](marked-59-descent.md) §2 at every odd prime. Over $`K`$ the multiplicative types at 7 and 17 become $`I_4`$, at 5 the type is $`I_2`$, and at 2 the type is $`III`$. These geometric component orders remain prime to $`p`$ in unramified extensions. For the second condition the contracted level ideal is invertible at all conductors used here. At a ramified level prime the prime ideal has quotient of order the rational prime and is fixed by conjugation. Thus $`W_N c`$ restores the chosen orientation at all level primes, and the result follows from CM reciprocity and the Fricke action. The cusp correction is torsion by Manin–Drinfeld. There is no $`p`$-torsion over any abelian extension of $`K`$ by the commutator hypothesis.

For clarity, choose the conductors $`m`$ squarefree with at most three prime factors $`\ell`$, all outside $`pN\operatorname{disc}(K)`$, inert in $`K`$, and having Frobenius on $`V`$ conjugate to complex conjugation. In particular $`p\mid a_\ell,\ell+1`$. Use the **whole** relative group
```math
\operatorname{Gal}(\mathcal H_m/H)=
           \prod_{\ell\mid m}\langle s_\ell\rangle,\qquad
         |s_\ell|=\ell+1 ,
```
with compatible generators. At $`\ell\mid m`$ its factor is inertia, and the prime of $`K`$ splits completely in $`\mathcal H_{m/\ell}`$ by principality. For $`m'=m/\ell`$ the CM relations are
```math
\operatorname{Tr}_{\mathcal H_m/\mathcal H_{m'}} y_m=a_\ell y_{m'},
 \qquad \overline y_m=\varphi_\ell\overline y_{m'} ,
```
where $`\varphi_\ell`$ is arithmetic Frobenius on the reduced curve. As in [`marked-59-descent.md`](marked-59-descent.md) §3 all $`\ell+1`$ quotients raise the conductor and specialize to the Frobenius quotient. Transporting the cyclic level subgroup in this argument uses only that it is prime to $`\ell`$. This verifies the use of the same relations here.

With $`D_\ell=\sum_{j=0}^{\ell}j s_\ell^j`$, the point $`Z_m=\prod_{\ell\mid m}D_\ell\, y_m`$ has invariant class modulo $`p`$ over $`H`$, by $`(s_\ell-1)D_\ell=\ell+1-\sum_{j=0}^{\ell}s_\ell^j`$. Its Kummer class descends uniquely to $`v_m\in H^1(H,V)`$ by inflation-restriction. Put
```math
u_m=\operatorname{Cor}_{H/L}v_m,\qquad
       z_m=\operatorname{Cor}_{L/K}u_m.                               \tag{2}
```
Thus $`u_1`$ and $`z_1`$ are the Kummer classes of the actual traces to $`L`$ and $`K`$. No splitting of the ring class extension over the Hilbert group is used.

All these classes are Kummer off $`m`$. This follows for $`v_m`$ by the unramified descent of [`marked-59-descent.md`](marked-59-descent.md) §3, including at primes over $`p`$, and then by corestriction. The sign of $`z_m`$ is $`-(-1)^{\omega(m)}`$, where $`\omega(m)`$ counts the prime factors. Indeed inversion on the abelian ring class group sends $`D_\ell`$ to $`-D_\ell`$ modulo $`p`$. The $`\delta_m`$ action survives descent only by its image in the Hilbert group and drops out under full corestriction. More precisely
```math
c u_m=-(-1)^{\omega(m)}\delta_m|_L\,u_m.
```

At a prime over $`\ell\mid m`$ use one tame generator $`g_\ell`$ mapping to $`s_\ell`$. Let $`\lambda`$ denote the place of $`K`$ above $`\ell`$. Then
```math
z_m(g_\ell)=-\ell\,\varphi_\ell^{-1}
                        z_{m'}(\mathrm{Fr}_\lambda).                  \tag{3}
```
The same identity holds for $`v_m`$ and $`u_m`$ at each respective place, and for their conjugates by the abelian Galois groups over $`K`$. To see the normalization, if $`pR=Z_m`$ subtract the unique $`t_g\in E(\mathcal H_m)`$ with $`pt_g=(g-1)Z_m`$ from $`gR-R`$. Reduction at inertia gives
```math
-\overline t_{g_\ell}
      =\left(\frac{a_\ell}{p}-\frac{\ell+1}{p}\varphi_\ell\right)
                                                        \overline Z_{m'} .
```
Use $`a_\ell-(\ell+1)\varphi_\ell =-\ell\,\varphi_\ell^{-1}(\varphi_\ell^2-1)`$ on a $`p`$-division point of the lower derivative. This proves (3) before corestriction. The lower fields split locally. Transporting the local labels by conjugation preserves $`s_\ell`$ by abelianity, and the same reduction computation applies to each conjugate. Summing over the places gives the asserted identities, even for an extension of degree divisible by $`p`$.

The involution of $`K/\mathbb Q`$ acts on finite coordinates by $`\varphi_\ell`$ and on singular coordinates by $`\ell^{-1}\varphi_\ell=-\varphi_\ell`$. Thus (3) exchanges signs. The singular line of either sign pairs perfectly with the finite line of **the same sign** under local Tate duality. We use simultaneous Chebotarev selection as in [`marked-59-descent.md`](marked-59-descent.md) §4 for any independent eigenclasses in $`H^1(K,V)`$, including classes that are ramified at earlier primes. Briefly, $`-1`$ kills the finite-image first cohomology by the central scalar argument, and the natural module is absolutely simple. Restrictions to $`G_{K(V)}`$ therefore give a surjection to the direct sum of the specified copies of $`V`$. At Frobenius $`r c`$ with $`r\in G_{K(V)}`$, evaluation of an eigenclass of sign $`\epsilon`$ on the square gives $`(1+\epsilon c)u(r)`$, allowing each zero or nonzero test independently.

## 2. A residual criterion

Suppose $`z_1=0`$ and set
```math
D=\sum_{j=0}^{p-1}j\sigma^j,\qquad
                   N_G=\sum_{j=0}^{p-1}\sigma^j .
```
If $`D u_1\ne0`$, then
```math
\dim\operatorname{Sel}_p(E/K)^+\le 2,\qquad
              \dim\operatorname{Sel}_p(E/K)^-\le 1.                   \tag{4}
```
The signs correspond to the rational curve and its quadratic twist.

Here are the details. Whenever $`z_m=0`$, the identity $`N_G u_m=\operatorname{Res}_{L/K}z_m`$ and $`(\sigma-1)D=p-N_G`$ imply that $`D u_m`$ descends uniquely to $`b_m\in H^1(K,V)`$. The class is Kummer off $`m`$ by unramified descent from $`L`$, and has sign $`+(-1)^{\omega(m)}`$ by inversion and invariance. If $`b_m,b_{m'}`$ both exist they satisfy (3) by the conjugate version of the identity and splitting of $`\lambda`$ in $`L`$.

Suppose first that some $`z_\ell\ne 0`$. Then $`z_\ell`$ is plus and Selmer by (3) and $`z_1=0`$. For any new $`r`$ detecting $`z_\ell`$, $`z_{\ell r}`$ is nonzero and minus. If the plus Selmer dimension exceeds two, take a nonzero plus Selmer class $`x`$ vanishing at both $`\ell,r`$, each of which imposes at most one linear condition. Take a third prime $`t`$ detecting $`x`$ and $`z_{\ell r}`$. Then $`z_{\ell r t}`$ has nonzero **plus** singular coordinate at $`t`$, giving nonzero pairing with $`x`$. Every other place gives zero. This contradicts reciprocity. The same argument rules out any nonzero $`z_{\ell r}`$ when the plus dimension exceeds two, without requiring $`z_\ell\ne0`$. If the minus dimension exceeds one, take a nonzero minus Selmer class vanishing at $`\ell`$ and choose $`r`$ detecting it and $`z_\ell`$. Now the nonzero minus singular coordinate of $`z_{\ell r}`$ gives the contradiction.

It remains to handle $`z_\ell=0`$ for every $`\ell`$. If the plus dimension exceeds two, we just saw that all $`z_{\ell r}`$ vanish too. Hence $`b_1,b_\ell,b_{\ell r}`$ exist. Take $`\ell`$ detecting $`b_1`$, so $`b_\ell`$ is nonzero and minus. Take a nonzero plus Selmer class $`x`$ vanishing at $`\ell`$ and take $`r`$ detecting $`x,b_\ell`$. The singular coordinate of $`b_{\ell r}`$ pairs nontrivially with $`x`$ at $`r`$ alone. Finally any nonzero minus Selmer class in this case could be detected along with $`b_1`$ at one prime $`\ell`$ and paired with $`b_\ell`$, again impossible. This proves (4).

For applications with rational rank at least two the full trace of $`y_1`$ to $`K`$ is torsion under the same cohomological hypotheses at all sufficiently large odd primes. Otherwise take one such prime where the trace is indivisible. Its Kummer class $`z_1`$ is nonzero and minus. Choose an inert prime $`\ell`$ detecting $`z_1`$ and a nonzero rational Selmer class simultaneously. Then $`z_\ell`$ has nonzero plus singular coordinate, giving the same one-place contradiction. This argument uses (2) directly from $`H`$ to $`K`$ and needs no degree-$`p`$ intermediate field. Thus $`z_1=0`$ at the target prime if there is no $`p`$-torsion over $`K`$.

## 3. The quintic lattice

Return to $`E,K`$ at the start. Put $`F=\mathbb Q(t)`$ for the real root
```math
t^5-t^4-t^2+3t-1=0,\qquad r=\sqrt{-119},\qquad L=FK.
```
The field $`F`$ has signature $`(1,2)`$, discriminant $`119^2`$, class number one and inert primes 2 and 5. At each of 7 and 17 it has one unramified and two ramified places, all of residue degree one. A generator fixing $`r`$ is given by
```math
\sigma t=\frac{t^4-t^3-2t+3}{2}
     +r\,\frac{-11t^4+3t^3-6t^2+22t-21}{238}.
```
The script checks that this substitution has order five and $`c\sigma c=\sigma^{-1}`$. Hence $`L/\mathbb Q`$ is dihedral. Only 7 and 17 can ramify. At each the inertia is tame cyclic and projects onto the quadratic inertia, so is a reflection. Thus $`L/K`$ is unramified. The class number of $`K`$ is 10, so this identifies $`L`$ in $`H`$.

The torsion of $`E(L)`$ is exactly the rational $`E[2]`$. The commutator argument rules out odd torsion. Halving $`(0,0)`$ would require a square root of $`-10`$, halving $`(10,0)`$ one of 10, and halving $`(17,0)`$ one of 17 by the two-descent criterion. The only quadratic subfield is $`K`$.

Let $`W`$ be the kernel of the trace $`E(L)\to E(K)`$. It has no torsion, and every free trace-zero class has a unique representative in $`W`$, since the trace on torsion is the identity. For $`W^\pm`$ use the signs of $`c`$. Put
```math
\begin{aligned}
 B={}&(X(t),rY(t)),\qquad C=(\sigma+\sigma^{-1})B,\\
 X(t)={}&(-2209t^4+1633t^3+393t^2+1618t-3578)/119,\\
 Y(t)={}&(-112912t^4+49064t^3+60813t^2+99082t-284358)/14161,\\
 x(C)={}&(-3313t^4+1464t^3+480t^2+4001t-6969)/119 .
 \end{aligned}                                                        \tag{5}
```
The equation, trace zero and companion abscissa are checked by exact field arithmetic. Thus $`B\in W^-`$ is nontorsion, and the orbit spans a copy of the rational cyclotomic representation of dimension four with each reflection sign of dimension two.

### A two-descent bound

The kernel of corestriction on $`\operatorname{Sel}_2(E/F)`$ has dimension at most two. Represent a class by its two squareclasses $`x,x-10`$, using the standard values at the roots and infinity. Both norms are trivial in rational squareclasses. At good primes away from 2 both valuations are even. Over 2 and 5 inertness gives the same parity by the norm condition.

At a ramified place over 7, $`x`$ has even valuation. If $`x-10`$ has positive valuation less than two it has valuation one. Then $`x-17`$ has the same valuation with the same leading unit since $`v(7)=2`$. The remaining factor $`x`$ reduces to the nonsquare 10 modulo 7, which is impossible. If the valuation exceeds two then $`v(x-17)=2`$, forcing $`v(x-10)`$ even. Negative abscissa valuation always has even parity. The argument over 17 interchanges the roles, with the roots 0 and 17 close and the remaining factor reducing to $`-10`$, a nonsquare modulo 17. These parity conditions also hold at the roots by continuity of the Kummer map. The norm then forces the same two even valuations at the remaining simple place over each prime.

Consequently both squareclasses are positive units modulo squares by the class number and the norm. This space has dimension two. Explicit representatives
```math
e_1=t^4-t^3-t+2,\qquad e_2=t^4-t+2
```
have norm one and are independent as units modulo local squares at 2. Indeed $`(e_i^{31}-1)/2\bmod 2`$ gives respectively $`t+1,t^4+t^3+1`$ in the residue field. The test is additive on products and kills squares.

Projection to the product of the two unit classes is injective. To prove it, let the two classes be equal. A local point realizing them at 2 lies in the identity component. Its local trace is divisible by two and all five conjugates have the same component in the group of order two. Thus its component is zero. For a finite nonsingular integral reduction the abscissa is a unit and $`1-10/x`$ is one modulo two but is not one modulo four. It cannot be a square. The remaining possibility is a formal point. Then $`1-10/x`$ and $`1-17/x`$ are both one modulo four since $`v(x)\le-2`$, so $`x`$ is a square times a unit congruent to one modulo four by the curve equation. Both unit bits therefore vanish. The origin also has trivial image. This proves injectivity and the dimension bound.

On $`W^+`$, the trace is the usual trace from $`F`$ to $`\mathbb Q`$. Its mod-two quotient injects into this Selmer kernel. Indeed if $`P=2Q`$ with $`Q\in E(F)`$ and $`P`$ trace zero, then $`\operatorname{Tr}Q`$ is rational two-torsion and subtracting it from $`Q`$ gives a trace-zero preimage. Hence $`W^+`$ has rank exactly two. The two signs have equal rank on the trace-zero representation because the nontrivial characters occur in inverse pairs interchanged by $`c`$. It follows that $`W^-`$ has rank two and $`B,C`$ span it rationally.

### Integral saturation

Write $`H_E`$ for the full canonical logarithmic abscissa height. The shifted coordinate $`z=x-9`$ gives the duplication pair
```math
z^4+146z^2-576z+5329,\qquad 4z^3-292z+288 .
```
At infinity the numerator in homogeneous coordinates is at least the fourth power of the sup norm, by completing the square in the middle terms. Its quartic part contributes the bound for the first coordinate, and the remaining quadratic expression contributes more than the fourth power of the second. For complex coordinates the corresponding lower bound for the maximum of the two forms has factor $`1/16`$. To see this write the forms as $`U,V_0`$. For $`|z|\le 1`$ the constant term of $`U`$ suffices. If $`s=|z|\ge1`$ and both forms have size below $`s^4/16`$, then
```math
U-V_0=(z^2-2z+71)^2,\qquad |z^2-2z+71|<(3/8)s^2 .
```
Thus $`(5/8)s^2<2s+71`$, so $`s<13`$. Taking real parts gives
```math
(\Im z)^2>(5/16)s^2-s+71/2>(3/8)s^2 .
```
But $`|V_0|=4|(z+9)(z-1)(z-8)|\ge4|\Im z|^3>s^4/16`$, a contradiction.

For $`0\ne S\in W^-`$, the trace at 2 over the unramified extension $`L/K`$ puts $`S`$ in the identity component since this prime is inert in $`F`$ and split in $`K`$. Smooth connected reduction at 2 is additive, so $`2S`$ belongs to the formal kernel there, contributing at least $`2\log2`$ to $`h(z(2S))`$. At 5 the component group is killed by two. At 7 and 17 one needs care because the geometric group has order **four**. The primes of $`K`$ over 7 and 17 split completely in $`L`$ by their ideal classes of order dividing two. The residue fields are unchanged from $`\mathbb Q`$, and the multiplicative reduction remains nonsplit. Hence the rational components over the local fields have order two. Thus $`2S`$ reduces nonsingularly everywhere. Subsequent duplication has no finite cancellation, since at a finite integral reduction a common zero of the two forms would give a singular point. The abscissa lies in $`F`$ throughout. The four complex embeddings out of five and the preceding bounds give
```math
4 H_E(S)\ \ge\ 2\log 2-\frac4{15}\log16,\qquad H_E(S)>4/25.
```
The primitive polynomial of $`z(2B)`$ has degree five and coefficient absolute sum $`534289619007073345649<e^{49}`$. Using the Mahler measure upper bound and the coefficient sum bound 6052 for duplication,
```math
H_E(B)<(49/5+3)/4=16/5.
```

The lattice on $`B,C`$ is the orbit of $`B`$ under the full real cyclotomic order $`\mathbb Z[\sigma+\sigma^{-1}]`$ of discriminant 5 acting on $`W^-`$. The two eigenlines are orthogonal since the operator is self-adjoint. If $`a,b`$ are the squared lengths of the corresponding components of $`B`$, the Gram determinant is $`5ab`$. Thus its covolume is at most $`\sqrt5 H_E(B)/2`$. The full lattice has covolume at least $`\pi/25>1/8`$ by disjoint disks of radius half the minimum length. The index is therefore $`<29`$. Since the quotient is a module over the real quadratic order, an inert prime can occur only through at least its square. The candidates are $`2,3,5,11,19`$.

For each candidate $`p`$ use the following reductions. The last column for odd primes gives the multiples of the first nonzero point among $`[n/p]\sigma^j B`$, $`0\le j<5`$, with $`n=\#E(\mathbb F_l)`$ of $`p`$-valuation one. At 2 these are the nonsquare bits of the five abscissae.

| $`p`$ | $`l`$ | $`n`$ | $`t,r`$ | column |
|---:|---:|---:|---|---|
| 2 | 131 | 144 | 5,55 | 0,1,0,1,0 |
| 3 | 839 | 804 | 163,194 | 1,0,1,2,2 |
| 5 | 1489 | 1540 | 430,334 | 1,3,2,1,3 |
| 11 | 1489 | 1540 | 430,334 | 1,8,9,2,2 |
| 19 | 677 | 684 | 209,127 | 1,15,4,4,14 |

Each column and the sum of its two neighboring cyclic shifts have rank two modulo the indicated prime. This excludes divisibility of any nontrivial linear combination mod $`p`$, using the ordinary Kummer homomorphism $`x`$ at 2. We have proved
```math
W^-=\mathbb Z B+\mathbb Z C,\qquad
             [308]D B=(186,573)\pmod {1489}\quad(p=5).               \tag{6}
```

## 4. Identifying the actual Heegner image

Write $`\phi:X_0(N)\to E`$ for the map with multiplier $`c_\phi\in\{1,2\}`$ from [`cassels-period-proof.md`](cassels-period-proof.md). Take the CM form
```math
[38080,-2499,41],\qquad
              \tau=\frac{2499+i\sqrt{119}}{76160}.
```
Write $`y=\phi(\tau)`$ and $`Y=\operatorname{Tr}_{H/L}y`$. The nontrivial element of $`\operatorname{Gal}(H/L)`$ is the class $`h`$ of the ramified prime above 7, with reduced form $`[6,5,6]`$. The conjugate Fricke partner $`[41N,-2499,2]`$ represents the original class times $`h`$. Also $`W_7`$ acts on this CM point as $`h`$, since quotient by the order-seven ideal subgroup multiplies the ideal class by $`h`$ and the reversed 7-orientation is the same. The newform has $`a_7=-1`$, hence $`W_7`$ eigenvalue $`+1`$. The corresponding cusp translation is rational two-torsion or zero. Thus $`2Y=4y`$. The Fricke symmetry makes $`Y`$ anti-invariant modulo torsion, and its trace to $`K`$ is torsion by §2. Let $`\widetilde Y`$ be its representative in $`W^-`$.

### A height bound for the logarithm test

Here are details to keep the separation test independent of numerical degree estimates. Write $`\mathcal F(q)=\sum_{n\ge1}a_n q^n/n`$. The Fourier bound $`|a_n|\le2n`$ gives $`|f(z)|\le 1/(2\pi^2(\Im z)^2)`$. Use the 41472 translates of the full modular fundamental domain. The bottom row $`(c,d)`$ of each translating matrix may be taken with both entries of magnitude $`\le N`$, by lifting a projective row and dividing out its common divisor prime to $`N`$. For $`|\Re z|\le1/2,\ \Im z=y_0\ge\sqrt3/2`$ one has $`|cz+d|\le5Ny_0`$, so the slash transform of $`f`$ has magnitude $`<10^9`$. It is periodic with period $`N`$ and vanishes at infinity. For $`y_0\ge1`$ the bound improves by $`e^{-2\pi(y_0-1)/N}`$ by the disk maximum principle. The area of the target period parallelogram exceeds $`16/25`$ by the two period checks below. Integrating the pullback area gives
```math
\deg\phi \le \frac{(2\pi c_\phi)^2}{16/25}\,
            41472\cdot10^{18}(1+N/(4\pi))<10^{29}.
```

Apply the coefficient argument of [`cubic-trace.md`](cubic-trace.md) §1 with $`j`$ and $`x\circ\phi`$ of degrees $`m=41472`$ and $`d<2\cdot10^{29}`$, respectively. To spell out the estimates, their irreducible bivariate relation has bidegree bounded by $`(d,m)`$. Inside its actual bidegree it is unique up to scalars. For all these monomials the expansions after multiplication by $`q^{d+2m}`$ through
```math
J=2md+d+2m<2\cdot10^{34}
```
detect all relations by the pole-degree bound $`2md`$. There are fewer than $`10^{34}`$ monomials. A common denominator is $`c_\phi^{2m}(2J)!`$. Indeed for $`w=-x/y`$ at infinity the equation
```math
dw/dq=c_\phi \Big(\sum a_n q^{n-1}\Big) g(w),
                    \qquad g\in\mathbb Z[[w]],\quad g(0)=1
```
shows by induction that $`n![q^n]w`$ is integral and divisible by $`c_\phi`$. In $`q^2x=(w/q)^{-2}h(w)`$, $`h\in\mathbb Z[[w]]`$, factor out $`c_\phi`$ from $`w/q`$. Products of positive-degree coefficients of total degree at most $`J`$ cost factorials of total argument at most $`2J`$. Also $`qj`$ is integral.

On $`|q|=1/100`$ both $`|qj|`$ and $`|q^2x|`$ are below 100. For the first use the ordinary $`E_4^3/\Delta`$ expansion, as in [`cubic-trace.md`](cubic-trace.md). For the second,
$`0.009<|\mathcal F(q)|<0.011`$ there and the bound for $`\mathcal F(q)/q-1`$ excludes any further zero in the disk. Use $`x=\wp(c_\phi\mathcal F(q))+9`$. For $`|z|\le0.022`$, the nonprincipal part of the Weierstrass series has magnitude at most $`4|z|\sum_{\lambda\ne0}|\lambda|^{-3}<3`$, grouping the rectangular period lattice in square shells of minimum step $`4/5`$. Thus the scaled functions are holomorphic throughout the disk.

Cauchy's estimate bounds the logarithm of each nonzero cleared entry by
```math
2m\log2+2J\log(2J)+(d+m+J)\log100<4\cdot10^{36}.
```
Taking maximal minors gives a primitive relation of coefficient absolute sum with logarithm $`<10^{71}`$. At the singular modulus the specialized relation cannot vanish identically by absolute irreducibility. The ordinary local root bound and product formula give $`h(x(y))<10^{71}+d\,h(j(\tau))`$ if $`y\ne O`$. Here the singular modulus is integral and $`h(j(\tau))<100`$ by taking reduced forms. The height bound from §3 gives
```math
H_E(y)<10^{72},\qquad H_E(\widetilde Y)<4\cdot10^{72}.
```
The origin case is automatic. The Gram matrix in (6) has trace at most $`5H_E(B)<16`$ and determinant $`>1/64`$. Therefore the integer coefficients of $`\widetilde Y`$ on $`B,C`$ are both smaller than $`10^{39}`$ in magnitude.

### The period comparison

Let $`w`$ be the positive imaginary period length, $`w_+`$ the real period length. The script uses
```math
w=\pi/\operatorname{agm}(\sqrt{17},\sqrt{10}),\qquad
    w_+=\pi/\operatorname{agm}(\sqrt{17},\sqrt7)
```
and checks both lie in $`(4/5,1)`$. For the real embedding, each of $`x(B),x(C)`$ is below $`-20`$. Their positive imaginary logarithm lengths $`u,v`$ are
```math
R_F(-x,10-x,17-x)=
                  \int_{-\infty}^x \frac{dt}{2\sqrt{-t(t-10)(t-17)}}
```
at these two abscissae, where $`R_F`$ is Carlson's symmetric integral. The imaginary logarithms of $`B,C`$ modulo $`w`$ equal these values with appropriate signs.

Let $`s=\Im\mathcal F(e^{2\pi i\tau})`$. The interval check gives
```math
|s-2u+w|<10^{-144},\qquad
       |10^{136}u/w-r_u|,\ |10^{136}v/w-r_v|<1/2
```
for the two integers in [`marked-59-five.cc`](../checks/marked-59-five.cc). The decay $`2\pi\Im\tau>0.000899`$ makes the tail after 420000 terms smaller than $`2^{-525}`$ by summing $`2e^{-0.000899n}`$. The integer lattice with columns
```math
\begin{pmatrix}1&0&0\\0&1&0\\r_u&r_v&10^{136}\end{pmatrix}
```
has no nonzero vector of sup norm at most $`10^{43}`$. The exact check verifies a unimodular change of basis and the row sums of the inverse after the change.

Indeed write $`\widetilde Y=aB+bC`$. Since $`2\widetilde Y=4y`$, we have $`2(\pm a u\pm b v)\equiv4c_\phi s\bmod w`$. Substituting $`2u-w`$ for $`s`$ leaves an error below $`8\cdot10^{-144}`$. The first two lattice coordinates $`\pm2a-8c_\phi,\pm2b`$ have magnitude $`<3\cdot10^{39}`$, and choosing the period multiple from this congruence bounds the last by $`4\cdot10^{39}`$ after rounding. They all vanish, proving
```math
\widetilde Y=\pm4c_\phi B.                     \tag{7}
```

## 5. The descent at five and replay

By (6) and (7), $`D Y`$ is nonzero modulo $`5 E(L)`$. Indeed the reduction group of order 1540 kills every fifth multiple after multiplication by 308, and the torsion ambiguity dies as well. Thus the Kummer class $`D u_1`$ is nonzero. The rank-two rational lower bound and §2 give $`z_1=0`$ and (4). Finally the integral short model
```math
A:\ y^2=x^3-1033753 x-121331448
```
has the point $`(12206961/289,42636851676/4913)`$, nontorsion by Nagell–Lutz. The Kummer dimensions are therefore at least two and one, respectively. Equality proves (1) by descent through $`K/\mathbb Q`$.

The two checks use Python with cypari2, PARI, and a C++20 compiler with FLINT, GMP and MPFR. Run the following in Bash in the [checks directory](../checks/).

```bash
set -euo pipefail
work=$(mktemp -d)
python3 -B marked-59-five.py
g++ -std=c++20 -O2 marked-59-five.cc -o "$work/marked-59-five" -lflint -lgmpxx -lgmp -lmpfr
python3 -B marked-59-five.py --coefficients | "$work/marked-59-five"
```

The first command verifies the field, lattice, reductions, CM labels and logarithm separation. The last uses PARI's elliptic Fourier coefficients and interval arithmetic for the two integrals, the periods and the imaginary CM logarithm. The imported modularity, CM, local duality and multiplier inputs and the use of the classes in §2 remain mathematical proof steps for independent review.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).

The companion calculation is in [`marked-59-five.py`](../checks/marked-59-five.py).
