# Odd reflections and relative real leading coefficients at conductor 389

Let $`E:y^2+y=x^3+x^2-2x`$, $`K=\mathbb Q(i)`$, $`A=E^{(-1)}`$, and let $`H_a/K`$ be the ring class extension of conductor $`2^a`$. Use the fields, generators, CM points and arithmetic results of [`dyadic-tower.md`](dyadic-tower.md). Put
```math
D_a=2^{a-1},\quad
          d_a=\sigma_a^{-1}c,\quad B_a=H_a^{\langle d_a\rangle}
                        \qquad(a\ge2).
```
The term odd refers to the odd exponent of the rotation in this reflection. In particular $`d_aY_a=-Y_a`$. These fields are nested, of degree $`D_a`$ over $`\mathbb Q`$, and $`B_2=\mathbb Q(\sqrt{-2})`$. All are totally imaginary, since complex conjugation is conjugate only to reflections with even exponent. The letter $`B_a`$ here denotes a field throughout.

For $`X`$ equal to $`E,A`$ or another twist, put
```math
\Delta_X(F)=
        \frac{C_X(F)\ \#X(F)_{\rm tors}^2}
        {\Omega_X(F) R_X(F) \prod_{v\ {\rm finite}}c_v(X/F)} .
```
Here $`C_X(F)`$ is the first nonzero Taylor coefficient of the complete finite Euler product at one, $`\Omega_X(F)`$ is the BSD period including $`|{\rm disc}(F)|^{-1/2}`$, and $`R_X(F)`$ uses the full free point lattice with pairing $`[F:\mathbb Q]B_{\rm abs}`$. The absolute pairing has diagonal the canonical limit of the absolute logarithmic $`x`$-height. At a complex place the measure is $`|\omega\wedge\bar\omega|`$, with a minimal differential and the usual finite differential corrections. At real places use the full real period.

## 1. Results and analytic inputs

Both $`E(B_a)`$ and $`A(B_a)`$ have rank $`D_a/2+1`$, no torsion and vanishing two-primary Sha. At each $`a\ge3`$ there are odd positive integers $`s_a\mid J_a`$ such that
```math
\begin{split}
       J_a^2&=(I'_a)_{\rm odd},\\
       \#\ker(1+\epsilon_a:\mathrm{Ш}(X/B_a)\to\mathrm{Ш}(X/B_a))&=s_a^2
                                                     \quad(X=E,A),\\
       J_a,\ s_a&\equiv\pm1\bmod 2^{a-1}.
 \end{split}                                                       \tag{1}
```
The signs in the last line can differ. Here $`\epsilon_a=\sigma_a^{D_a/2}`$ restricts to the involution of $`B_a/B_{a-1}`$, and $`I'_a`$ is the relative minus index over $`H_a`$ defined by
```math
I'_a=[\ker(1+\epsilon_a:E(H_a)\to E(H_a)):
                  \mathbb Z[\Gamma_a](1-\epsilon_a)Y_a]
```
as in the final calculation of §8 of the tower note. The point, group and regulator calculations in §§2–4 use no leading-term formula.

For the analytic claims use two additional inputs.

* Use the low-Selmer-corank formula over $`\mathbb Q`$, Theorem 1.1 of the October 7 exact formula manuscript at https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf , only for the twists $`E^{(-1)},E^{(2)},E^{(-2)}`$. Its height conventions are in (1.1) there.
* Use Cai–Shu–Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Theorem 1.1, https://arxiv.org/html/1408.1733v2 and https://doi.org/10.2140/ant.2014.8.2523 . We derive (8) from that theorem below. The conductor-one formula for odd discriminant in Theorem 2.7 of the low-corank manuscript alone would not suffice here.

Under these inputs the analytic ranks over $`B_a`$ equal the ranks above, using also the base analytic rank two of $`E`$ from [`descent-radii.md`](descent-radii.md). We obtain
```math
\boxed{\begin{split}
    \Delta_E(B_a)&=\Delta_E(\mathbb Q)\,
          \#\mathrm{Ш}(E^{(-2)}/\mathbb Q)\prod_{j=3}^a J_j^2,\\
    \Delta_A(B_a)&=\#\mathrm{Ш}(A/\mathbb Q)\,
          \#\mathrm{Ш}(E^{(2)}/\mathbb Q)\prod_{j=3}^a J_j^2 .
 \end{split}}                                                       \tag{2}
```
In particular $`\mathrm{Ш}(A/B_a)`$ is finite, $`\Delta_A(B_a)`$ is an odd integer, and
```math
\frac{\Delta_A(B_a)}{\#\mathrm{Ш}(A/B_a)}
                          =\prod_{j=3}^a(J_j/s_j)^2 .              \tag{3}
```
This gives the two-primary leading-term formula for the $`A`$-side in unbounded rank. Each new factor on the right is $`1\bmod 2^j`$. There is the same quotient formula on the $`E`$-side with the further factor $`\Delta_E(\mathbb Q)/\#\mathrm{Ш}(E/\mathbb Q)`$ if that latter group is finite. The first line of (2) does not require rationality of $`\Delta_E(\mathbb Q)`$ or finiteness of $`\mathrm{Ш}(E/\mathbb Q)`$.

## 2. The reflection on the integral point lattice

Write $`M_a=E(H_a)`$, $`M=M_1`$, $`U=E(\mathbb Q)`$, and $`P_1=(0,0),P_2=(1,0)`$. The restriction of $`d_a`$ to $`K`$ is $`c`$. Over $`\mathbb Z_2`$ the lattice $`M`$ has a basis $`V,cV,P_1+P_2`$ by the permutation pair and the strict direction in §2 of [`dyadic-tower.md`](dyadic-tower.md), since $`P_1+P_2\equiv W\bmod2`$.

At $`a=2`$ the point $`X_2=(P_1+P_2-Y_2)/2`$ is integral by the rational congruence of that note. It is real, satisfies $`(\sigma_2-1)X_2=Y_2`$ and $`X_2+d_2 X_2=P_1+P_2`$. Thus $`M_2\otimes\mathbb Z_2`$ is free over $`\mathbb Z_2[\langle d_2\rangle]`$ on $`V,X_2`$, by §8 there.

At $`a\ge3`$ write $`D=D_a,\ e=D/2,\ m=e/2,\ d=d_a,\ \sigma=\sigma_a`$. On the quotient by $`M_{a-1}`$, the completed lattice is
```math
(M_a/M_{a-1})\otimes\mathbb Z_2
                      =\mathbb Z_2[x]/(x^e+1)\ \bar X_a
```
by §8 of the tower note, with $`x`$ acting by $`\sigma`$. Since $`cX_a-\sigma^2X_a\in M`$, the reflection sends $`x^j\bar X_a`$ to $`x^{1-j}\bar X_a`$. There are no fixed indices modulo $`e`$, as $`e`$ is even. The two-element orbits, allowing signs from $`x^e=-1`$, form a free module over $`\mathbb Z_2[\langle d\rangle]`$. The quotient is therefore projective there. Induction gives
```math
M_a\otimes\mathbb Z_2
                 \ \text{free over }\mathbb Z_2[\langle d_a\rangle]
                                      \qquad(a\ge2).              \tag{4}
```

Under twist identification over $`H_a`$, the two signs give $`E(B_a),A(B_a)`$. This proves the ranks by $`\operatorname{rank}M_a=D_a+2`$, and torsion-freeness follows from that of $`M_a`$. The two-primary Sha groups restrict to zero over $`H_a`$ by (1) of the tower note. Their kernels of restriction are contained in the first cohomology of the reflection acting on the corresponding points. These groups vanish by (4), also after twisting by the sign. This proves the claimed two-primary vanishing.

## 3. Two projected indices and the relative Sha groups

Keep $`a\ge3`$ and the notation $`D,e,m,d,\sigma`$ of §2. Project the full point lattices of the two signs over $`B_a`$ by $`(1-\epsilon_a)/2`$ inside $`M_a\otimes\mathbb Q`$, obtaining lattices $`\Lambda_+,\Lambda_-`$. Set $`Y^-=(1-\epsilon_a)Y_a/2`$. In each projected lattice space use the following $`m`$ columns.
```math
\begin{array}{ll}
 +:&(\sigma^j-\sigma^{-j})Y^-\quad(1\le j<m),\qquad \sigma^mY^-,\\
 -:&Y^-,\qquad (\sigma^j+\sigma^{-j})Y^-\quad(1\le j<m).
 \end{array}                                                       \tag{5}
```
For the last plus column use $`\sigma^{2m}Y^-=-Y^-`$. The columns have the stated signs since $`dY^-=-Y^-`$. We compute their positive covolume ratios to $`\Lambda_\pm`$.

At two, the image of each sign is the entire corresponding sign of the quotient in §2, by the splitting used in (4). Write
```math
t_j=x^j+x^{1-j},\qquad u_j=x^j-x^{1-j}
                                         \quad(1\le j\le m).
```
These are bases of the two signs in that quotient, suppressing $`\bar X_a`$. The projected $`Y^-`$ has coefficient $`x-1`$. The plus columns in (5) are $`t_{j+1}-t_j`$ followed by $`-t_m`$. The minus columns are $`u_1`$ followed by $`u_{j+1}-u_j`$. Both have unit determinant.

At any odd prime all the projectors are integral. The columns together generate the orbit lattice on $`Y^-`$, by the sums and differences and the relation $`\sigma^e=-1`$ on the projection. This orbit lattice is the one defining $`I'_a`$ at that prime. The operator $`\sigma-\sigma^{-1}`$ is a unit on the primitive group ring $`\mathbb Z_\ell[x]/(x^e+1)`$ for every odd $`\ell`$, since $`x^2-1`$ has no root in common with $`x^e+1\bmod\ell`$. It exchanges the two signs of both the full projected lattice and the column lattice. Hence the odd indices agree. This proves that the two ratios are equal to the same positive odd integer $`J_a`$, and proves the first assertion of (1).

On the odd-primary groups, restriction to $`H_a`$ identifies Sha over $`B_a`$ in the two twists with the two reflection signs. Indeed restriction followed by corestriction multiplies by two and the reverse composition is the sign norm. The relative minus part for $`\epsilon_a`$ over $`H_a`$ is finite of order dividing $`(I'_a)_{\rm odd}^2`$ by the appendix below. The same unit $`\sigma-\sigma^{-1}`$ exchanges its reflection signs, so each has order dividing $`J_a^2`$.

For each odd prime the pairing on this finite primitive group is perfect and alternating. Indeed its projector is self-adjoint for Cassels–Tate. The kernel of the full pairing is divisible, so its projection to this finite summand is zero. Each reflection sign is again an orthogonal summand. Thus the common order of the two signs is a square $`s_a^2`$, with $`s_a\mid J_a`$. At the preceding layer the $`\epsilon_a`$-invariants identify by restriction and corestriction with the old odd-primary group, so these orders multiply in the tower.

For the congruences, work on any odd part of the column quotient or the primitive Sha in one sign. It has the operator $`x+x^{-1}`$, where $`x`$ acts before passage to signs by $`\sigma`$. The operator satisfies the monic real cyclotomic polynomial with roots $`\xi+\xi^{-1}`$ for primitive $`D`$-th roots $`\xi`$, counted once per inversion pair. At an odd prime $`\ell`$ this polynomial is separable modulo $`\ell`$, since the roots of $`x^e+1`$ remain distinct and of order $`D`$. Thus each simple factor has size $`\ell^f`$ with $`\ell^f\equiv\pm1\bmod D`$. This proves the congruence for $`J_a`$. On the Sha group the operator is self-adjoint. The unramified integer ring factors at $`\ell`$ give orthogonal summands, and the trace pairing on each ring is perfect. The original alternating pairing therefore lifts on each summand to an alternating perfect pairing with values in the fraction field modulo the ring. Explicitly use the trace-dual functional of $`b\mapsto\langle bP,Q\rangle`$ and self-adjointness, with two invertible. The elementary divisors there occur in equal pairs, by splitting off successive hyperbolic planes using an element of maximum order. Hence the square root of each such order is itself a power of $`\ell^f`$, proving the congruence for $`s_a`$.

## 4. The real regulator

Write $`H_\chi=B_{\rm abs}(P_\chi,\overline{P_\chi})`$ in the bilinear extension, where
```math
P_\chi=\sum_{j=0}^{D-1}\chi(\sigma)^{-j}\sigma^jY_a
```
for a character of order $`D`$. Products indexed by $`\{\chi,\bar\chi\}`$ use one representative per primitive inversion pair. The point formula for both $`X=E,A`$ is
```math
J_a^2 R_X(B_a)=
                  2^m R_X(B_{a-1})\prod_{\{\chi,\bar\chi\}}H_\chi .
                                                                    \tag{6}
```
To see this, the projection kernel on the full point lattice of either sign is exactly the corresponding old lattice. Projection is orthogonal for the height. Under the change in the relative height normalization, the old determinant acquires $`2^{m+1}`$ because the preceding rank is $`m+1`$.

On $`\mathbb R[x]/(x^e+1)`$ take the standard basis $`1,\ldots,x^{e-1}`$ orthonormal. Map a coefficient vector to its value on $`Y^-`$. A primitive character idempotent has squared norm $`1/e`$, and maps to $`P_\chi/D`$ of squared norm $`H_\chi/D`$ for the height $`D B_{\rm abs}`$, using the Hermitian extensions. Thus the metric multiplier on that line is $`H_\chi/2`$. It is the same on the inverse line. Each reflection sign has one line in each such pair. In the standard metric the columns (5) have Gram determinant $`2^{m-1}`$ in either sign, since each has one singleton and $`m-1`$ disjoint sums or differences. Consequently the projected column determinant for the actual height is $`\frac12\prod H_\chi`$. Multiplying by the old determinant and dividing by the square of the projected index proves (6).

## 5. The real leading coefficients

First consider $`A/\mathbb Q`$. Its rank is one by the anti-invariant rank of $`M`$. Its two-primary Sha restricts to zero over $`K`$. The kernel on the full Weil–Châtelet group is
```math
H^1(\langle c\rangle,A(K))
                    = U/(1+c)M
```
under twist identification. This quotient has order two by the permutation pair in §2 and is generated by $`P_1+P_2`$. This generator is on the nonidentity real component, whereas norms from the complex points are on the identity component. The localization of this cohomology kernel at the real place is therefore injective. Hence $`\mathrm{Ш}(A/\mathbb Q)[2^\infty]=0`$.
For the twists by $`2,-2`$, first take $`F=\mathbb Q(\sqrt{2})`$ or $`\mathbb Q(\sqrt{-2})`$, respectively. Restriction from $`F`$ to $`H_2`$ kills the two-primary Sha of $`E/F`$. In the second case it is already zero by (4). In the first case $`M_2\otimes\mathbb Z_2`$ for the involution $`c`$ is the sum of one permutation pair and two trivial copies, since $`X_2`$ as chosen in §2 is real. Its first cohomology is zero as well. The same decompositions give ranks three and two for $`E/F`$, hence rational twist ranks one and zero.

For each twist the two-primary Sha over $`\mathbb Q`$ now injects into $`U/N_{F/\mathbb Q}E(F)`$ by the same cohomology argument. The norm contains $`2U`$, and for the real field it contains $`P_1+P_2`$ by $`X_2`$. For the imaginary field, real localization forces the class into the identity component. Thus in either case only the class of $`P_2`$ needs to be excluded. At two the norm on $`E(\mathbb Q_2(\sqrt{\pm2}))`$ consists of doubles. Indeed a formal parameter $`u+v\sqrt{\pm2}`$ with $`u`$ even and $`v`$ integral has conjugate sum divisible by four and product divisible by two. The formal law has no quadratic term, so its norm lies at depth at least two over $`\mathbb Q_2`$. This gives doubles by the formal logarithm, with the reduction group of order five contributing no obstruction. The class of $`P_2`$ is nonzero there by §2 of the tower note. Thus both rational twists have trivial two-primary Sha. Thus the low-corank theorem applies to the three rational twists at $`q=2`$. In particular all three base Sha orders in (2) are finite odd integers.

The permutation representation of $`B_a`$ differs from that of $`B_{a-1}`$ by the sum of the inductions of the primitive characters from $`K`$, once per inversion pair. Indeed it is the regular representation of the rotations with $`d`$ acting by inversion on the basis. Twisting by the quadratic character of $`K`$ fixes the new constituents. Artin formalism and the conductor–discriminant formula give
```math
\begin{split}
       L(X/B_a,s)&=L(X/B_{a-1},s)
                      \prod_{\{\chi,\bar\chi\}}L(E/K,\chi,s),\\
       |{\rm disc}(B_a)|/|{\rm disc}(B_{a-1})|
                      &=(4\cdot 2^{2a})^m .
 \end{split}                                                       \tag{7}
```
The character conductor has exponent $`2a`$ at $`1+i`$ by the local unit calculation in §5 of the tower note. Its norm is $`2^{2a}`$, and the factor four comes from $`K`$. All finite Euler factors are included. At the first step $`B_2`$, the two factorizations instead use $`E,E^{(-2)}`$ and $`A,E^{(2)}`$, respectively.

Let $`\mathcal A_E=\int_{E(\mathbb C)}|\omega_E\wedge\bar\omega_E|`$ with the minimal rational differential. For $`a\ge2`$ and every primitive character, Cai–Shu–Tian gives
```math
L(E/K,\chi,1)=0,\qquad
         L'(E/K,\chi,1)=
                 \frac{2\mathcal A_E}{2^{a+1}}H_\chi .            \tag{8}
```
Here $`P_\chi,H_\chi`$ at $`a=2`$ use the definitions of §4 for the unique nontrivial character. We detail the normalization because the ring conductor and field discriminant have a common prime.

**Global factors.** In Theorem 1.1 of Cai–Shu–Tian take $`N=389,\ D=-4,\ c=2^a`$. The level is prime to $`c`$ and split in $`K`$, with $`(N,D)=1`$. Both Heegner conditions hold, the sign is minus and $`\mu(N,D)=0`$. There is no coprimality requirement between $`c`$ and $`D`$. The order has units $`\{\pm1\}`$, so $`u=1`$ and $`u^2\sqrt{|Dc^2|}=2^{a+1}`$. The point above the lattice $`\overline{\mathfrak n}_a^{-1}`$ in §1 of the tower note has precisely their cyclic subgroup for $`\mathfrak n_a`$. Starting the ideal sum there translates its indexing by a class. This contributes a root of unity which cancels in the Hermitian height. Reversing reciprocity interchanges $`\chi,\bar\chi`$, also preserving this height. There is no division by the class number.

For the normalized newform $`f`$, pulling back the differential and integrating gives
```math
\mathcal A_E\deg\phi=8\pi^2(f,f)_{\Gamma_0(N)} ,
```
since $`\phi^*\omega_E=\pm 2\pi i f(z)\,dz`$ and $`|dz\wedge d\bar z|=2\,dx\,dy`$. The height in their elliptic curve formula is the pairing with the dual under the principal polarization, evaluated on the two conjugate sums as in Theorem 1.5. Its diagonal over $`\mathbb Q`$ is the canonical height for $`2[O]`$, given by the $`x`$-height limit. Indeed the Poincaré bundle pulled back along the diagonal gives $`[2]^*\mathcal O([O])\otimes\mathcal O([O])^{-2}`$ up to a constant. The text following (2.4) specifies the relative height over $`K`$, which multiplies this absolute pairing by two, also on points defined over $`H_a`$. This agrees with §2.3 of the low-corank manuscript. Substitution gives (8).

**Local check at two.** In §§3.1 and 3.4 of Cai–Shu–Tian the level exponent is $`n=0`$, the order exponent is $`a>0`$, the base different is trivial and $`|D|_2=1/4`$. The local quadratic character is ramified. The base change of the good representation twisted by the primitive ring character has local $`L`$-factor one because the character is ramified. The place belongs to neither $`\Sigma`$ nor $`\Sigma_D`$. In their Haar convention the torus $`K_2^\times/\mathbb Q_2^\times`$ has volume $`2|D|_2^{1/2}=1`$, where $`K_2=\mathbb Q_2(i)`$ in this paragraph. Its quotient by the image of the local order units has $`2^{a+1}`$ elements. The valuation contributes two and the unit quotient contributes $`2^a`$, from counting units modulo $`2^a`$ in the two integer rings. This local quotient precedes division by the global units.

For an explicit computation put $`U_j=\operatorname{im}((\mathbb Z_2+2^j\mathbb Z_2[i])^\times)`$ in this torus. Use the vertex of the lattice $`\mathbb Z_2+2^a\mathbb Z_2[i]`$, representing the local test vector. Its stabilizer in the torus is $`U_a`$. A unit $`b+di`$ in $`U_j\setminus U_{j+1}`$, $`0\le j<a`$, has $`v_2(d)=j`$ and translates the vertex by distance $`2(a-j)`$. Indeed its multiplication matrix in the basis $`1,2^ai`$ has unit determinant and least entry valuation $`j-a`$. On the other valuation class one can choose the representative with norm of valuation one. Both coefficients are then odd, giving distance $`2a+1`$. Thus the spherical coefficient is constant on each indicated shell. Primitivity means that $`\chi`$ is nontrivial on $`U_{a-1}/U_a`$. By subtraction of subgroup sums the only nonzero character sums are $`1`$ at the identity and $`-1`$ on $`U_{a-1}\setminus U_a`$, in the quotient by $`U_a`$.

Write $`F_j`$ for the normalized spherical matrix coefficient at distance $`j`$. Adjacency on the three-regular tree acts by $`a_2=-2`$, so $`F_0=1,\ 3F_1=-2,\ 2F_2=-2F_1-1`$, giving $`F_2=1/6`$. The unnormalized integral of Proposition 3.12 is therefore $`\beta^0=(5/6)2^{-a-1}`$. The unitary Satake parameters $`\alpha,\alpha^{-1}`$ satisfy $`\alpha^2+\alpha^{-2}=0`$. Hence $`L_2(1,\pi,\mathrm{ad})=8/5`$ and $`L_2(2,1)=4/3`$. The normalization preceding (2.4) gives $`\beta=(6/5)\beta^0=2^{-a-1}`$. The Whittaker and order-volume factors are both one by Proposition 3.11 and maximality of the order in the matrix algebra. In particular $`\beta |D|_2^{-1/2}=2^{-a}`$, exactly the conductor factor of Lemma 3.13. There is no additional ramified-place correction in (8).

**Check at the first nontrivial character.** At $`a=2`$ we have $`P_\chi=2Y_2`$, since $`\sigma_2Y_2=-Y_2`$. The induced representation is the sum of the two rational quadratic characters for $`2,-2`$. Thus (8) becomes
```math
L'(E^{(2)},1)L(E^{(-2)},1)=\mathcal A_E B_{\rm abs}(Y_2,Y_2).
```
The twists by $`b=\pm2`$ have minimal models $`v^2=u^3+b u^2-2b^2u+b^3/4`$. The discriminants are $`b^6\cdot389`$, and at two the singular reduction has type II by the first additive step of Tate's algorithm since $`v_2(b^3/4)=1`$. All finite components are trivial. The real periods are $`\sqrt2`$ times the primitive real and imaginary lengths of $`E`$, respectively, by the differential scaling $`1/\sqrt{|b|}`$ and two real components. Their product is $`\mathcal A_E`$. The low-corank formula and the twist identification of $`Y_2`$ therefore give
```math
[E^{(2)}(\mathbb Q):\mathbb ZY_2]^2
       =\#\mathrm{Ш}(E^{(2)}/\mathbb Q)\ \#\mathrm{Ш}(E^{(-2)}/\mathbb Q).
```
Both sides are odd independently by the two-primary calculation and indivisibility of $`Y_2`$. In particular a stray factor of two in the height or the ramified local factor would contradict the first nontrivial character.

All $`H_\chi`$ are nonzero, since $`(1-\epsilon_a)Y_a\ne0`$ and the rational primitive representation is cyclotomic and irreducible. Thus (8) gives simple zeros. Formula (7) now gives the analytic ranks. For $`E`$, all finite component numbers stay one and the rational minimal differential stays minimal. Indeed the only bad prime is 389 with multiplicative discriminant exponent one, and the fields are unramified there. With $`m`$ new complex places,
```math
\Omega_E(B_a)/\Omega_E(B_{a-1})
                         =(\mathcal A_E/2^{a+1})^m.
```
It follows from (6)–(8) that $`\Delta_E(B_a)/\Delta_E(B_{a-1})=J_a^2`$.

To pass to $`A`$, use the finite-isogeny comparison at two. For clarity, in the present products the rational torsion and two-primary Sha vanish. For a two-power isogeny $`f:P\to Q`$ between products of the relevant Weil restrictions, with product principal polarizations, the finite isogeny Selmer ratio gives
```math
\prod_v\frac{\#\operatorname{coker}(f_v)}{\#\ker(f_v)}
                  =\frac{i(f)}{i(f^t)}
                  =\frac{R_P}{R_Q}.
```
Here $`i`$ denotes the index on free points. The first equality follows from Poitou–Tate for the finite kernels, since the two Sha kernels and the rational torsion terms are trivial. Include all real factors in the local ratios. The second equality is height adjunction. By local change of variables and the product formula the left side is the ratio of the period-times-component products for $`Q`$ and $`P`$. Restriction of scalars uses the inverse square-root field discriminant in the period, the relative height and Shapiro for Sha. Thus the product of period, regulator and finite components agrees on the two sides. This comparison needs no finiteness of the odd-primary part on the $`E`$-side.

The two products for $`a\ge3`$ are
```math
{\rm Res}_{B_a/\mathbb Q} E\times{\rm Res}_{B_{a-1}/\mathbb Q} A,
             \qquad
       {\rm Res}_{B_a/\mathbb Q} A\times{\rm Res}_{B_{a-1}/\mathbb Q} E .
```
To get the isogeny use the permutation lattices over $`\mathbb Z[1/2]`$. The primitive projector $`(1-\epsilon_a)/2`$ splits off the new part, leaving the preceding permutation lattice. On the new part $`\sigma-\sigma^{-1}`$ is invertible after inverting two and interchanges the reflection signs. Match the remaining old summands by exchange. Clearing powers of two in both directions and applying the resulting integral matrices to copies of $`E`$ over $`H_a`$ gives the isogeny by descent. By (7) the analytic products agree, so $`\Delta_A(B_a)/\Delta_A(B_{a-1})=J_a^2`$ as well.

At $`a=2`$ apply the same volume argument to each quadratic restriction and the product of its two rational factors by the sum and difference isogeny. The two-primary groups and torsion are again trivial on both sides. The base factorizations and low-corank equalities prove (2). At odd primes those same isogenies identify the Sha groups on the two sides. Combining with (1) and the old-group restriction at each step gives (3). The congruence for its new factor follows by squaring a unit congruent to $`\pm1\bmod2^{j-1}`$.

The remaining unproved real normalization over $`\mathbb Q`$ appears only in the first line of (2). Comparing the two signs cancels every primitive induced factor in (7), so the second line alone cannot fix it.

## Appendix. Odd-primary divisibility on one primitive factor

We supply the arithmetic bound used in §3. Fix $`a\ge3`$, $`H=H_a`$, $`G=\Gamma_a`$, $`\sigma=\sigma_a`$, and an odd prime $`\ell`$. In this appendix only, plus means fixed by $`c`$. Let $`\chi`$ be primitive and let $`e_0\in\mathbb Z_\ell[G]`$ select the Frobenius orbit of the unordered pair $`\{\chi,\chi^{-1}\}`$. Put
```math
O=\mathbb Z_\ell[\chi(\sigma)+\chi(\sigma)^{-1}],\qquad
 \delta=e_0(\sigma-\sigma^{-1}).
```
As $`\ell\nmid |G|`$, the algebra is étale and
```math
e_0\mathbb Z_\ell[G]=O\oplus\delta O,\qquad
           \delta^2\in O^\times,\qquad c\delta c=-\delta .
```
Indeed the fixed algebra under inversion is $`O`$, unramified, and the difference of the two primitive roots is a unit. This includes both the split and the unramified quadratic case over $`O`$.

The lattice $`(e_0(M_a\otimes\mathbb Z_\ell))^+`$ has rank one over $`O`$ by the rational representation in §8 of the tower note. Write
```math
X=(1-\sigma)Y_a,\qquad e_0X=\ell^t x
```
in it, with $`x`$ a generator. The exponent $`t`$ is finite by the primitive nonvanishing. Indeed $`cX=X`$ and $`1-\sigma`$ is a unit on this factor. It maps the $`d_a`$-minus points isomorphically to the $`c`$-plus points, and likewise for the orbit lattice. On the factor the latter has plus part $`O e_0 X`$. Thus the contribution to $`J_a`$ is $`\#(O/\ell O)^t`$. We show that the plus part of $`e_0\mathrm{Ш}(E/H)[\ell^\infty]`$ has order dividing $`\#(O/\ell O)^{2t}`$. Multiplication by $`\delta`$ exchanges its two signs, so multiplying over factors proves the bound on the full relative minus group.

### Evaluation at a new prime

Choose a precision $`n`$, write $`b=\ell^n,\ R_0=\mathbb Z/b,\ R=O/bO,\ V=E[b]`$. For any finite $`\operatorname{Gal}(H/\mathbb Q)`$-stable $`R_0`$-submodule $`\mathcal T\subset H^1(H,V)`$, every $`c`$-equivariant $`R_0`$-linear map $`u:\mathcal T\to V`$ is evaluation at arithmetic Frobenius at a suitable prime over an inert rational prime $`r\nmid2\ell N`$. The rational Frobenius there acts as $`c`$ on $`H`$ and $`V`$, in particular $`b\mid r+1,a_r`$. A fixed finite list may be excluded.

To prove this, use the argument of §1 of the tower note. The two residual transvections are available over $`H`$ since 389 is unramified in $`H`$, also when $`\ell=389`$. A lift of $`-I\bmod\ell`$ raised to $`\ell^{n-1}`$ gives $`-I`$ on $`V`$, and the image spans the full matrix algebra by reduction and Nakayama. Restriction to $`H(V)`$ stays injective on $`\mathcal T`$ by the central scalar. The joint evaluation image there is stable under the matrix units, hence is two copies of one subgroup of $`\operatorname{Hom}_{R_0}(\mathcal T,R_0)`$. That subgroup has zero annihilator by injectivity, so is the full dual by finite character duality. Realize $`u/2`$ by $`h`$ over $`H(V)`$ and use Chebotarev at $`ch`$ as before. Its square evaluates to $`u`$, using stability for the Galois extension cut out by these homomorphisms.

### Auxiliary derivatives

For a squarefree product $`L`$ of such primes take the ring class field $`H(L)`$ of conductor $`2^a L`$. Its Galois group over $`H`$ is the product of cyclic factors of orders $`r+1`$ for $`r\mid L`$ by the local unit quotient. The order at conductor $`2^a`$ already has units $`\{\pm1\}`$. Each added factor is inertia at its prime, and at two the extra inertia has order at most two by the diagonal class of $`i`$. The other added conductors split locally at each $`r\mid L`$, since an inert prime away from a ring conductor is already rational principal over $`K`$. Let $`\sigma_L`$ be the inverse level ideal class at this conductor. It restricts compatibly. Put
```math
X_L=(1-\sigma_L)\phi(2^a L\tau),\qquad
    B_L=\prod_{r\mid L}\left(\sum_{j=0}^{r} j\gamma_r^j\right)X_L
```
using compatible generators of the auxiliary factors. The same lattice and Fricke calculation as in §1 of the tower note shows $`cX_L=X_L`$. The descending Hecke norms give
```math
(\gamma_r-1)B_L=
            (r+1)\left(\prod_{s\mid L/r}\sum_{j=0}^s j\gamma_s^j\right) X_L
                                  -a_r B_{L/r}\in bE(H(L)),
```
where products here run over prime factors. Thus its Kummer class descends uniquely to $`z_L\in H^1(H,V)`$ by torsion-freeness. Conjugation inverts every auxiliary generator, giving $`cz_L=(-1)^{\omega(L)}z_L`$, with $`\omega(L)`$ the number of prime factors.

Away from $`L`$, $`z_L`$ is Kummer by the unramified argument of the tower note, discarding the possible inertia of order two at the dyadic places by restriction and corestriction. At $`r\mid L`$ use the transverse condition, the kernel of restriction to the totally ramified extension adding $`r`$. The reduction of $`B_L`$ there is divisible by $`b`$ since the sum of the weights is $`r(r+1)/2`$; the good formal group is uniquely $`b`$-divisible. Thus $`z_L`$ satisfies the transverse condition. At such places $`V`$ is trivial. The unramified Kummer condition and transverse condition are complementary isotropic copies of $`V`$ in local cohomology, paired perfectly with one another. They come from scalar characters times $`V`$, the transverse one primitive on inertia, and scalar cup squares vanish for odd $`\ell`$.

For another admissible prime $`r\nmid L`$ the same inertia computation as in §1 of the tower note gives
```math
\partial_r z_{Lr}=c_V\, z_L(\operatorname{Frob}_{r^2}) .
                                                                    \tag{9}
```
Here $`c_V`$ acts on $`V`$, and $`\partial_r`$ evaluates on inertia mapping to $`\gamma_r`$. The old auxiliary extensions split there. The Frobenius reduction of the new neighbor applies to all translates by the old operators, giving the same identity with $`B_L`$ in place of the initial point. It holds as well for any simultaneous translate of the two classes by $`G`$, transported to the chosen place.

### Local conditions on the plus space

Let $`S(L)`$ denote the $`e_0`$-plus Selmer group over $`R`$ using transverse conditions at $`L`$ and Kummer elsewhere. Put $`\kappa_L=b_L e_0z_L`$ with $`b_L=1`$ for even $`\omega(L)`$ and $`b_L=\delta`$ for odd $`\omega(L)`$. At a further prime $`r`$ let $`F_r,T_r`$ denote the $`e_0`$-plus parts of the sums of the unramified and transverse spaces there. Both are free of rank two over $`R`$, perfectly paired. Indeed the places over $`r`$ form a regular $`G`$-set. Transporting to the chosen one describes the finite localization of $`s`$ by the function
```math
y\longmapsto u(ys),\qquad
                         y\in e_0R_0[G]=R\oplus\delta R .
```
For plus $`s`$ its two restrictions take values in $`V^+,V^-`$, respectively, each one coordinate over $`R`$ by unramified trace duality. For the transverse space the two signs reverse because conjugation inverts inertia. The pairing uses the self-adjoint projector $`e_0(1+c)/2`$ and the trace. Every prescribed $`R`$-linear map $`S(L)\to R^2`$ can be realized as this finite localization. Take the two trace functionals on $`S(L)`$ and $`\delta S(L)`$, respectively, to define the equivariant evaluation on their sum. It is stable under $`G,c`$, so the prime choice above applies. In these coordinates (9) gives
```math
\operatorname{loc}_r\kappa_{Lr}
                    =J_{L,r}\operatorname{loc}_r\kappa_L,
                    \qquad J_{L,r}:F_r\xrightarrow{\sim}T_r .       \tag{10}
```
One precomposes the function with multiplication by $`b_{Lr}/b_L`$, an anti-invariant unit, and applies $`c_V`$ to the values.

At $`L=1`$ the point summand $`Rx`$ in $`S(1)`$ splits by self-injectivity of $`R`$, equivalently by finite character duality and the trace pairing. Let $`n>t`$. Send $`x`$ to $`(1,0)`$, and send its complement to the second coordinate by an arbitrary functional $`f`$. The transverse localization of $`\kappa_r`$ has valuation $`t`$ by (10). Reciprocity with $`S(1)`$ makes it annihilate the chosen image, in particular $`(1,0)`$. Indeed the sum of local pairings over $`r`$ is zero, and applying this also to all $`R`$-multiples gives zero for the trace-lifted pairing. In dual coordinates the second entry must now be a unit times $`\ell^t`$, so $`\ell^t f=0`$. The full dual separates points. This kills the complement by $`\ell^t`$ for every $`n>t`$, proving finiteness and the exponent bound for the indicated part of Sha.

### From exponent to order

The finite $`e_0`$-plus part has elementary divisors in pairs $`d_i,d_i`$ over $`O`$ by the pairing argument of §3, which works with $`c`$ in place of $`d_a`$. We have $`d_i\le t`$. Take $`n>2\max(t,1)`$. Initially $`S(1)=R\oplus\bigoplus_i(O/\ell^{d_i}O)^2`$ and $`\kappa_1`$ has free coefficient of valuation $`t`$.

Suppose $`S(L)`$ has the free summand and remaining pairs, of maximum length $`d'`$, and the free coefficient of $`\kappa_L`$ has valuation $`v\le t`$. At a new prime send the free generator to $`(1,0)`$, one length-$`d'`$ generator to $`(0,\ell^{n-d'})`$ and the rest to zero. Denote the image by $`B'\subset F_r`$. Allowing both conditions at $`r`$, the localization image in $`F_r\oplus T_r`$ is its own annihilator by Poitou–Tate and self-duality away from $`r`$. Thus it projects to $`(B')^\perp\subset T_r`$, and modulo $`B'`$ is a graph into $`F_r/B'\simeq((B')^\perp)^*`$. The form of the graph is alternating since the local pairing on the direct sum is symmetric and two is invertible. Here $`(B')^\perp`$ is cyclic, so the graph map vanishes. Consequently
```math
\operatorname{loc}_r S(Lr)=(B')^\perp .
```
This works at each smaller precision $`j\le n`$ on taking the subgroups killed by $`\ell^j`$. Indeed these identify with the corresponding smaller Selmer groups by absence of global $`\ell`$-torsion, pullback of Kummer conditions and the two character coordinates at the auxiliary places. At that precision the two images have lengths $`j+\min(j,d')`$ and $`j-\min(j,d')`$. Since the two global groups have the same localization kernel, the lengths of their $`\ell^j`$-torsion differ by $`2\min(j,d')`$. These lengths determine the elementary divisors. Exactly one pair of length $`d'`$ is removed.

The finite localization of $`\kappa_L`$ has valuation $`v`$ since torsion contributions have valuation at least $`n-d'>t`$. Its transverse successor has the same valuation by (10). The image $`(B')^\perp`$ has length $`n-d'`$, larger than all remaining torsion lengths, so the new free generator maps to a generator there, of valuation $`d'`$. Thus $`v\ge d'`$ and the new free coefficient has valuation $`v-d'`$. Repeating gives $`\sum_i d_i\le t`$, as required.
