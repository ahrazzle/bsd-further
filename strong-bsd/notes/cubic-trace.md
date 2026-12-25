# An unramified cubic trace, the primary group at three, and a rank-two formula

This is a companion to [`tame-quintic.md`](tame-quintic.md). It uses the same normalization of the height, regulator, full period, component factors and uncompleted leading term. Let
```math
\begin{aligned}
 E &: y^2=x^3+x^2-25x+39,\qquad C=E^{(-247)},\\
 k &= \mathbb Q(r),\qquad r=\sqrt{-247},\\
 F &=\mathbb Q(t),\qquad t^3+t-3=0,\qquad L=Fk,
 \end{aligned}
```
where $`t`$ is the real root. The fields here are different from those of the quintic comparison. The claims are
```math
\begin{gathered}
   \mathrm{Ш}(E/\mathbb Q)[3^\infty]=0,\qquad
   \operatorname{rank}E(F)=3,\qquad
   \mathrm{Ш}(E/F)\simeq\mathrm{Ш}(E/\mathbb Q),\qquad M_{E,F}=M_E,\\
   \operatorname{ord}_{s=1}L(C/F,s)=\operatorname{rank}C(F)=2,\qquad
   M_{C,F}=M_C=16,\qquad \mathrm{Ш}(C/F)=\mathrm{Ш}(C/\mathbb Q)=0 .
 \end{gathered}
```
Here $`M_{X,F}`$ denotes $`C_{X,F}/(\Omega_{X,F}R_{X,F})`$, with $`C_{X,F}`$ the first nonzero Taylor coefficient and the field omitted for $`\mathbb Q`$. Both component products for $`C`$ are 64 and both torsion orders are two. Thus its arithmetic and analytic formulas agree in full.

First we give an alternative algebraic bound for the height of a CM point on this $`E`$. It works for both companion calculations and avoids using the primitive character Gross–Zagier formula to identify the points. That formula is used later for the analytic comparison. The new finite certificates are [`cubic-trace.py`](../checks/cubic-trace.py) and [`cubic-log.cc`](../checks/cubic-log.cc). The latter includes the interval routines of [`tame-log.cc`](../checks/tame-log.cc).

## 1. A modular degree and a height bound

Let $`\phi:X_0(1088)\to E`$ be the optimal parametrization of differential multiplier one up to sign and with infinity mapping to the origin, as verified in [`tame-quintic.md`](tame-quintic.md) §1. We first check
```math
\deg\phi=192 .                       \tag{1}
```

The periods are rectangular with real and imaginary lengths $`\omega_1,\omega_2`$ both greater than one. As the homology map is onto, taking the real and imaginary parts of $`\mathcal F(z)=\sum_{n\ge1}(a_n/n)e^{2\pi i n z}`$ on paths and dividing by those lengths gives the two primitive integral cohomology symbols, up to independent signs. In fact the script computes the two one-dimensional eigenspaces in the full modular-symbol space, for the two conjugation signs and the eigenvalues at $`2,3,5`$. It takes the primitive lattice on closed paths in each. Write $`s_+,s_-`$ for these symbols.

Enumerate the cosets of $`\Gamma_0(1088)`$ by the 1728 projective bottom rows modulo 1088, lifting each to a matrix $`\gamma\in\operatorname{SL}_2(\mathbb Z)`$. For the two paths from $`\gamma\infty`$ to $`\gamma 0,\gamma 1`$, respectively, take the determinant of the two columns of symbol values. The absolute value of the sum of these determinants is 1152.

Indeed the images of the ideal triangle $`(\infty,0,1)`$ give the Farey triangulation, and each oriented triangle is counted three times, with its three cyclic choices of first vertex. There are no elliptic stabilizers since the level is divisible by four and even. On each triangle lift the map to the universal cover of $`E(\mathbb C)`$ and straighten it by the affine map on the three vertex values in a topological triangle parametrization compatible on edges. The lifts on shared edges differ by translations by periods, so the homotopies agree in the torus. The normalized signed area of each affine triangle is half its determinant up to the common orientation choice. Summation computes the topological degree, proving (1).

### A bound for the equation of $`j`$ and $`x`$

On $`X_0(1088)`$ the functions $`j`$ and $`x=x_E\circ\phi`$ have degrees $`m=1728`$ and $`d=384`$. They satisfy an irreducible relation $`P(j,x)=0`$ over $`\mathbb Q`$, absolutely irreducible because the modular curve is geometrically irreducible. Its actual bidegree $`(d_0,m_0)`$ is bounded by $`(d,m)`$, by projection of the image to the two factors. There is a unique relation up to scalars among monomials $`j^a x^b`$ with $`0\le a\le d_0,\ 0\le b\le m_0`$, since the image has principal defining ideal.

For each such monomial take the coefficients through degree
```math
J=2md+d+2m=1330944
```
after multiplication by $`q^{d+2m}`$ at infinity. These rows of coefficients suffice to detect the relation. Otherwise a nonzero rational function of pole degree at most $`d_0m+m_0d\le2md`$ would vanish at infinity to order greater than $`2md`$. There are at most $`(m+1)(d+1)=665665`$ monomials.

All the coefficient entries become integral on multiplying by $`(2J)!`$. For $`j`$ this follows from the integral expansion of $`qj`$. For the elliptic coordinate, use the integral formal parameter $`w=-x/y`$ at the origin. The normalized differential gives
```math
\frac{dw}{dq}=\left(\sum_{n\ge1}a_n q^{n-1}\right)g(w),
                         \qquad g\in\mathbb Z[[w]],\quad g(0)=\pm1 .
```
The series $`w`$ has zero constant term, and $`n![q^n]w`$ is an integer by induction, using the multinomial coefficients for products. Moreover $`x=w^{-2}h(w)`$ with $`h\in\mathbb Z[[w]]`$. In $`q^2x=(w/q)^{-2}h(w)`$ the constant term of $`w/q`$ is a unit. Products contributing degree $`j'\le J`$ involve coefficients with denominators dividing products of factorials of total argument at most $`2j'`$, since a positive-degree $`i`$ factor from $`w/q`$ costs at most $`(i+1)!`$. This proves the assertion also for arbitrary powers of $`q^2x`$.

On the circle $`|q|=1/100`$ we have $`|qj|<100`$ and $`|q^2 x|<100`$. For the former use
```math
qj=\left(1+240\sum_{n\ge1}\frac{n^3 q^n}{1-q^n}\right)^3
                                    \prod_{n\ge1}(1-q^n)^{-24}.
```
At radius $`\rho=1/100`$ the sum without 240 is bounded by $`\rho(1+4\rho+\rho^2)/(1-\rho)^5<0.012`$ and the product by $`\exp(24\rho/(1-\rho)^2)<1.3`$. For the second inequality, $`|a_n|\le2n`$ gives $`0.009<|\mathcal F(q)|<0.011`$, with no additional zero inside the circle. In the period lattice one has $`x=\wp(\mathcal F(q))-1/3`$. For $`0<|z|<0.011`$ the nonprincipal part of $`\wp(z)`$ has magnitude at most $`4|z|\sum_{\lambda\ne0}|\lambda|^{-3}\le32|z|\zeta(2)<1`$ by grouping rectangular lattice points in square shells. The bound follows, and $`q^2x`$ is holomorphic throughout the disk.

Cauchy's bound now places the logarithm of every absolute cleared coefficient, when nonzero, below
```math
2J\log(2J)+(d+m+J)\log100<47000000 .
```
Taking maximal minors of an independent set of rows gives an integral relation with
$`\log\|P\|_1<4\cdot10^{13}`$, by the determinant expansion and the column count. Here the norm is the sum of absolute coefficients. This argument only bounds the size of the relation. It does not require constructing the matrix.

### Application to the points

For finite $`j_0`$ the specialized polynomial $`P(j_0,X)`$ cannot vanish identically, by absolute irreducibility. At any finite root $`x_0`$ the ordinary local polynomial root bound and the product formula on the specialized leading coefficient give
```math
h(x_0)\le\log\|P\|_1+d\,h(j_0).
```
Indeed at a place where $`|x_0|>1`$ one may divide the equation by $`x_0^{e-1}`$ for the actual specialized degree $`e`$, using the maximum at finite places and the coefficient sum at infinite places. The leading coefficient itself satisfies the same bound at all other places.

At a CM point of order discriminant $`\Delta`$ with $`|\Delta|\le18271`$, the singular modulus is integral. Each conjugate has a reduced representative with imaginary part between $`\sqrt3/2`$ and $`\sqrt{|\Delta|}/2`$, so the preceding bound on $`qj`$ gives $`h(j_0)<500`$. By the elementary duplication upper bound of [`tame-quintic.md`](tame-quintic.md) §2 we conclude that every such CM point has image $`Z`$ on $`E`$ satisfying
```math
H(Z)<5\cdot10^{13}.              \tag{2}
```
The bound is automatic at the origin. A sum of $`h`$ conjugates has height at most $`h^2H(Z)`$ by Cauchy–Schwarz.

For the quintic trace of fourteen conjugates this gives $`H(Y_{11})<10^{16}`$. The smaller eigenvalue of its anti-lattice Gram matrix exceeds $`1/252`$ as proved there. Hence both coordinates have absolute value below $`2\cdot10^9`$. In the same logarithm comparison the first two lattice entries are then bounded by $`2\cdot10^9+1`$ and the third by $`2\cdot10^9+2`$. These are still below the certified $`10^{10}`$ cutoff.

There is even an arithmetic way to see that the conductor-one trace is torsion for both quadratic fields used with $`E`$. With $`z_1`$ as in [`tame-quintic.md`](tame-quintic.md) §6 its Kummer class has minus sign at every odd prime. If nonzero, choose an auxiliary prime where it and a nonzero plus rational point class evaluate nontrivially. Pairing the latter with $`z_q`$ by (11) of that note gives exactly one nonzero local contribution, impossible. The residual image and local hypotheses are verified there for $`K=\mathbb Q(\sqrt{-151})`$ and are the same for $`k`$ here. Thus the trace is divisible modulo torsion by every odd prime and has zero free class. These observations permit the arithmetic identifications without a nontrivial-character height input.

## 2. The cubic lattice and its point

The cubic polynomial is irreducible with discriminant $`-247`$, and its real field has signature $`(1,1)`$ and class number one. Both 2 and 17 are inert in $`F`$ and split in $`k`$. The splitting field $`L`$ has dihedral group of order six. The subgroup $`G=\operatorname{Gal}(L/k)`$ has order three. Its generator and the reflection $`c`$ are given by
```math
\sigma(t)=\frac{-t-r/(3t^2+1)}{2},\qquad
                   \sigma(r)=r,\quad c(t)=t,\quad c(r)=-r .
```
These formulas follow by factoring the cubic over a root and using the discriminant. The only ramified rational primes are 13 and 19, each with inertia a reflection, so $`L/k`$ is unramified. The class group of $`k`$ is cyclic of order six generated by the form of norm two. In particular $`L`$ is the degree-three subfield of its Hilbert class field.

The residual image arguments of [`tame-quintic.md`](tame-quintic.md) §6 continue to hold. The only point needing extra attention is the prime three for $`E/L`$. The full $`\operatorname{GL}_2(\mathbb F_3)`$ has abelianization of order two by the determinant. Any nontrivial common quotient with the group of $`L/\mathbb Q`$ would yield its quadratic field $`\mathbb Q(\sqrt{-3})`$, which differs from $`k`$. Thus restriction to $`L`$ retains the full image there. At every odd prime there is no point torsion over $`L`$. As in the quintic case the only nonzero torsion point is $`(3,0)`$, since neither $`\sqrt{17}`$ nor $`\sqrt8`$ belongs to $`L`$.

The same two-isogeny bound as in [`tame-quintic.md`](tame-quintic.md) §2 yields
```math
\dim_{\mathbb F_2}\operatorname{Sel}_2(E/F)
                                             \le 3+2-1=4 .
```
In the first squareclass space the possibilities come from the sign, the fundamental unit and 2. In the second the real sign must be positive. A positive fundamental unit is excluded from the even-valuation subspace at two by the seventh-power test modulo four, with 17 itself equal to one modulo four. Indeed a unit square is killed modulo four by the seventh power since the residue group has order seven. The script certifies the class and unit data. This gives dimension at most two for the second space as before.

Define
```math
B_0=(x,r y),\qquad
       x=-\frac{2441t^2+2978t+5526}{247},\qquad
       y=\frac{216-107x}{247}.                                   \tag{3}
```
Its three conjugates are distinct and on the line of ordinate $`r(216-107x)/247`$, so their group sum is zero. This anti-point has nonzero ordinate and is nontorsion. With $`W`$ the trace-zero lattice in $`E(L)`$ as before, we obtain a two-dimensional rational cyclotomic subrepresentation and one additional $`F`$-rational dimension. Since $`E(\mathbb Q)`$ has rank two, the upper bound proves
```math
\operatorname{rank}E(F)=3,\quad
          \operatorname{rank} W=2,\quad
          \operatorname{rank}W^-=1,\quad \mathrm{Ш}(E/F)[2^\infty]=0 .
```

For every nonzero $`S\in W^-`$, choose the unique actual trace-zero representative. At two all four components are rational over the residue field of $`\mathbb Q_2`$. The trace-zero condition with group order three forces reduction to the identity component. Thus the same shifted duplication lower bound as in [`tame-quintic.md`](tame-quintic.md) §2 gives $`H(S)\ge h(x(S)-2)-(\log2)/3`$, also for doubles.

The prime 3 is inert in $`k`$ and splits over $`k`$ in $`L`$, by the principal ideal $`(3)`$. At a place with decomposition group generated by $`c`$, the reduction of $`S`$ lies in the anti-subgroup of $`E(\mathbb F_9)`$, of order $`3+1+a_3=2`$ by quadratic twisting. Hence $`2S`$ is in the formal kernel there. This place has degree two in a degree-six field and gives
```math
4H(S)\ge\frac{2\log3-\log2}{3}>\frac12 .
```
On the other hand the primitive cubic of $`x`$ in (3) is
$`247X^3+11696X^2-52399X+56289`$. Its coefficient sum and the unshifted duplication bound give $`H(B_0)<(\log121000+\log832)/3<7`$. Thus if $`B_0=b B_*`$ for a generator of $`W^-`$, then $`|b|<8`$.

At the prime 89 take $`r\equiv38,\ t\equiv51`$, with successive conjugate roots $`61,66`$. Direct reduction gives
```math
[32](\sigma+2\sigma^2)B_0=(35,30)\quad\bmod89,
                          \qquad \#E(\mathbb F_{89})=96 .          \tag{4}
```
This excludes three from $`b`$. For the remaining candidates the script takes the difference of the point at two distinct conjugate roots, killing any torsion ambiguity. The following table gives the candidate, reduction prime, group order and resulting point after multiplication by the order divided by the candidate.
```math
\begin{array}{r|r|r|c}
  2&227&242&(3,0)\\
  5&71&80&(41,65)\\
  7&251&280&(63,236)
 \end{array}
```
Thus all are excluded and $`W^-=\mathbb Z B_0`$.

## 3. Equality with the CM trace

The Hilbert class field trace to $`L`$ has two terms. Use the two oriented forms $`[1088j,b,C']`$ of discriminant $`-247`$ with
```math
(j,b,C')=(2,-131,2),(16,-8835,1121).
```
They have the same residue of $`b`$ modulo 2176 and represent the classes of exponents 5 and 2 on the generator in §2. Each partner $`[1088C',b,j]`$ under conjugation and Fricke represents the same class. This checks the coset giving an anti-invariant trace $`Y_1`$ modulo torsion. Its full norm is torsion as in §1. Write this trace modulo torsion as $`a B_0`$. Inequality (2) and the rank-one lower bound give
```math
|a|<5\cdot10^7 .
```

At our real embedding $`x<-51`$. Let $`U`$ be the positive imaginary elliptic integral $`R_F(e_1-x,e_2-x,e_3-x)`$ with the roots and normalization of [`tame-quintic.md`](tame-quintic.md) §3. Let $`Z_0`$ be the sum over the two forms of the imaginary parts of
```math
\mathcal F\left(\frac{-b+i\sqrt{247}}{2176j}\right).
```
Each class is taken once. The interval program proves
```math
|Z_0+U-\omega_2|<10^{-29},\qquad
   \left|10^{25}U/\omega_2-1311391194025319132604809\right|<1/2 .
```
For each series $`1800j`$ terms suffice since the decay exceeds $`0.045/j`$, making the tail less than $`2^{-104}`$. The real torsion point has zero imaginary logarithm modulo $`\omega_2`$. Hence up to the sign of $`U`$ we have $`Z_0\equiv aU\bmod\omega_2`$.

For $`b'=1311391194025319132604809`$ the lattice with columns $`(1,b')^{\mathsf t},(0,10^{25})^{\mathsf t}`$ has no nonzero vector of sup norm at most $`10^{11}`$. The script verifies this by a unimodular basis and the inverse row sums. The comparison just made gives a vector with first coordinate $`1\pm a`$ and second coordinate bounded by $`(1+|a|)/2+10^{-4}`$, using $`\omega_2>1`$. It must be zero. Therefore
```math
Y_1=\pm B_0\quad\bmod\mathrm{torsion}.      \tag{5}
```

## 4. The group at three and the remaining augmentation parts

A nonzero rational twist class is supplied by the point
```math
R_C=\left(\frac{3209735061871}{449991369},
             \frac{5556799127818123640}{9545666910597}\right)
      \quad\text{on}\quad
 C:\ y^2=x^3-247x^2-25\cdot247^2x-39\cdot247^3 .
```
At 37 the group has order 30 and $`[10]R_C=(29,27)`$ in the reduction. In particular $`R_C`$ gives a nonzero minus class $`R`$ over $`k`$ modulo three, by the twist identification and the quadratic norm identity.

For clarity here is the application of [`tame-quintic.md`](tame-quintic.md) §§6–7 in this unramified situation. Use the classes $`z_n`$ traced from the Hilbert class field to $`k`$, and the classes $`z_{L,n}`$ traced from the same field to $`L`$. In both cases the initial conductor is one. Thus
```math
\operatorname{Cor}_{L/k}z_{L,n}=z_n
```
by transitivity without any split-prime factor. Conjugation gives $`cz_n=-(-1)^{\omega(n)}z_n`$ on the base. Equation (11) of that note applies at every auxiliary inert prime with $`q\equiv-1`$ and $`a_q\equiv0\bmod\ell`$ obtained by its simultaneous evaluation lemma. All base primes at such $`q`$ split in $`L/k`$ and the other ring class extensions of conductor prime to $`q`$. The residual image check in §2 and unramifiedness of $`L/k`$ verify the additional hypotheses. Local point conditions descend under $`L/k`$ as in §6 of that note, including at 3, so restriction identifies $`\operatorname{Sel}_3(E/k)`$ with the $`G`$-invariants in $`\operatorname{Sel}_3(E/L)`$.

In characteristic three put $`v=\sigma-1`$, so $`N_G=v^2`$, and let $`Y=z_{L,1}`$. Then $`v^2Y=0`$ and $`vY\ne0`$ by (4) and (5), since $`\sigma+2\sigma^2=-\sigma v`$. The invariant class $`vY`$ is plus under $`c`$. Write $`P_0`$ for its descent to $`k`$. Choose an auxiliary $`q`$ at which $`P_0`$ and $`R`$ both evaluate nontrivially. If $`z_q=0`$, then $`N_G z_{L,q}=0`$, and $`v z_{L,q}`$ descends to $`k`$, finite away from $`q`$. Its singular value at $`q`$ is $`\Phi_q^{-1}`$ times the finite evaluation of $`P_0`$, by the transported local relation. This is a nonzero plus vector and pairs nontrivially with $`R`$, contradicting reciprocity.

Consequently $`z_q`$ is a nonzero plus Selmer class since $`z_1=0`$. For a nonzero minus class vanishing at $`q`$ choose an auxiliary $`p`$ where it and $`z_q`$ both evaluate nontrivially. Pairing with $`z_{qp}`$ contradicts reciprocity. This bounds the minus dimension by one. Choosing $`p`$ with $`z_q(p)\ne0`$ makes $`z_{qp}`$ a nonzero minus class, singular at $`p`$. A nonzero plus Selmer class vanishing at $`q,p`$ could be evaluated nontrivially together with $`z_{qp}`$ at a third auxiliary prime. Pairing with the three-prime class gives the same contradiction. Thus the plus dimension is at most two. The known point ranks exhaust these dimensions, proving
```math
\operatorname{rank}C(\mathbb Q)=1,\qquad
     \operatorname{Sel}_3(E/k)=E(k)/3,\qquad
     \mathrm{Ш}(E/k)[3^\infty]=0 .                                     \tag{6}
```

For any odd prime $`\ell`$, let $`S=\operatorname{Sel}_\ell(E/L)`$, $`Y=z_{L,1}`$ and $`U=\mathbb F_\ell[G]Y`$. This span has dimension two and sole relation $`N_GY=0`$, by (4) at three and the basis $`W^-=\mathbb Z B_0`$ away from three since $`\sigma-\sigma^{-1}`$ has absolute determinant three on the augmentation module. The argument for (15) in [`tame-quintic.md`](tame-quintic.md) uses only the sole relation, the minus sign of $`Y`$, the unramified evaluation lemma and the transported local relation. It gives
```math
vS^+\subset U
```
with three terms in the sum there. In particular away from three the augmentation part of $`S`$ consists of point classes, by the invertibility of both $`v`$ and $`\sigma-\sigma^{-1}`$ on that part.

At three set $`D=E(L)/3\subset S`$ of dimension five. By (6), $`S^G=D^G`$ has dimension three. A lift of $`P_0`$ in the 3-adic base point lattice satisfies
```math
\widetilde P_0=v\widetilde Y+3T,\qquad
                       N_G T=\widetilde P_0 ,
```
where $`\widetilde Y`$ is the trace-zero representative of (5). Thus the Jordan blocks of $`v`$ on $`D`$ have sizes $`3,1,1`$, and $`vD=U`$ by dimension inside $`W/3W`$. Consequently $`S^+\subset D`$, and $`S/D`$ is all minus with trivial $`G`$-action. The injection $`s\bmod D\mapsto vs\bmod vD`$ lands in the plus part of the norm kernel on $`D/vD`$. This has dimension one, because the size-three block has both its top and its socle plus, leaving one invariant line of each sign. A divisible subgroup of the 3-primary Sha would now have rank one with trivial $`G`$-action on its Tate module, impossible by norm to (6). The finite 3-primary alternating pairing rules out dimension one. Therefore
```math
\mathrm{Ш}(E/L)[3^\infty]=0 .           \tag{7}
```

## 5. The rational twist, including its exact real coefficient

The displayed equation of $`C`$ is minimal, of conductor $`66377792=1088\cdot247^2`$, with sign $`-1`$ and component numbers $`4,4,1,4`$ at $`2,13,17,19`$. Its connected and imaginary periods are obtained by scaling the lattice by $`1/\sqrt{-247}`$, giving full real period $`2\omega_2/\sqrt{247}`$. With the Mellin integral and character $`(m/247)`$ as in [`tame-quintic.md`](tame-quintic.md) §4 the interval program proves
```math
0.135<\Omega_C<0.136,\qquad 48.4<L'(C,1)<48.6 .
```
The decay $`\theta=2\pi/\sqrt{66377792}>1/1300`$ and $`J=26000`$ terms give the derivative tail bound $`4e^{-J\theta}/(J\theta(1-e^{-\theta}))<2^{-20}`$. Thus $`C`$ has analytic rank one.

The height of $`R_C`$ is between 22.2 and 22.5. The certificate gives $`1428<h_x(8R)<1430`$ on the original $`E`$, and the unshifted duplication bounds in [`tame-quintic.md`](tame-quintic.md) §4 apply since 2 splits and 17 is unramified. For any nontorsion rational twist point $`S`$ viewed on $`E(k)`$, the point $`2S`$ is in the formal kernel at both ramified primes 13 and 19 by the anti-sign and good reduction. Thus $`4H(S)\ge\log247-(\log128)/3>3.8`$. The free index of $`R_C`$ is less than five. It is prime to three by the reduction at 37. In the shifted coordinate $`X=x+741`$ on $`C`$, its isogeny squareclass is 247 and that of the rational torsion point is 2, excluding divisibility by two modulo torsion. Hence $`R_C`$ generates the full free group.

### Two-descent

In the shifted coordinate the model and its two-isogenous quotient are
```math
\begin{aligned}
 C &: y^2=X^3-2470X^2+8\cdot247^2 X,\\
 C'&: y^2=X^3+4940X^2+68\cdot247^2 X .
 \end{aligned}
```
The first target has positive squareclasses supported at $`2,13,19`$. At two every class has odd unit part $`1`$ or $`7\bmod8`$. To see this use $`-247\equiv1\bmod8`$, so the local equation can be taken to be $`y^2=X^3+10X^2+8X`$. Replacing $`X`$ by $`8/X`$ by translation with the order-two point preserves the allowed odd unit part, and allows $`v_2(X)\le1`$. For negative valuation the leading term forces even valuation and unit part 1. For valuation zero the cubic is $`X+2\bmod8`$ and forces 7. For $`X=2u`$ with $`u`$ odd, the cubic is $`8u(u^2+5u+2)`$. If $`u\equiv5\bmod8`$ it has odd valuation. If $`u\equiv3\bmod8`$, the valuation is four but the unit part is 3 or 7. This proves the claim, including the exceptional torsion class. Since $`13,19`$ are 5 and 3 modulo eight, the dimension is at most two, from 2 and 247.

For the second target the support is $`2,13,17,19`$ and the sign. At each $`p=13,19`$ the first-coordinate class must be a square. For valuation below one or above one the leading or linear term gives this, since 17 is square at both primes. For valuation one, write $`X=247u`$. The quadratic $`u^2+20u+68`$ has nonsquare discriminant 128 at each prime, so the cubic has odd valuation. Thus both 13 and 19 are absent from the global class. At 13 the sign is square and 2 nonsquare, excluding 2. At 19 the sign is nonsquare, excluding the negative sign. This leaves at most one dimension from 17. The two-isogeny exact sequence gives $`\dim\operatorname{Sel}_2(C/\mathbb Q)\le2+1-1=2`$, exhausted by the point rank and torsion. Therefore $`\mathrm{Ш}(C/\mathbb Q)[2^\infty]=0`$.

### A nonzero conductor-one calibration

Use $`k'=\mathbb Q(\sqrt{-127})`$, in which all four level primes of $`C`$ split. The plus symbol of §1, oriented as in [`tame-quintic.md`](tame-quintic.md), gives the exact value
```math
\frac{L(E^{(31369)},1)}{\Omega_{E^{(31369)}}}
            =\sum_{a=1}^{15684}(a/31369)\,s_+(a/31369)=64,
                    \qquad 31369=247\cdot127 .
```
The conductor-one parametrization for $`C`$ has multiplier one up to sign by the same translation construction, now with the primitive quadratic character modulo 247. In that construction multiplication by a square modulo 247 permutes the translates, and the Gauss sum is $`\pm\sqrt{-247}`$. The positive fundamental twist in the displayed central value is coprime to 1088 and one modulo eight, giving period $`2\omega_1/\sqrt{31369}`$.

Applying the split conductor-one Gross–Zagier equality of [`tame-quintic.md`](tame-quintic.md) §1 gives, for the conductor-one trace $`P_{k'}`$ on $`C`$,
```math
\frac{H(P_{k'})}{H(R_C)}
                      =64\frac{L'(C,1)}{\Omega_C H(R_C)}
                      =64 M_C .
```
It is a half-integer square because the trace is plus under conjugation modulo torsion, and its rational trace is twice the free class. The bounds above put it strictly between $`31.5^2`$ and $`32.5^2`$. Hence it equals $`32^2`$ and $`M_C=16`$. The rational trace is $`\pm64R_C`$ modulo torsion, so the CM trace is primitive at every odd prime. The rank-one descent of [`tame-quintic.md`](tame-quintic.md) §7 applies verbatim. The residual image is unchanged by the quadratic twist up to scalar signs, there is multiplicative type $`I_1`$ at 17, and all geometric component orders at the bad primes are powers of two. Thus every odd primary group on $`C/\mathbb Q`$ vanishes. Together with the two-descent this proves
```math
\mathrm{Ш}(C/\mathbb Q)=0,\qquad M_C=16 .     \tag{8}
```

## 6. Exact comparison over the cubic field

At odd primes away from three the augmentation argument in §4 and the norm identities identify the primary groups over $`F`$ with the respective rational groups. At three use (7). At two the $`E`$-groups vanish by §2, and multiplication by $`\sigma-\sigma^{-1}`$ on the complementary permutation module intertwines the restrictions of scalars for $`E`$ and $`C`$ after inverting three. As in [`tame-quintic.md`](tame-quintic.md) §8 this identifies their complementary 2-primary Sha groups. Using (8) gives
```math
\mathrm{Ш}(E/F)\simeq\mathrm{Ш}(E/\mathbb Q),\qquad
                 \mathrm{Ш}(C/F)=0 .
```

Choose the actual trace-zero representative $`\widetilde Y`$ of (5) and the columns
```math
E_1=(\sigma-\sigma^{-1})\widetilde Y,\qquad
       C_1=(\sigma+\sigma^{-1}-2)\widetilde Y=-3\widetilde Y .
```
The anti-lattice is generated by $`\widetilde Y`$. The plus lattice is generated by $`E_1`$, since away from three the sign-changing map is invertible and at three the orbit spans $`W/3W`$ by (4). More explicitly the 3-adic module is $`\mathbb Z_3[G]/(N_G)`$ on $`\widetilde Y`$, with conjugation acting by negative inversion. Thus the column indices in the trace-zero signs are 1 and 3. The additional indices from adding the old points to the trace-zero points are 3 and 1, by the single plus norm line modulo three proved in §4 and the integral norm argument in [`tame-quintic.md`](tame-quintic.md) §8. Both total indices are three.

Let $`H_\chi=B(P_\chi,\overline P_\chi)`$ for either of the two nontrivial characters of $`G`$, with unnormalized sum. It is positive by (5). For the relative pairing $`3B`$ the nonconstant Fourier eigenvalues of the orbit matrix are both $`H_\chi`$. The coefficient squares for the displayed columns are 2 and 6. The base contributions are $`3^2 R_E`$ and $`3R_C^{\rm reg}`$, where $`R_C^{\rm reg}=H(R_C)`$ denotes the regulator, distinguished from the point of §4. Dividing by the squared indices gives
```math
R_{E,F}=2R_E H_\chi,\qquad
                     R_{C,F}=2R_C^{\rm reg} H_\chi .              \tag{9}
```
In particular the twist rank over $`F`$ is two.

At each of the ramified primes 13 and 19 the decomposition group equals the inertia reflection, as its normalizer has order two. The completions of $`F`$ there are the rational and the ramified quadratic completion. The latter turns $`C`$ into $`E`$ with good reduction and contributes the finite differential factor $`p`$ at $`p=13,19`$, cancelling the complex area change by $`1/247`$. At the rational completion the twist retains component factor four. The primes 2 and 17 are inert and retain the component factors four and one. Torsion has order two over both fields. Therefore for $`X=E,C`$
```math
\Omega_{X,F}=\frac{\Omega_X\mathcal A_E}{\sqrt{247}},
            \qquad \prod_{\nu\nmid\infty}c_\nu(X/F)
                   =\prod_p c_p(X/\mathbb Q)
                   =\begin{cases}4&X=E,\\64&X=C.\end{cases}       \tag{10}
```

Artin formalism gives $`L(X/F,s)=L(X/\mathbb Q,s)L(E/k,\chi,s)`$. By the split Gross–Zagier formula (3) of [`tame-quintic.md`](tame-quintic.md) with conductor one, the second factor has a simple zero and derivative $`2\mathcal A_E H_\chi/\sqrt{247}`$. Its orders of vanishing add to the rational orders for the original curve and its twist. Comparison with (9) and (10) gives $`M_{E,F}=M_E`$ and $`M_{C,F}=M_C`$. For $`C/F`$ the actual real equality is
```math
\frac{L''(C/F,1)}{2}
                   =16\,\Omega_{C,F} R_{C,F}
                   =\Omega_{C,F}R_{C,F}
                       \frac{\#\mathrm{Ш}(C/F)\prod c_\nu(C/F)}
                            {\#C(F)_{\rm tors}^2} .
```
This is the rank-two field comparison claimed at the start. The rational coefficient of $`E`$ remains undetermined in this argument.

The general arithmetic and analytic inputs are those identified in [`tame-quintic.md`](tame-quintic.md) §§1,6,9. In particular the split character formula is Cai–Shu–Tian, Theorem 1.1 and Theorem 1.5, Special case 1, https://arxiv.org/pdf/1408.1733v2 . The conductor-one comparison and height conversion use the split normalization of the October 7 exact low-corank manuscript §2. No general leading-term conclusion of that manuscript is required here.
