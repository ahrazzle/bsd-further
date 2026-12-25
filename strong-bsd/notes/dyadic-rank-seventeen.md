# A rank-seventeen leading formula over a field of degree 32

Let $`E:y^2+y=x^3+x^2-2x`$, $`A=E^{(-1)}`$, and
```math
\begin{gathered}
       t^8=-2,\qquad \alpha=t^7-t^5+t,\qquad w^2=\alpha,\\
       c=1+2t^2+t^7,\qquad \gamma=wc,\qquad v^2=\gamma,\\
       F=\mathbb Q(t,w),\qquad B=F(v).
 \end{gathered}
```
Use the hypotheses and conventions of [`dyadic-reflection.md`](dyadic-reflection.md), including the exact low-corank input for three rational twists, the explicit Gross–Zagier input, and the CM tower calculations there. With $`\Delta`$ the leading coefficient multiplied by the squared torsion order and divided by the BSD period, full regulator and finite component factors, the proposed conclusions are
```math
\boxed{\quad J_6=s_6=1,\qquad
             \Delta_A(B)=\#\mathrm{Ш}(A/B)=1 .\quad}                      \tag{1}
```
Both curves have analytic and algebraic rank seventeen over $`B`$, with no torsion. Restriction identifies $`\mathrm{Ш}(E/\mathbb Q)`$ with $`\mathrm{Ш}(E/B)`$, and $`\Delta_E(B)=\Delta_E(\mathbb Q)`$. This leaves the absolute rank-two formula for $`E/\mathbb Q`$ open.

The new computation uses a rank-eight relative point lattice. Section 4 checks 3,531 possible simple submodules using reductions at 447 primes. Section 5 compares covolumes, so no identification of the point below with a particular analytic CM point is required.

## 1. The field

Use the fields and automorphisms of [`dyadic-saturation.md`](dyadic-saturation.md) §1. Thus $`H_4=\mathbb Q(t,i)`$, $`H_5=F(i)`$, $`i^2=-1`$, and
```math
\rho i=i,\qquad \rho t=-(1+i)t^5/2,\qquad
   \rho w=\beta w,\qquad
   \beta=1+(t^2+t^4)/2+i(t^2+t^4+t^6)/2.
```
The odd reflection $`d`$ fixes $`t,w`$ and negates $`i`$. Put
```math
\begin{split}
  2\delta={}&3t-3t^2+2t^4-t^5-t^6+2t^7\\
            &+i(2-3t+t^2+2t^3-2t^4+2t^6-t^7).
 \end{split}
```
Direct reduction in $`H_4`$ gives
```math
N_{\mathbb Q(t)/\mathbb Q}(c)=1,\qquad
  \delta^2c=\beta\rho c,\qquad
  \prod_{j=0}^7\rho^j\delta=i,\qquad
  d(\delta)(d\rho)(d(\delta))=1 .                                  \tag{2}
```
In particular $`\rho\gamma/\gamma=\delta^2`$. The product of the sixteen translates of $`\delta`$ is $`-1`$, impossible for the ratio of a conjugate to the original element or its negative. Thus $`\gamma`$ is nonsquare in $`H_5`$. Extend the automorphisms by $`\rho v=\delta v,\ dv=v`$. Then $`\rho^{16}v=-v`$ and $`(d\rho)^2=1`$. This gives a dihedral extension of degree 64 with rotation group of order 32.

There is no ramification outside two since $`\gamma`$ is integral of absolute norm two in $`F`$. Over $`\mathbb Q(i)`$ the extension is abelian, and the odd rational principal ideals have trivial Artin symbol. At split primes the two symbols are inverse, and at inert primes the relative Frobenius is the square of a reflection. Thus the extension is contained in a ring class field of two-power conductor, by taking a sufficiently large power of two for its ray modulus and quotienting by the rational units. These ring class groups are cyclic of order $`2^{a-1}`$ at conductor $`2^a`$. Hence $`H_5(v)=H_6`$. By restriction $`d`$ is odd, and all odd reflections are conjugate. This identifies $`(F,B)`$ with $`(B_5,B_6)`$ up to isomorphism.

## 2. One point and its translates

Let $`\epsilon=\rho^{16}`$, $`L=\ker(1+\epsilon:E(B)\to E(F))`$, and let
```math
\Lambda=\tfrac12(1-\epsilon)E(B),\qquad
           T=\rho+\rho^{-1}.
```
Use the absolute height pairing $`B_{\rm abs}`$ with diagonal $`H`$ the canonical limit of the full logarithmic $`x`$-height. The tower and reflection calculations give a torsion-free lattice $`L`$ of rank eight. Both lattices are stable under $`T`$. Let $`S_0=2,\ S_1=X,\ S_{j+1}=XS_j-S_{j-1}`$, so that $`S_j(T)=\rho^j+\rho^{-j}`$. We have
```math
S_8(T)=T^8-8T^6+20T^4-16T^2+2=0                  \tag{3}
```
on $`L`$, since $`\rho^8+\rho^{-8}=0`$ there. This polynomial is Eisenstein at two. The generator of the rotation group in [`dyadic-minimum.md`](dyadic-minimum.md) can differ from $`\rho`$ by an odd power. This leaves the integral operator ring unchanged, since the sum of a generator and its inverse is a polynomial in the sum for the other generator, in both directions.

For a 16-tuple denote by $`[a_0,\ldots,a_{15}]`$ the element
$`\sum_{j=0}^7(a_j+w a_{j+8})t^j`$.
In coordinates $`2y+1=v z`$ take $`R=(u/b,e/b^2)`$ in the $`(x,z)`$-model, where
```math
\begin{split}
 u={}&[62,122,44,-25,-10,22,80,13,\\
      &\qquad 24,-3,-6,-32,10,-1,30,-33],\\
 b={}&[52,64,-72,30,64,-74,46,-44,\\
      &\qquad 44,-56,-48,40,-42,0,-6,14],\\
 e={}&[-172192,-91044,184396,-97564,-99496,166872,-1960,-119340,\\
      &\qquad-150012,32156,97676,-57420,9524,90548,-21460,-56506].
\end{split}
```
The companion [`dyadic-rank-seventeen.py`](../checks/dyadic-rank-seventeen.py) checks
```math
\gamma z^2=4x^3+4x^2-8x+1.
```
Since $`\epsilon v=-v`$, this gives a nonzero point in $`L`$. The lattice $`M=\mathbb Z[T]R`$ has basis
```math
R,\ S_1(T)R,\ldots,S_7(T)R
```
by (3) and irreducibility. In particular $`I=[L:M]`$ is finite. To compute $`TP`$ for $`P=(x,z)`$, write
$`\rho x=a_0+i a_1,\ \delta\rho z=b_0+i b_1`$
over $`F`$. The sum of $`\rho P`$ with its $`d`$-conjugate has coordinates
```math
s=b_1/a_1,\qquad x'=\gamma s^2/4-1-2a_0,\qquad
                     z'=s(a_0-x')-b_0.
```
Use the recurrence to obtain the remaining points. The code checks all inverses and resulting point equations.

The dyadic valuation on $`F`$ normalized by $`\operatorname{ord}_F(2)=16`$ gives $`t,w`$ values two and one. The sixteen terms of each tuple have distinct valuation classes modulo 16, so
$`\operatorname{ord}_F(x(R))=-19`$.
Thus the formal parameter of $`R`$ in $`B`$ has depth 19. By [`dyadic-minimum.md`](dyadic-minimum.md) (7)–(10) at $`D=32,\ m=8,\ d=3`$ in the notation there,
```math
[\Lambda:L]=8,\qquad
             L\otimes\mathbb Z_2=\mathbb Z_2[T]P_0,\qquad
                   h(T^j u_0P_0)=15+4j
```
for $`j\ge0`$ and units $`u_0`$ of this discrete valuation ring, where $`h`$ denotes formal depth. This gives $`v_2(I)=1`$.

## 3. Height bounds on the lattice

For every $`0\ne P\in L`$, use the preceding depth bound in the argument of [`dyadic-minimum.md`](dyadic-minimum.md) §2 with the two archimedean constants of [`dyadic-short.md`](dyadic-short.md) (2). The initial duplication gives $`2.2`$, and the homogeneous estimate at all later steps gives $`0.78`$. Thus
```math
H(P)>\frac{30}{32}\log 2+\frac14\log(2.2)
                                  +\frac1{12}\log(0.78)>0.82 .      \tag{4}
```
The weaker symmetric error bound $`|H(P)-h_{\rm abs}(x(P))|\le1`$ of [`dyadic-saturation.md`](dyadic-saturation.md) §3 still holds here. Indeed all the fields are unramified at 389 and $`E`$ has type $`I_1`$ there. The two duplication forms have no common valuation loss on primitive coordinates of these points, and the archimedean inequalities are unchanged.

Put $`Q_j=S_j(T)R`$ for $`1\le j\le7`$. Use the eight heights of
```math
R,\ Q_1,\ Q_2,\ Q_3,\quad
                          R+Q_j\quad(j=1,3,5,7).
```
Compute the abscissa $`u'/v'`$ of the eighth multiple by three duplications over $`F`$. Interpolate $`N_{F/\mathbb Q}(Xv'-u')`$ and remove the common integer content. The largest absolute coefficients of these eight primitive polynomials have the following bit lengths, in order.
```math
8118,\ 18905,\ 10762,\ 10913,\ 10270,\
                       22315,\ 41801,\ 25049.
```
For bit length $`b'`$ the Mahler measure of the degree-sixteen polynomial lies between $`2^{b'-17}`$ and $`2^{b'+5}`$ by the coefficient inequalities of [`dyadic-saturation.md`](dyadic-saturation.md) §3. Thus the corresponding height lies in
```math
\left[\frac{(b'-17)\log(2)/16-1}{64},\
                \frac{(b'+5)\log(2)/16+1}{64}\right].
```
The script rounds outwards using $`0.693147180559<\log2<0.693147180560`$.

Write $`a_0=2H(R),\ a_j=B_{\rm abs}(R,Q_j)`$, $`a_8=0`$ and $`a_{16-j}=-a_j`$ for $`1\le j\le7`$. Since $`T`$ is self-adjoint, the relations are
```math
\begin{aligned}
     a_{2j}&=H(Q_j)-a_0\qquad(1\le j\le3),\\
     2a_j&=H(R+Q_j)-3H(R)-a_{2j}\qquad(j=1,3,5,7).
 \end{aligned}
```
The Gram matrix $`G`$ on the basis of $`M`$, indexed from zero, has entries
```math
G_{jk}=\frac{a_{|j-k|}+a_{j+k}}{2^{[j=0]+[k=0]}} .
```
This follows by multiplication of the $`S_j`$. It is linear in the eight heights. For each of the 256 vertices of their interval box the script checks positive definiteness by elimination and computes the determinant. The entire box is then positive definite, and concavity of $`\log\det`$ gives the lower bound from the vertices. For the upper bound use the midpoint matrix $`G_0`$. By the arithmetic and geometric means on the eigenvalues of $`G_0^{-1/2}GG_0^{-1/2}`$,
```math
\det G\le \det G_0\,
                    \big(\operatorname{tr}(G_0^{-1}G)/8\big)^8.
```
The trace is again linear. This gives
```math
1533<\operatorname{covol}(M)<1672 .                 \tag{5}
```
Now use the classical Hermite constant $`\gamma_8=2`$. A shortest squared length in $`L`$ is at most $`2\operatorname{covol}(L)^{1/4}`$. By (4) and (5) the odd part of the index satisfies
```math
I/2<\frac{16\cdot1672}{2(0.82)^4}<32768.         \tag{6}
```

## 4. Excluding the odd index

The operator argument of [`dyadic-saturation.md`](dyadic-saturation.md) §4 applies with $`S_8`$ from (3). If an odd prime $`\ell`$ divides $`I`$, the nonzero kernel of $`M/\ell M\to L/\ell L`$ is $`(L/M)[\ell]`$. Since $`M/\ell M`$ is the regular module of $`\mathbb F_\ell[X]/(S_8)`$, this kernel contains a simple module generated by $`g=S_8/h`$ for a monic irreducible factor $`h`$ of $`S_8\bmod\ell`$. Consequently $`\ell^{\deg h}<32768`$ and
```math
g(T)R\in\ell L.                   \tag{7}
```
The factor degree $`k`$ is the least exponent with $`\ell^k\equiv\pm1\bmod32`$. Indeed the roots are the distinct $`\xi+\xi^{-1}`$ for primitive 32nd roots modulo inversion. There are $`8/k`$ factors, obtained as $`S_k-z`$ for roots $`z`$ of $`S_{8/k}`$ in $`\mathbb F_\ell`$, using $`S_{8/k}(S_k)=S_8`$. Here $`S_k`$ on an individual root is fixed by Frobenius since $`\ell\equiv\pm1\bmod(32/k)`$, as seen by checking the four possible $`k=1,2,4,8`$. These monic divisors of degree $`k`$ are irreducible by the factor degree. This gives 445 primes and 3,531 pairs $`(\ell,h)`$.

The data in dyadic-rank-seventeen.txt are 447 pairs $`p,n`$, with $`p`$ prime, $`p\equiv3\bmod8`$, and $`n=\#E(\mathbb F_p)`$. For each $`p`$, choose $`t`$ modulo $`p`$ with $`t^8=-2`$. Indeed $`-2`$ is square, and eighth powering on the subgroup of squares is invertible. Of the two signs choose the one with $`\alpha`$ square, then choose the sign of $`w`$ to make $`\gamma`$ square. The two tests work because $`-1`$ is nonsquare and both elements to be tested are nonzero by their norms. This gives a degree-one place of $`B`$ by successive simple-root lifting. Reduce the basis points computed in characteristic zero using this place, checking denominators and point equations. It suffices to use the $`z`$-model throughout.

For $`p<400`$ the program counts points directly. Otherwise it checks $`(p+1-n)^2\le4p`$ and certifies the orders of reduced points by multiplication and trial factorization. It checks that the least common multiple of certified orders exceeds $`4\sqrt p`$, so Hasse's bound leaves exactly one multiple in the interval, proving the value of $`n`$. No table of unverified point counts is needed.

For every pair $`(\ell,h)`$ the program finds at least one of these places with
```math
\ell\mid n,\qquad \ell^2\nmid n,\qquad
                       [n/\ell]\,g(T)R\ne O\bmod p .
```
This contradicts (7), proving $`I=2`$. The full lattice is
```math
L=T^{-1}\mathbb Z[T]R .
```
Indeed $`L/M`$ has order two, and $`T`$ is nilpotent on it by (3), hence kills it. Also $`T`$ has determinant two on the rational space. In particular a generator is
$`(S_1-S_3+S_5-S_7)(T)R/2`$ by the recurrence, with integrality now a consequence of the index calculation.

## 5. The projected CM points

Let $`V`$ be the lattice on the eight plus columns of [`dyadic-reflection.md`](dyadic-reflection.md) (5) at $`a=6`$. By definition $`J_6=[\Lambda:V]`$. Use the primitive character heights $`H_\chi`$ there, and let $`\mathcal L`$ be the mean of the sixteen primitive $`L'_\chi(1)`$ over $`\mathbb Q(i)`$. For the absolute pairing the Gram determinant calculation in §4 of that note and the explicit Gross–Zagier formula (8) give
```math
\operatorname{covol}(V)^2
   =\frac{\prod_{\{\chi,\bar\chi\}}H_\chi}{2\cdot32^8},\qquad
 H_\chi=\frac{64}{\mathcal A_E}L'_\chi(1),\qquad
 \operatorname{covol}(V)\le\frac1{\sqrt2}
                       \left(\frac{2\mathcal L}{\mathcal A_E}\right)^4 .
```
Here $`\mathcal A_E>9.73`$ by [`dyadic-short.md`](dyadic-short.md) §1. We use the same positive heights at inverse characters and the arithmetic and geometric means.

Use [`dyadic-octic.md`](dyadic-octic.md) (4) with step 32 in place of eight throughout. The ring character conductor is $`64\mathbb Z[i]`$, the induced conductor is $`4\cdot64^2`$, and the nonzero primitive averages occur at slopes $`0,32\bmod64`$, with signs $`1,-1`$. As in [`dyadic-sixteen.md`](dyadic-sixteen.md) §3, apply the kernel estimate to the sum for $`\mathcal L`$. The interval calculation of [`dyadic-rank-seventeen.cc`](../checks/dyadic-rank-seventeen.cc) through $`2^{20}`$ uses 5,416 prime traces and 12,497 nonzero terms. The partial mean is strictly between 26 and 27.

For the terms through $`2^{24}`$ beyond that cutoff take the block sums of [`dyadic-octic.md`](dyadic-octic.md) §3 with step 32 and
$`k=\lfloor3.14\sqrt n/(32\sqrt{389})\rfloor`$.
Writing the sums as $`W_k`$ to avoid confusion with (3), their total is 3,214,147 for $`5\le k\le20`$, and the absolute contribution is bounded by
```math
\sum_k \frac{4\cdot314 W_k}{32\cdot1970 k}\,2.71^{-k}
                                                        <\frac72 .
```
At $`2^{24}`$ the kernel argument exceeds 20. As in [`dyadic-quartic.md`](dyadic-quartic.md) §3, the remaining blocks have bounds
```math
8\cdot4096\cdot2^{j/2}(19+j)^3 e^{-20\cdot2^{j/2}}
                              \qquad(j\ge0).
```
Their ratio is below $`1/100`$ and the sum is below $`1/2`$. Both tail estimates are checked in the Python companion. Thus $`\mathcal L<31`$.

Finally $`[\Lambda:L]=8,\ [L:M]=2`$, so
```math
J_6=\frac{16\operatorname{covol}(V)}{\operatorname{covol}(M)}
              <\frac{16}{1533\sqrt2}
                   \left(\frac{62}{9.73}\right)^4<13 .
```
But $`J_6\equiv\pm1\bmod32`$ by the reflection calculation, which forces $`J_6=1`$. Then $`s_6=1`$ by divisibility. Combining the relative formulas with [`dyadic-sixteen.md`](dyadic-sixteen.md) (1) gives (1) here. For $`E`$ there is no new odd part of Sha and the two-primary groups vanish, so restriction is an isomorphism by the quadratic restriction and corestriction identities. This relative conclusion does not evaluate the rational real leading coefficient.

The companion calculation is in [`dyadic-rank-seventeen.txt`](../checks/dyadic-rank-seventeen.txt).
