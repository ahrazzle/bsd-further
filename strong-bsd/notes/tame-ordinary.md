# Computing the second ordinary coefficient by lifting odd-denominator edges

Let $`E:y^2=x(x-10)(x-17)`$, $`N=19040`$, $`p=11`$, $`a_p=-4`$, and let $`\alpha`$ be the unit root of $`Z^2+4Z+11`$. Write $`\mu(r)=\Re F_E(r)/\omega_E`$, where $`F_E`$ is the modular primitive and $`\omega_E`$ is the **connected** real period. We have $`\mu(0)=\mu(\infty)=0`$. Extend $`\mu`$ linearly to cusp divisors. Let $`L_1`$ denote the ordinary modular-symbol series at trivial tame level in [`tame-transfer.md`](tame-transfer.md), using $`1+X=[\langle2\rangle^{-1}]`$.

We give an integral moment computation in this normalization. With the height matrix $`\mathcal H`$ of [`tame-sigma.md`](tame-sigma.md), the result is
```math
\boxed{\begin{aligned}
   [X^2]L_1 &\equiv832181069669838\pmod{11^{15}},\\
    \frac{[X^2]L_1}{(1-\alpha^{-1})^2\det\mathcal H}
               &\equiv2\pmod{11^{15}}.
 \end{aligned}}                                                     \tag{1}
```
Both denominator factors are units. The calculation uses the period result of [`cassels-period-proof.md`](cassels-period-proof.md) and the indicated height convention. It does not use vanishing of any part of Sha or the tame comparison. Section 6 gives the additional inputs for interpreting (1) as a congruence for the common tame unit.

## 1. An integral distribution

For a cusp divisor $`D`$ of degree zero set $`T_{a,n}z=(z-a)/p^n`$, including $`n=-1`$. Define on $`\mathbb Z_p`$
```math
\nu_D(a+p^n\mathbb Z_p)=\alpha^{-n}
          \big(\mu(T_{a,n}D)-\alpha^{-1}\mu(T_{a,n-1}D)\big)
                    \quad(n\ge0).                                 \tag{2}
```
The choices of lifts of $`a`$ differ by integral translations after applying the maps, so (2) is well defined. Summing over the $`p`$ children and using the Hecke relation $`\sum_{j=0}^{p-1}\mu((D-j)/p)+\mu(pD)=a_p\mu(D)`$ gives additivity since $`a_p=\alpha+p/\alpha`$. Here and below affine maps on divisors act on their individual points.

For this computation the cusps are either of odd denominator or infinity. All terms of (2) are $`p`$-integral. To justify the use of the rounded edge table also on paths between **different** cusps on $`X_0(N)`$, each cusp with odd denominator is rational. Indeed the denominator part dividing $`N`$ is an exact divisor since the odd part of $`N`$ is square-free. By Manin–Drinfeld the image of a difference of rational cusps in the elliptic quotient is rational torsion. Its order divides four here, by reduction at 3 and the rational two-torsion. For the reduction argument the prime-to-three part injects, and the three-primary part injects at 11 where the count is 16. The period proof gives $`c_\phi\le2`$ and real projection of the period lattice equal to $`\omega_E\mathbb Z`$. Thus the real normalized primitive difference has denominator at most eight, and the error $`2^{-143}`$ of the integral edge table forces equality. This proves integrality for arbitrary edges in the table. The paths for these cusps, together with $`\mu(0)=\mu(\infty)=0`$, suffice. In particular $`\nu_D`$ is a bounded measure for the divisors used below.

Two identities follow from (2). First, for $`\delta\in\Gamma_0(Np)`$, the measure for $`\delta D`$ is the pushforward of that for $`D`$ by $`\delta`$ on $`\mathbb Z_p`$. For $`a'\equiv\delta a\bmod p^n`$, the matrices $`T_{a',n}\delta T_{a,n}^{-1}`$ and $`T_{a',n-1}\delta T_{a,n-1}^{-1}`$ belong to $`\Gamma_0(N)`$, including the second at $`n=0`$. Apply invariance of $`\mu`$ on degree-zero divisors. Second, pushing the restriction to $`a+p\mathbb Z_p`$ by $`T_{a,1}`$ gives $`\alpha^{-1}\nu_{T_{a,1}D}`$.

For $`D_*=[0]-[\infty]`$, the restriction of $`\nu_{D_*}`$ to the units gives $`L_1`$ by integrating
```math
(1+X)^{\log_p x/\log_p 2}.              \tag{3}
```
Indeed the exponent expresses $`[\langle x\rangle^{-1}]`$ in the chosen generator and the values at the finite levels agree by (2) and $`\mu(-r)=\mu(r)`$. The logarithm uses the branch in the sigma note. Its denominator here has valuation one and the exponent is integral.

## 2. The finite set of states

Let $`U\in\mathrm{SL}_2(\mathbb Z)`$ have bottom row $`(c,d)`$ with both entries odd. Write $`D_U=[U\infty]-[U0]`$. Its period is indexed by the projective bottom row $`i`$ modulo $`N`$, of which there are 13,824 in the table. For the ordinary lift retain also $`C=U^{-1}\infty\bmod p`$ in $`\mathbb P^1(\mathbb F_p)`$. Every such pair occurs by the Chinese remainder theorem and lifting a determinant-one matrix. Define
```math
g_C=\begin{pmatrix}0&-1\\1&-C\end{pmatrix}\quad(C\ne\infty),
       \qquad g_\infty=1,
```
using the representative $`0,\ldots,p-1`$. The moments are
```math
M_{i,C}(j)=\int_{\mathbb Z_p}
                       (g_C U^{-1}x)^j\,d\nu_{D_U}(x).              \tag{4}
```
Matrices act by fractional linear maps. The composition in (4) preserves $`\mathbb Z_p`$ since it fixes infinity modulo $`p`$. Equal states differ by left multiplication by $`\Gamma_0(Np)`$, so (4) is independent of the representative.

For $`B\in\mathbb P^1(\mathbb F_p)`$ put
```math
A_B=\begin{pmatrix}1&-b\\0&p\end{pmatrix}
       \quad(b\equiv B\bmod p,\ b\text{ even},\ |b|<p),\qquad
       A_\infty=\begin{pmatrix}0&-1\\p&0\end{pmatrix}.
```
These integral matrices of determinant $`p`$ have kernel $`B`$ modulo $`p`$. Decompose the divisor $`[A_B\infty]-[A_B0]`$ into the sum of $`D_L`$ for the successive edges $`L`$ of a path. At a finite $`B`$ start with $`\infty,0`$ and use nearest-even continued fractions for $`-b/p`$, ending at zero if $`b=0`$. Since $`b`$ and $`p`$ have opposite parities the divisions have strict descent and the endpoints alternate between the two coordinate axes modulo two. Normalize the signs of the columns of $`L`$ to give determinant one. At infinity take the single edge from $`0`$ to $`\infty`$ in this order of the two terms of the divisor. Thus each path matrix preserves or interchanges the two axes modulo two.

For a piece $`L`$ of the path for $`B`$ put
```math
i'=i\operatorname{adj}(A_B)L\bmod N,\qquad
       C'=L^{-1}\infty\bmod p.
```
Here the row on the right is read projectively. Its entries are both odd. Write $`\mu_i=\mu(D_U)`$ and let $`k_B(i)`$ be the sum of $`\mu_{i'}`$ on this path. Then
```math
M_{i,C}(0)=\mu_i-\alpha^{-1}k_C(i).           \tag{5}
```
Indeed $`\operatorname{diag}(p,1)U A_C^{-1}`$ is integral of determinant one since the first product has kernel $`C`$ modulo $`p`$. Its bottom row modulo $`N`$ has the indicated projective class before the last multiplication by $`L`$. This accounts for the second term of (2) at level zero.

## 3. Lifting the moments

For $`B\ne C`$ and $`L`$ as in §2 use
```math
W=g_C\operatorname{adj}(A_B)Lg_{C'}^{-1},\qquad
        (Wz)^j=\sum_{k\ge0}w_{jk}z^k .
```
This matrix has determinant $`p`$, first column divisible by $`p`$ and bottom right entry a unit. In fact the kernel modulo $`p`$ of $`\operatorname{adj}(A_B)`$ is infinity, its image is $`B`$, and $`g_C B\ne\infty\bmod p`$. Consequently $`p^k\mid w_{jk}`$, by expanding in $`pz`$. We have the contracting recursion
```math
M_{i,C}(j)=\alpha^{-1}
                  \sum_{B\ne C}\sum_{L\ {\rm at}\ B}
                    \sum_{k\ge0} w_{jk} M_{i',C'}(k).               \tag{6}
```

To see this, the residue class $`a=UB\bmod p`$ is finite for each $`B\ne C`$, and these classes partition the domain of (4). Write
```math
T_{a,1} U=U' A_B.
```
The matrix $`U'`$ is integral of determinant one by matching kernels modulo $`p`$. Its bottom row is $`(c,d)\operatorname{adj}(A_B)`$, with first entry divisible by $`p`$. Thus $`D_{T_{a,1}U}`$ splits into the sum of $`D_{U'L}`$, whose states are precisely $`(i',C')`$. In the $`L`$ term set $`y=T_{a,1}x`$, $`z=g_{C'}(U'L)^{-1}y`$. The original argument of the power in (4) is $`Wz`$ since scalar multiplication of a matrix does not affect its fractional linear action. The second measure identity of §1 gives (6). The sum in $`k`$ converges uniformly and can be integrated term by term.

For working exponent $`T=18`$ use (5) to precision $`p^T`$. At step $`r=1,\ldots,T-1`$ calculate $`1\le j\le T-r`$ to precision $`p^r`$ from (6), using only $`0\le k<r`$. The positive-index moments on the right must already be known to the needed precision. One can implement this by computing the entire range $`1\le j\le T-1`$ at the first step and freezing the last index at every subsequent step. Indeed for $`k>0`$ the precision required is $`r-k`$. If $`k`$ has been frozen then its precision is $`T-k`$, which is sufficient. Otherwise the previous precision $`r-1`$ is sufficient. At the end every $`M(j)`$ is known modulo $`p^{T-j}`$.

The companion [`tame-ordinary.cc`](../checks/tame-ordinary.cc) verifies the Hecke relation $`\sum_B k_B(i)=a_p\mu_i`$ at all 13,824 rows, the degree-zero recursion at all 165,888 states and the coefficient divisibilities used in (6). At every update it checks agreement with the preceding precision. Each accumulator uses at most $`56\cdot17`$ products of residues below $`p^r`$. For $`r\le7`$ these sums fit in an unsigned 64-bit word and for $`r\le17`$ in an unsigned 128-bit word. The arithmetic of the coefficient blocks is done separately modulo $`p^{18}`$.

## 4. Restoring the edge to infinity

The divisor $`D_*`$ is not in the odd-denominator table. At $`b=0,\ldots,p-1`$ use instead
```math
V_b=[-b/p]-[0],\quad
       D_b(j)=\int_{\mathbb Z_p} y^j\,d\nu_{V_b}(y),\quad
       I_j=\int_{\mathbb Z_p} y^j\,d\nu_{D_*}(y).
```
In particular $`D_0(j)=0`$. Decompose $`V_b`$ into edges using the nearest odd quotient first and even quotients afterwards, giving the odd denominators in §3 of [`cassels-full-analytic.md`](cassels-full-analytic.md). For an actual oriented edge $`L`$, $`C'=L^{-1}\infty\bmod p`$, use (4) with the power of the substitution $`L g_{C'}^{-1}z`$. This time the coefficient of $`z^k`$ in the $`j`$-th power is divisible by $`p^{\max(k-j,0)}`$, since the denominator has constant term a unit and linear coefficient divisible by $`p`$. Therefore $`D_b(j)`$ is again known modulo $`p^{T-j}`$. The ten nonzero branches in [`tame-ordinary.txt`](../checks/tame-ordinary.txt) have these residues in increasing index order starting at $`j=0`$, after the branch label.

Since $`T_{b,1}D_*=D_*+V_b`$, equation (2) gives
```math
I_j=\alpha^{-1}\sum_{b=0}^{p-1}\sum_{i=0}^j
                \binom ji b^{j-i}p^i\big(I_i+D_b(i)\big).           \tag{7}
```
Solve this triangular system in increasing $`j`$, dividing by the unit $`1-\alpha^{-1}p^{j+1}`$. It determines every $`I_j`$ for $`j<T`$ modulo $`p^T`$. As checks $`I_0`$ and the odd $`I_j`$'s vanish.

## 5. Computing the coefficient

Write
```math
z_b(y)=\frac{1}{\log_p 2}
            \left(\log_p b+\sum_{j\ge1}
                     \frac{(-1)^{j-1}p^j y^j}{j b^j}\right)
                             \qquad(1\le b<p).
```
Then
```math
[X^i]L_1=\alpha^{-1}
             \sum_{b=1}^{p-1}\sum_{j\ge0}
                   \left([y^j]\binom{z_b(y)}{i}\right)
                                       (I_j+D_b(j)),\quad 0\le i\le2 .       \tag{8}
```
This follows by restricting (3) to the unit classes in (7). For $`j>0`$ the valuation of the linear logarithm coefficient is $`j-1-v_p(j)`$. In the square, products of positive indices summing to $`j`$ have valuation at least $`j-2-v_p(l)-v_p(j-l)`$ for $`1\le l<j`$. Through $`j=21`$ these estimates give at least $`j-3`$ for both expressions. For $`j\ge22`$ use $`v_p(l)\le l/11`$ and the same estimate on $`j-l`$ to get at least $`10j/11-2`$. Thus degrees $`j\ge18`$ vanish modulo $`p^{15}`$, and the precisions supplied by §4 suffice on the rest. The script expands the logarithms of units via $`\log_p(b^{10})/10`$ with integer modular arithmetic.

With the stored moments, (8) gives the first two coefficients zero modulo $`11^{15}`$ and the first line of (1). Combining with the separate calculation (5) of the sigma note gives the second line. Run [`tame-ordinary.py`](../checks/tame-ordinary.py) to carry out this comparison. It also evaluates the branch moments directly from (2) at finite depth and compares the initial Taylor coefficients with a full sum over units labeled by powers of 2. For a branch evaluated at depth $`d`$, the direct comparison is modulo $`p^{\min(d,T-j)}`$ because $`y^j`$ is constant to precision $`p^d`$ on a disk of that depth. The optional path to the C++ program reproduces the entire table.

## 6. Relation to the tame comparison

Assume the Selmer-complex inputs of [`tame-weierstrass.md`](tame-weierstrass.md) and [`tame-border.md`](tame-border.md), including the chosen bases over the ordinary line. Use the proposed computation of the cyclotomic connecting map in [`tame-splitting.md`](tame-splitting.md). Explicitly the linear term of the minimal two-term differential at level one, in the point basis and the Poitou–Tate dual basis, is the bilinear form of (3) of the sigma note divided by $`\log_p2`$, up to simultaneous sign or transpose. This is the comparison of the cyclotomic Bockstein with the full unit-root height. The inverse in the choice of generator can change the sign. In rank two both sign choices give the same determinant. The computation uses the normalized Poincaré biextension and includes a direct coefficient test for the slope. Equality of characteristic ideals alone would not fix this value.

The constant differential vanishes, so the coefficient of $`X^2`$ in its determinant $`D_1`$ is $`\det\mathcal H`$. Under these hypotheses $`L_1=D_1 U_1`$ and $`c_{11}=U_1(0)/(1-\alpha^{-1})^2`$ in the border note. Therefore (1) implies
```math
c_{11}\equiv2\pmod{11^{15}} .
```
The direct tame tests of [`tame-precision.md`](tame-precision.md) use no cyclotomic height input and give a check in the overlapping range. The finite precision here does not prove equality in $`\mathbb Z_{11}`$. Even such an equality would leave the archimedean leading coefficient to be determined.
