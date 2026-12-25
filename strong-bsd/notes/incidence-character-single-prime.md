# A single-prime discrepancy for the rational regulator

Let $`F=0`$ be the minimal plane cubic of an elliptic curve $`E/\mathbb Q`$, as in [`incidence-character-lines.md`](incidence-character-lines.md). Suppose the rational rank is $`r\ge1`$, write $`d_E`$ for the torsion order and $`R_E`$ for the regulator in the canonical logarithmic $`x`$-height $`H`$. The test uses ordinary point counts on the affine cone at primes. Its input contains no line factorizations, point generators, twist orders or group indices. A second version has a nonnegative test function and the same allowed region on both sides of a count.

There is an unconditional iterated limit. For the power range we assume RH for Dedekind zeta functions of fields of degrees at most three, including $`\mathbb Q`$. We use its standard smoothed prime ideal theorem, and give the precise uniformity below. The final quotient uses the additional elliptic inputs of [`twists.md`](twists.md). None of the limits proves the equality with the order of the Tate–Shafarevich group.

## 1. The prime count and its three scales

At a good prime $`p`$ write
```math
\gamma_p=p^{-3}\#\{v\bmod p:F(v)=0\bmod p\}
              =\frac{1+(p-1)n_p}{p^3},\qquad
       n_p=\#E(\mathbb F_p)=p+1-a_p .
```
Choose a real, even, nonnegative smooth compactly supported function $`\varphi`$ on $`\mathbb R^3`$ of integral one, and write $`\Phi`$ for its Fourier transform with exponential $`e(-x\cdot y)`$, $`e(a)=\exp(2\pi i a)`$. Let
```math
\begin{split}
 D_p(M)&=\frac{M^3}p\sum_{v\in\mathbb Z^3}
                  \varphi(Mv/p)\big(\mathbf1_{p\mid F(v)}-\gamma_p\big),\\
 U_p(M)&=\tfrac83 D_p(M)-2D_p(2M)+\tfrac13D_p(4M).
 \end{split}                                                       \tag{1}
```
Normalize $`\mathbb E_Q`$ to mass one on the good primes with weights $`(\log p)w(p/Q)`$, where $`w`$ is smooth nonnegative supported in $`(1,2)`$ and has integral one. Put
```math
A_E=\frac{d_E^2}{6r! R_E}
                              \left(\frac{2\pi}{\sqrt3}\right)^r.
```
Then
```math
\boxed{\displaystyle
          \lim_{M\to\infty}\lim_{Q\to\infty}
              \frac{\mathbb E_Q U_p(M)}{(\log M)^r}=A_E .}          \tag{2}
```
Under the Dedekind RH input, for $`M=Q^\alpha,\ 0<\alpha<1/6`$,
```math
\mathbb E_Q U_p(M)
                  =A_E(\log M)^r+O\big((\log M)^{r-1/2}\big).       \tag{3}
```
All constants can depend on $`E`$, the fixed tests and $`\alpha`$. In particular $`A_E=\pi^2d_E^2/(9R_E)`$ in rank two. In this rank (3) also holds at $`\alpha=1/6`$. Subtracting $`\gamma_p`$ in (1) handles the zero Fourier coefficient exactly.

## 2. One prime detects splitting after subtraction of individual roots

The Poisson identity is
```math
D_p(M)=\sum_{\substack{m\in\mathbb Z^3\\p\nmid m}}
                          \Phi(m/M)(H_p(m)-1+a_p/p),                \tag{4}
```
where $`p\nmid m`$ means that at least one entry is a unit and $`H_p(m)`$ is the number of distinct $`\mathbb F_p`$ points on $`E\cap\{m\cdot X=0\}`$. Indeed Poisson summation in the classes modulo $`p`$ gives a factor $`1/p`$ in front of the complete Fourier sum. At frequencies divisible by $`p`$ the subtraction kills this sum. Otherwise the affine origin and the unit multiples of each projective point give $`1+p H_p(m)-n_p`$. Thus (4) follows. The terms in parentheses are bounded uniformly, since $`H_p(m)\le3`$.

Fix an integer $`m\ne0`$. Write $`H_{\mathbb Q}(m)`$ for the number of distinct rational intersection points. Call $`m`$ split if all three geometric points, with multiplicity, are rational. The number of rational Galois orbits of geometric points, **minus one**, is
```math
H_{\mathbb Q}(m)-\mathbf1_{m\ {\rm split}}.
                                                                    \tag{5}
```
In fact, if any point is irrational, there is exactly one nontrivial orbit by the degree bound. If all are rational the subtraction always removes one, also for tangents and flexes.

The inner limit in (2) at the scale $`M`$ before differencing thus gives
```math
D(M)=\sum_{m\ne0}\Phi(m/M)
                         \big(H_{\mathbb Q}(m)-\mathbf1_{m\ {\rm split}}\big).
                                                                    \tag{6}
```
To see this, for each orbit choose the field of definition of a point. Outside finitely many primes the distinct rational roots modulo $`p`$ are counted by degree-one primes in these fields. The prime ideal theorem gives mean one per orbit, since primes of higher residue degree are negligible. Hasse bounds the last term in (4) by $`2p^{-1/2}`$. Absolute domination for each fixed $`M`$ follows by rapid decay.

For a uniform version under the stated RH, a field $`K`$ of degree at most three and discriminant $`\Delta_K`$ satisfies
```math
\sum_{\substack{\mathfrak p\subset\mathcal O_K\\
                  \text{residue degree }1}}
       w(N\mathfrak p/Q)\log N\mathfrak p
           = Q+O_w(\sqrt Q\log(2Q|\Delta_K|)).
```
This is the smoothed explicit formula for $`-\zeta_K'/\zeta_K`$. On RH the nontrivial zeros contribute $`O_w(\sqrt Q\log(2|\Delta_K|))`$ by rapid Mellin decay and the unit interval zero count $`O(\log(2|\Delta_K|)+\log(2+|\Im s|))`$ in bounded degree. The trivial zeros and removal of higher prime powers and higher residue degrees fit the displayed error by the same degree bound. Apply also the estimate for $`\mathbb Q`$ in the normalization of $`\mathbb E_Q`$.

Uniformly in $`m`$, the field discriminants have logarithm $`O_E(\log(2+\|m\|))`$, and the sum of $`\log p`$ over the exceptional primes has this same bound. For instance, choose a nonzero coefficient of the line to eliminate a variable and clear the cube of this coefficient. The restriction in two variables has integral coefficients of size $`O_E(\|m\|^3)`$. A fixed finite list of unimodular changes suffices to give a nonzero leading coefficient in one chart. Exclude primes dividing the eliminated or leading coefficient. Take the primitive squarefree part of the univariate cubic. Its coefficients have polynomial height, by the elementary polynomial factor height bound in fixed degree, or by taking the roots times the leading coefficient as algebraic integers and using the root bound. Exclude also the discriminant of this squarefree part and any removed content. The remaining factorization pattern counts the desired distinct points, with no issue from repeated factors. The field discriminants divide discriminants of the corresponding monic equations after scaling by the leading coefficient. This proves both bounds, including the primes dividing all entries of $`m`$.

Summing the uniform error in (4) now gives
```math
\mathbb E_Q D_p(M)
       = D(M)+O_{E,w,\varphi}\left(
                   M^3 Q^{-1/2}\log(2QM)\right)                    \tag{7}
```
for $`M\ge2`$. This proves the required transfer even at the endpoint in rank two.

## 3. The lattice of lines through a rational point

Use primitive integer representatives for projective points, up to sign, and write $`P`$ also for its vector. Put
```math
\Lambda_P=\{m\in\mathbb Z^3:m\cdot P=0\}.
```
The two successive minima of this lattice are comparable to $`\sqrt{\|P\|}`$, with constants independent of $`P`$. Its area is $`\|P\|`$, by extending a basis of the kernel by a vector pairing to one. For the lower bound any primitive line through $`P`$ cuts a divisor $`P+Q+U`$ with $`Q,U`$ possibly conjugate and $`Q+U=-P`$ in the group. The line height identity (20) of the lines note gives
```math
\begin{split}
        \log\|m\| &=\tfrac12\big(H(P)+H(Q)+H(U)\big)+O_E(1)\\
                   &\ge \tfrac34 H(P)+O_E(1)
                    =\tfrac12\log\|P\|+O_E(1).                    \tag{8}
 \end{split}
```
Indeed the proof by pulling back the hyperplane of divisors containing $`O`$ works with absolute heights over the algebraic closure. The inequality follows by the parallelogram law. The last equality uses the degree-three embedding by $`3O`$. A reduced basis in dimension two gives the other bound, and the dual lattice has both minima comparable to $`\|P\|^{-1/2}`$.

Define the convergent constants
```math
\begin{split}
  B_2(\varphi)&=\sum_{P\in E(\mathbb Q)}
      \frac{1}{\|P\|}\int_{\mathbb R}\varphi(tP/\|P\|)\,dt,\\
  B_1(\varphi)&=\sum_{\substack{m\ {\rm primitive}/\{\pm1\}\\m\ {\rm split}}}
            \frac{1}{\|m\|}\int_{m^\perp}\varphi(y)\,dy .
 \end{split}
```
Plane integrals use Euclidean area. For the first constant convergence follows from $`\#\{P:\log\|P\|\le x\}\ll_E(1+x)^{r/2}`$ by the height comparison and lattice counting. For the second the corresponding count is $`O_E((1+x)^r)`$ by §4 below.

Sum the first part of (6) over $`P`$. For $`\|P\|\le M^2`$, Poisson summation on the plane $`\Lambda_P`$ with (8) gives
```math
\sum_{0\ne m\in\Lambda_P}\Phi(m/M)
    = \frac{M^2}{\|P\|}\int_{P^\perp}\Phi(x)\,dx
         -\Phi(0)+O_N\big((\sqrt{\|P\|}/M)^N\big).
```
For $`\|P\|>M^2`$ the original sum is $`O_N((M/\sqrt{\|P\|})^N)`$, by the direct bound on the lattice points, for $`N>2`$. The sum of these errors, the cost of the omitted origins and the extension of the main term to all $`P`$ are $`O_E((1+\log M)^{r/2})`$ by dyadic summation. The plane integral equals the line integral in $`B_2`$ by Fourier inversion. Therefore
```math
\sum_{m\ne0}\Phi(m/M)H_{\mathbb Q}(m)
                =M^2 B_2(\varphi)+O_E((1+\log M)^{r/2}).           \tag{9}
```

## 4. The contribution from split lines

For $`x\ge1`$,
```math
\#\{m\ {\rm primitive}/\{\pm1\}:m\ {\rm split},
                    \ \log\|m\|\le x\}
                    =A_E x^r+O_E(x^{r-1/2}).                     \tag{10}
```
Indeed, every ordered pair $`P,Q`$ gives the line with third point $`-P-Q`$. In orthonormal coordinates on the free Mordell–Weil space the quadratic form in (8) is $`|v|^2+v\cdot w+|w|^2`$. It has determinant $`(3/4)^r`$ on the pair space of dimension $`2r`$, and the product lattice has covolume $`R_E`$. The ellipsoid volume is $`(2\pi/\sqrt3)^r x^r/r!`$. Counting by bounded fundamental cells costs $`O_E(x^{r-1/2})`$, including bounded errors in the height. There are $`d_E^2`$ torsion choices. Division by six is exact except for repeated points, which contribute $`O_E(x^{r/2})`$ by (8) applied to the repeated root. This fits (10).

For each primitive split line sum over the nonzero multiples of $`m`$. For any fixed $`b>0`$, if $`\|m\|\le bM`$ then
```math
\sum_{j\ne0}\Phi(jm/M)
          =\frac{M}{\|m\|}\int_{m^\perp}\varphi(y)\,dy
                    -\Phi(0)+O_{b,N}((\|m\|/M)^N)
```
by one-dimensional Poisson summation and Fourier inversion. For $`\|m\|>bM`$ there is a direct bound $`O_{b,N}((M/\|m\|)^N)`$. By (10), each shell $`e^x\le\|m\|<e^{x+1}`$ has $`O_E((1+x)^{r-1/2})`$ such directions. Summing these errors and extending the main term to all split lines therefore costs $`O((1+\log M)^{r-1/2})`$. Since $`\Phi(0)=1`$, the omitted origin in every small line contributes minus one. With (9) we conclude
```math
\boxed{\displaystyle
        D(M)=M^2B_2(\varphi)-M B_1(\varphi)
                     +A_E(\log M)^r+O((1+\log M)^{r-1/2}).}        \tag{11}
```
The three coefficients of $`U_p`$ kill both powers of $`M`$ and sum to one. This proves (2)–(3) by (6)–(7).

## 5. A single nonnegative test on a common set

There is a geometric way to remove both powers of $`M`$ before averaging over primes. Let $`b>0`$ be a sufficiently small constant depending only on $`E`$ and the support radius of $`\varphi`$. Let $`\mathcal V_M`$ be the set of $`v\in\mathbb Z^3`$ with $`F(v)\ne0`$ that lie on none of the planes $`m\cdot v=0`$ for split primitive lines $`\|m\|\le bM`$. Put
```math
V_p(M)=\frac{M^3}{p}\sum_{v\in\mathcal V_M}
                   \varphi(Mv/p)(\mathbf1_{p\mid F(v)}-\gamma_p).
```
Then both (2) and (3) hold with $`V_p`$ in place of $`U_p`$. The region is the same for the incidence count and for its comparison with uniform density.

First, the full cone of nonzero rational vectors contributes
```math
M^2 B_2(\varphi)
           +O\big(M^2/p+M^3(1+\log p)^{r/2}/p\big)
```
for $`2\le M\le p^{1/3}`$. Indeed write $`v=jP`$ and sum over all $`j\ne0`$. When $`\|P\|\le p/M`$ interval summation costs $`O(1)`$ compared with the integral along $`P`$, and the larger points can be handled by compact support and the same tail estimate as in (9). The factor $`1-\gamma_p`$ gives the first error. The origin costs $`O(M^3/p)`$.

For a removed plane let $`P_1,P_2,P_3`$ be its primitive intersection representatives, repeated as necessary. In a basis of the saturated plane lattice the linear form $`l_i(v)`$ given by
```math
v\times P_i=l_i(v)m
```
is integral and primitive, up to sign, since the coordinates of $`P_i`$ in that basis are coprime. The restriction $`F|_{m^\perp}`$ equals $`\pm\prod_i l_i`$ in these coordinates. Indeed the factorization holds up to a rational scalar, and the two integral binary forms are primitive by Gauss's lemma and §3 of the lines note. By (8) we have $`\|P_i\|\ll_E\|m\|^2`$. Thus on the support of the count
```math
|l_i(v)|\ll_{E,\varphi}p\|m\|/M .
```
Choose $`b`$ so small that the right hand bound is strictly below $`p`$. Every point counted by $`p\mid F(v)`$ on these planes is already on the rational cone. Removing their remaining vectors therefore only adds the uniform-density term.

For $`\|m\|\le bM`$, the lattice $`m^\perp\cap\mathbb Z^3`$ has a fundamental cell of diameter $`O(\|m\|)`$ by reduction and shortest length at least one. With $`L=p/M`$, the sum of $`\varphi(v/L)`$ on it is
```math
\frac{L^2}{\|m\|}\int_{m^\perp}\varphi+O(L)
```
by integration over cells, since $`\|m\|\ll L`$. A pair of distinct planes meets in a line with $`O_\varphi(L)`$ vectors in the support. Their intersection with the rational cone has the same bound for each plane by the three factors. Thus replacing the union off the cone by the sum of plane integrals costs $`O(M^2(1+\log M)^{2r}/p)`$ in $`V_p(M)`$, after multiplying by $`\gamma_p M^3/p`$. The result of the addition is
```math
M B_1(\varphi)+O\big((1+\log M)^{r-1/2}
                         +M/\sqrt p+M^2(1+\log M)^{2r}/p\big),
```
by (10), its shell bound, and $`p\gamma_p=1+O(p^{-1/2})`$. For fixed $`M`$ the addition has a limit as $`p\to\infty`$ by the same calculation with the finite set of planes kept unextended. This proves the claims about $`V_p`$.

## 6. A normalization using the same prime counts

At good primes (1) needs only the residue table and its density, and that density also gives $`n_p=(p^3\gamma_p-1)/(p-1)`$. Set $`n_p=p-a_p`$ at bad primes. In this section assume the analytic rank is also $`r`$, the Dedekind RH as above and the elliptic RH and symmetric-square inputs to §2 of [`twists.md`](twists.md). Let $`Q=e^{Lv}`$, $`M=Q^\alpha`$ with $`0<\alpha<1/6`$, and take a smooth probability density $`\psi`$ supported in $`(1,2)`$. Define
```math
\begin{split}
  B(L)&=\exp\int_1^2\psi(v)\log\left(
        \mathbb E_Q U_p(M)\prod_{\ell\le Q,\ \ell\ {\rm prime}}
                                                   \frac{\ell}{n_\ell}
                         \right)\,dv .
 \end{split}
```
The logarithm is real and defined for all large $`L`$ by (3). Then with $`\gamma`$ Euler's constant
```math
\boxed{\displaystyle
     6\sqrt2\,r!\left(\frac{\sqrt3\, e^\gamma}{2\pi\alpha}\right)^r
                    B(L)=\frac{C_E d_E^2}{R_E}\big(1+O(L^{-1/2})\big).} \tag{12}
```
Here $`C_E`$ denotes the leading Taylor coefficient in rank $`r`$. Indeed the logarithm of the discrepancy mean is $`\log A_E+r\log(\alpha Lv)+O(L^{-1/2})`$. The smoothed prime product formula in the cited section gives the averaged logarithm of the product as the average of $`\log C_E-r(\log(Lv)+\gamma)-(\log2)/2`$, with a rapidly decreasing error. This proves the displayed normalization including the prime-square factor. The same statement holds with $`V_p`$.

For example, on the rank-two curve $`Y^2=X(X-10)(X-17)`$ in [`cassels-full-analytic.md`](cassels-full-analytic.md) the multiplier in (12) is $`9\sqrt2\, e^{2\gamma}/(\pi^2\alpha^2)`$. To identify the limit with $`16\Omega_E\#\operatorname{Sha}(E/\mathbb Q)`$ one still needs an arithmetic comparison. The common prime tables alone have given a formula for the ratio, without identifying its value.

The rank in (12) can itself be extracted under the same assumptions. For $`D(Q)=\mathbb E_Q U_p(Q^\alpha)`$, the nearest integer to $`\log(D(Q^2)/D(Q))/\log 2`$ equals $`r`$ for all sufficiently large $`Q`$, by (3). The projective counts in the Euler product, the discrepancy and this eventual rank thus use only the good prime tables except for the finite bad factors. This gives no effective threshold for rounding.

The companion [`incidence-character-single-prime-check.py`](../checks/incidence-character-single-prime-check.py) verifies (4)'s finite coefficients in 2,273 cases at $`3,11,13,19,23`$ on the displayed curve. It checks the line factorization on 3,136 ordered pairs, including one flex and 93 cases with exactly two distinct points, and checks the orbit subtraction on all nine subgroups of the symmetric groups of degrees one through three. It also verifies the three-scale cancellations exactly. These are tests of finite identities, separate from the analytic hypotheses.
