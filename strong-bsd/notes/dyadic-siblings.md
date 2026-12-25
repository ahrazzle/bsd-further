# A modular equation for the difference between two neighbors

Keep $`E,\ N=389,\ \phi,\ D=2^{a-1}`$, the CM points $`Y_a`$, the odd index $`J_a`$ and
$`R=\sigma^{D/4}(1-\epsilon)Y_a`$ of [`dyadic-pell.md`](dyadic-pell.md). We prove
```math
\boxed{\quad a\ge6,\quad \ell\equiv7,9\bmod16,\quad \ell\mid J_a
     \quad\Longrightarrow\quad
               \ell\in\{71,73,89,103,137\}.\quad}                     \tag{1}
```
Here and below $`\ell`$ is prime. We use [`dyadic-short.md`](dyadic-short.md) and [`dyadic-bridge.md`](dyadic-bridge.md) for $`6\le a\le20`$, and [`dyadic-pell.md`](dyadic-pell.md) for $`a\ge66`$. For the intervening layers the estimates proved here are
```math
\begin{array}{rl}
       H(R)<113 & (21\le a\le28),\\
       H(R)<166.1 & (29\le a\le60),\\
       H(R)<176 & (61\le a\le65).
 \end{array}                                                        \tag{2}
```
The rational checks are in [`dyadic-siblings.py`](../checks/dyadic-siblings.py). Run with Python 3.10 or later, assertions enabled and [`dyadic-uniform.py`](../checks/dyadic-uniform.py) alongside. We use the canonical squared length $`H`$, the measure $`\mu_E`$ and the modular map conventions of [`dyadic-uniform.md`](dyadic-uniform.md) §§4–5, and $`\mathcal A_E>9.73`$ from [`dyadic-short.md`](dyadic-short.md) §1.

## 1. A curve of unordered pairs

On $`C=X_0(N)`$ write
```math
z_1=2z,\qquad z_2=z/2,\qquad z_3=(z+1)/2.
```
These are the three degree-two neighbors with the $`N`$-line transported. A choice of unordered pair of distinct neighbors is equivalent to marking the excluded line, giving $`C'=X_0(2N)`$ with its map of degree three to $`C`$. Write
```math
J=j(z),\qquad X=x(\phi(z_i)-\phi(z_j)),\quad i<j.
```
The pair is algebraic over the moduli problem with the excluded line marked. Reversal changes the sign of the point difference, so $`X`$ is a rational function on $`C'`$ defined over $`\mathbb Q`$. The degree of $`J`$ on $`C'`$ is $`B=3(N+1)=1170`$.

Write $`\nu`$ for the measure on $`C'`$ locally obtained by pulling back $`\mu_E`$ by the point difference. Equivalently one can pull back on the ordered cover and push down with factor $`1/2`$. In particular the pole degree of $`X`$ is $`2\int\nu`$. The sum of the three differentials of $`\phi(z_i)`$ is $`-2\phi^*\omega_E`$ by the eigenvalue at two. Thus over $`C`$, by the squared norm identity for three vectors,
```math
\sum_{i<j}(\phi(z_i)-\phi(z_j))^*\mu_E
           =3\sum_{i=1}^3\phi(z_i)^*\mu_E-4\phi(z)^*\mu_E .
```
The degree-two correspondence is symmetric, by duality of isogenies. Consequently for $`d_\phi=\deg\phi`$,
```math
A=\deg X=10d_\phi,\qquad
 I=\int_{C'}G\,d\nu=\int_C(3T_2G-4G)\,\phi^*\mu_E,                 \tag{3}
```
where $`G(z)=\log(1+|j(z)|)`$, and $`T_2G(z)=\sum_i G(z_i)`$ is unnormalized. Indeed with $`G`$ replaced by $`1`$ the right-hand side is $`5d_\phi`$.

At the CM source of $`Y_{a-1}`$ mark the line giving the return to the preceding layer. The two other neighbors are the points giving $`Y_a,\epsilon Y_a`$ by the conductor-two step of the CM construction. Thus $`h(X)`$ here equals $`h(x(R))`$ by Galois invariance. The point on $`C'`$ has at least $`D`$ conjugates over $`\mathbb Q`$. There are $`D/2`$ distinct source lattices under the ring class group over $`K=\mathbb Q(i)`$. The horizontal $`N`$-line has a fixed orientation, given by the chosen prime of $`K`$ over $`N`$. Complex conjugation gives the other orientation on the same set of source classes. These sets are disjoint on $`C`$, since complex isomorphisms of the lattices commute with multiplication by the order and cannot exchange its two distinguished $`N`$-lines. This proves the claim already after forgetting the marked two-line.

## 2. The logarithmic moment

We show
```math
d_\phi\le40,\qquad I<6400.                    \tag{4}
```
All Fourier computations below are upper or lower estimates for the mass with denominator $`9.73`$ replacing $`\mathcal A_E`$. In particular the subtraction to prove the degree bound is carried out entirely with that same denominator.

Use the fundamental domain in [`dyadic-uniform.md`](dyadic-uniform.md) §4 with $`z=x+iy`$. Enlarge it to $`|x|\le1/2,\ y\ge0.866`$. The density on this strip, after summing the $`N+1`$ sheets of $`C`$, is
```math
\frac{8\pi^2}{9.73}
 \left(|f(z)|^2+\frac1{N^2}\sum_{b=0}^{N-1}|f((z+b)/N)|^2\right).
```
Here $`f=\sum a_n e^{2\pi inz}`$ is the normalized newform. Integration over the full width above $`y`$ gives
```math
W(y)=\frac{2\pi}{9.73}
                    \sum_{d=1,N}\sum_{n\ge1}\frac{a_n^2}n e^{-4\pi ny/d}.
```
The script checks $`W(0.866)<44.8`$. It also bounds $`W`$ at four endpoints to give the following strip masses and verifies the indicated pointwise errors $`C_0`$.
```math
\begin{array}{c|r|r}
 y\text{ interval} &\text{upper mass}&
 C_0\text{ with }3T_2G-4G\le5\cdot2\pi y+C_0\\ \hline
 [0.866,1.1] &10.1&104\\
 [1.1,1.5] &10&57\\
 [1.5,2]   &6.8&27\\
 [2,\infty)&18.2&9
\end{array}                                                        \tag{5}
```

For the degree bound subtract a lower estimate for the region $`x^2+y^2<1`$. Put $`r(y)=e^{-2\pi y/N}`$, $`K_0=2048`$. For the second term of the density before the factor $`8\pi^2/9.73`$, Fourier expansion in $`b`$ gives the lower bound
```math
\frac1N\left(\sum_{n=1}^{K_0}a_n^2 r(y)^{2n} - C_1\right),
 \quad
 C_1=2\sum_{\substack{1\le n<m\le K_0\\m\equiv n\bmod N}}
         |a_n a_m|\,r(0.866)^{n+m}+0.01 .
```
For omitted cross terms use $`r(0.866)<r_0=0.9862,\ |a_n|\le2n`$. Twice the product of $`\sum_{n\ge1}2n r_0^n`$ and its tail past $`K_0`$ is below $`0.01`$. For each $`j=870,873,\ldots,999`$, take the vertical interval $`[(j-3)/1000,j/1000]`$ of width in $`x`$ at least $`2\lfloor\sqrt{10^6-j^2}\rfloor/1000`$ inside the omitted region. Use the right endpoint in the decreasing diagonal sum. The resulting lower mass exceeds $`3.9`$. Hence $`d_\phi<44.8-3.9=40.9`$, proving the degree assertion by integrality.

For reproducibility, the script computes $`a_n`$ by point counts and Hecke recursion as in [`dyadic-uniform.py`](../checks/dyadic-uniform.py). For the width integral $`W`$ the $`d=1`$ contribution lies in $`[0,0.001]`$ by $`e^{4\pi\cdot0.866}>50000`$ and $`|a_n|\le2n`$. For $`d=N`$ the series after $`K_0`$ inside the prefactor is bounded by $`2\sum_{n>K_0}2n r_0^n<10^{-6}`$. For $`r(y)`$ the two alternating Taylor polynomials of degrees $`10,11`$ with $`3.1415<\pi<3.1416`$ give upper and lower bounds. Powers use directed rounding at scale $`2^{80}`$.

For (5) put
```math
L(t)=300t(1+4t+t^2)/(1-t)^4,\qquad F(t)=24t/(1-t)^2 .
```
At $`t=|e^{2\pi iz}|`$ we have $`|E_4(z)-1|\le L(t)`$ using $`\sigma_3(n)\le(5/4)n^3`$, and $`|\log|\Delta(z)/e^{2\pi iz}||\le F(t)`$ by the discriminant product. Therefore
```math
G(z)-2\pi y\le e(t)=3\log(1+L(t))+F(t)+t .
```
When $`L(t)<1`$ a lower bound is $`-h_0(t)=3\log(1-L(t))-F(t)`$. Take $`v=e^{-\pi y}`$. On each interval $`e(v^4)<0.02`$; upper bounds for $`e(v)`$ in order are $`12.50,8.57,4.31,1.40`$. For $`2\pi y-G(z)`$ take $`7`$ on the first interval and use $`h_0(v^2)`$ on the other three, giving $`1.10,0.08,0.01`$. This proves the last column of (5) by addition. The checks of the logarithmic inequalities use lower Taylor sums of the positive exponential.

Finally $`3T_2G-4G`$ is bounded above by the positive function in (5), so we can enlarge the domain when integrating this majorant. The $`2\pi y`$ moment is at most $`\pi\cdot3030/9.73`$ by the Fourier estimate in [`dyadic-uniform.md`](dyadic-uniform.md) §4, which uses $`4\pi y\ge10.87`$ at the lower cutoff. The omitted region already bounded from below lies in the first row and its majorant is at least $`104+5\cdot 2\pi\cdot0.866>131`$. Subtract that lower contribution from the strip estimate, using the same denominator $`9.73`$ throughout. Thus
```math
I\le5\pi\cdot3030/9.73+
              104\cdot10.1+57\cdot10+27\cdot6.8+9\cdot18.2-131\cdot3.9<6400.
```

## 3. Integral equation and coefficient estimate

The $`B`$ branches of $`X`$ over $`J`$ are distinct. Write $`q=e^{2\pi iz}`$. Up to an overall sign the local elliptic logarithm of $`\phi(z)`$ at the cusp is $`w(q)=q-q^2+O(q^3)`$. The three logarithms use $`q^2,\sqrt q,-\sqrt q`$. As $`x(w)=w^{-2}+O(1)`$, the expansions for the three pair differences start with
```math
(4q)^{-1}(1+O(q)),\qquad
       q^{-1}(1\pm2\sqrt q+O(q)).
```
The other $`N`$ sheets of $`C`$ substitute the $`N`$-th roots of $`q`$, up to permuting the pairs. Indeed Fricke at $`N`$ carries the three neighbors to the three neighbors of the transformed point and changes the sign of the modular image. Different $`N`$-th roots give distinct leading terms. Thus $`\mathbb Q(J,X)`$ is the full function field of $`C'`$.

Let $`A_0(J)`$ be the monic least denominator of the coefficients of $`\prod_{j(z)=J}(Z-X)`$, taking all $`B`$ branches. Then
```math
\mathcal P(J,Z)=4^{390} A_0(J)\prod_{j(z)=J}(Z-X)
                      \in\mathbb Z[J,Z]
```
is irreducible over $`\mathbb Q`$ of bidegree $`(A,B)`$. To check integrality, use the integral formal parameter of $`\phi`$ at infinity as in [`dyadic-uniform.md`](dyadic-uniform.md) §4. In the formal group the subtraction series is divisible by the difference of its two inputs with unit quotient. At inputs from $`\sqrt q`$ and $`-\sqrt q`$ this difference is $`2\sqrt q`$ times an integral unit series, since the parameter starts with $`\pm q`$. For the other pairs it is $`\sqrt q`$ times a unit series. Consequently one factor of $`4`$ per sheet of $`C`$ suffices for the Laurent coefficients of the product. The symmetric functions are rational in $`J`$, and after multiplication by $`4^{390}`$ have integral Laurent expansions in $`1/J`$ by cyclotomic invariance and the integral expansion of $`q`$ in $`1/J`$. As in [`dyadic-uniform.md`](dyadic-uniform.md) this excludes finite poles with $`|J|_p>1`$, so $`A_0`$ is integral and the claimed polynomial is integral.

The Green function $`g`$ of [`dyadic-uniform.md`](dyadic-uniform.md) §4 is even, since it is defined via duplication of $`x`$. With its normalization we obtain
```math
\log|4^{390}A_0(J)|+\sum_{j(z)=J}g(\phi(z_i)-\phi(z_j))
             = 2\int_{C'}\log|J-j(z)|\,d\nu(z) .                   \tag{6}
```
Indeed on the ordered cover the same argument via the distributional derivative of $`g`$ applies, and both the measure and the polar divisor descend after division of the pushforward by two. The finite poles cancel as in that argument. Over infinity the total pole order is six, and the leading logarithmic constants in the sum give $`-390\log4`$, exactly canceled by the scalar in (6). Since $`A_0`$ is monic of degree $`A-6`$, the constants at infinity agree. This proves (6).

By (2) of [`dyadic-short.md`](dyadic-short.md) and iteration of the duplication quartics,
```math
g(P)\ge\log^+|x(P)|+\tfrac13\log 0.78 .
```
On $`|J|=1`$ the right-hand side of (6) is at most $`2I`$. The product estimate for coefficients in $`Z`$, followed by Cauchy's estimate for the $`J`$-coefficients, now gives
```math
\log\|\mathcal P\|_\infty
                   \le 2I+B(\log2-(\log0.78)/3)<13720 .            \tag{7}
```
The norm is the maximum absolute coefficient. At exceptional finite values one takes the limit by continuity.

## 4. Ordinary height of the parent invariant

For the CM point on $`C'`$ in §1 we have
```math
h(J)<4.164(a-1)+13\qquad(a\ge21).               \tag{8}
```
Put $`n=a-1,\ Q=2^n`$, and $`b(z)=-\log(y^6|\Delta(z)|)`$ as in [`dyadic-uniform.md`](dyadic-uniform.md) §5. Its average is
```math
\bar b_n=b(i)+6n\log2-6(1-2^{-n})\log2
```
by the recurrence there, with $`b(i)<6.4`$ by the discriminant product. On the fundamental domain $`|q|<0.0044`$ and $`\log(1+L(0.0044))<0.9`$. Hence
```math
\log^+|j(z)|\le b(z)+6\log^+ y+2.7.
```
The right side is positive, for instance by the product estimate for $`\Delta`$.

We sharpen the shortest-vector count there. For a source lattice of even slope $`s\bmod Q`$, if $`y\ge t\ge1`$, a shortest nonzero vector can be written $`2^j(u+iv)`$, with $`u,v`$ not both even and $`2^j\le\sqrt{Q/t}<Q`$. Necessarily $`u`$ is odd and $`v`$ even since $`v\equiv su\bmod Q/2^j`$. Choose the sign so $`u>0`$ and count both signs of $`v`$. For $`j=0`$ there is at most one slope per pair. For $`j\ge1`$ there are at most $`2^{j-1}`$, since half of the $`2^j`$ lifts would satisfy the congruence modulo $`Q/2^{j-1}`$ and allow division of the shortest vector by two in the lattice. Write $`c_0=1,\ c_j=2^{j-1}`$ for these bounds.

Set $`R_j=\sqrt{Q/t}/2^j`$. The two coordinates cannot both be divisible by three, since division by three would again leave a lattice vector. Tile the plane by squares of side two centered at odd-even pairs. The radius of each square is $`\sqrt2`$. Dividing by two for the sign choice and subtracting the smaller disk count for multiples of three bounds the number of pairs by
```math
\frac\pi8\left((R_j+\sqrt2)^2-\max(0,R_j/3-\sqrt2)^2\right)
              \le\frac\pi8\left(\frac89 R_j^2+\frac{8\sqrt2}3 R_j+2\right).
```
Indeed all such squares with centers in a disk of radius $`r`$ are contained in the disk of radius $`r+\sqrt2`$, and cover the disk of radius $`\max(0,r-\sqrt2)`$ up to its boundary. Multiples of three correspond to the same parity condition at radius $`R_j/3`$.

Over $`j`$ with $`R_j\ge1`$, the sums of $`c_j/4^j,\ c_j/2^j,\ c_j`$ are bounded respectively by $`3/2,\ 1+n/4,\ \sqrt{Q/t}`$. Multiplying by the slope bounds and dividing by the number $`Q/2`$ of slopes bounds the proportion by
```math
\frac{\pi}{3t}+
       \frac{\pi}{4\sqrt{Qt}}\left(\frac{8\sqrt2}3(1+n/4)+2\right).
```
Integrating against $`dt/t`$ from one to infinity gives
```math
\operatorname{mean}\log^+y\le\frac\pi3+
   \frac\pi2\left(\frac{8\sqrt2}3(1+n/4)+2\right)2^{-n/2}<1.1 .
```
The extra term decreases for $`n\ge20`$. As the invariant is integral this proves (8).

## 5. Separating the CM orbit

As in [`dyadic-uniform.md`](dyadic-uniform.md) §5 let $`b>B,\ u>A`$ and
```math
s=b(u-A+1),\qquad t=(b-B)(u+1),\qquad s>t .
```
The same integer pigeonhole argument gives
```math
Z^b U_1(J,Z)-U_2(J,Z)\in(\mathcal P),
```
with both $`U_i`$ nonzero of bidegrees at most $`(u,B-1)`$ and logarithmic coefficient norms at most $`13800s/(s-t)`$. Indeed the logarithm of the matrix row sum is at most $`13720+\log(401\cdot1171)<13734`$, which leaves room for the pigeonhole and product estimates.

Here we use a stronger separation criterion. Write $`q_0=b-B+1`$. Then
```math
uB-Aq_0<D                                       \tag{9}
```
suffices to conclude that $`U_1(J,X)`$ does not vanish at the CM point. Both $`U_i(J,X)`$ are nonzero as functions by the $`Z`$-degree of $`\mathcal P`$. They are sections of the line bundle of the divisor
```math
u(J)_\infty+(B-1)(X)_\infty
```
on $`C'`$. Their ratio $`U_2/U_1=X^b`$ has degree $`bA`$. Thus their common zero divisor has degree $`uB+(B-1)A-bA=uB-Aq_0`$, since removing this divisor leaves a base-point-free pair defining the ratio. At the CM point $`J,X`$ are finite, so a zero of $`U_1`$ would be a common zero. Its $`D`$ or more conjugates contradict (9).

The height estimate consequently becomes
```math
q_0 h(x(R))\le u h(J)+13800s/(s-t)+\log((u+1)B).
```
The parameters are as follows, with $`u=\lfloor Aq_0/B\rfloor+w`$.
```math
\begin{array}{c|r|r}
 a & q_0 & w\\ \hline
 21 &3500&895\\
 22\text{ through }28 &8000&1690\\
 29\text{ through }65 &10^6&130000
\end{array}
```
The script checks the inequalities for every $`A=10,20,\ldots,400`$, using the first level for (9) and the last level in each range of (2) for (8). With $`\log((u+1)B)<26`$ and $`H(R)<h(x(R))+1`$ this proves (2).

Finally, (3) of [`dyadic-pell.md`](dyadic-pell.md) and (3) of [`dyadic-short.md`](dyadic-short.md) imply $`\ell<\sqrt2 H(R)/1.56<167`$ in all three ranges. For $`a\le60`$ the bound $`H(R)<166.1`$ even gives $`\ell<151`$ in the intervening layers $`21\le a\le60`$. For $`a\ge61`$, the entry $`r=3391`$ of [`dyadic-pell.py`](../checks/dyadic-pell.py) gives the exclusion by the two-direction graph bound, since $`2^{61-7}\ge(600\cdot61\cdot3391)^2`$. Together with the graph exclusion through $`47`$, this proves (1). No nondivisibility assertion for the five listed primes is needed here.
