# A shorter finite range for the two-direction test

Keep the notation and inputs of [`dyadic-pell.md`](dyadic-pell.md), including the Gross–Zagier normalization and the primitive-character Bessel expansion of [`dyadic-uniform.md`](dyadic-uniform.md). For $`6\le a\le18`$ we obtain
```math
\boxed{\qquad \ell\equiv7,9\bmod16,\quad \ell\mid J_a
                 \quad\Longrightarrow\quad
                    \ell\in\{71,73,89,103,137\}.\qquad}            \tag{1}
```
The computation uses 64-bit and 128-bit integers in [`dyadic-short.cc`](../checks/dyadic-short.cc), without floating-point estimates. Build with a C++17 compiler supporting signed 128-bit integers, for example

```sh
g++ -std=c++17 -O3 -Wall -Wextra dyadic-short.cc -o dyadic-short
./dyadic-short
```

We bound the primitive mean $`\mathcal L`$ of the derivatives by $`412.4`$. The coarse bound of [`dyadic-uniform.md`](dyadic-uniform.md) §6 can already be used to reduce the question to finitely many primes. The improvements here retain cancellation in the diagonal sum and use Hecke weights in counting Gaussian norms.

## 1. Reducing to the mean

Let $`D=2^{a-1}`$, $`m=D/4`$, $`S=\sigma^{D/8}+\sigma^{-D/8}`$, $`R=\sigma^m(1-\epsilon)Y_a`$ as before. From the two AGM expressions in [`dyadic-quartic.md`](dyadic-quartic.md) and the root intervals there we have
```math
\mathcal A_E>9.73 .
```
Indeed the square roots in the two means are bounded above by $`1.721,0.884`$ and $`1.721,1.480`$, respectively. A second arithmetic mean gives upper bounds $`1.2681,1.5983`$, so use $`2\pi^2/(1.2681\cdot1.5983)`$ and $`\pi>3.141`$.

We improve the lower bound on the height of $`P=(u+vS)R/\ell`$ in (3) of [`dyadic-pell.md`](dyadic-pell.md). Write $`F,G`$ for the homogeneous duplication quartics. The two inequalities needed are
```math
\begin{split}
  \max(|F(z,1)|,|G(z,1)|)&>2.2,\\
  \max(|F(u,v)|,|G(u,v)|)&\ge0.78\max(|u|,|v|)^4.
 \end{split}                                                       \tag{2}
```
In the expansion for $`|G(x+iy,1)|^2`$ in [`dyadic-minimum.md`](dyadic-minimum.md) §2 the coefficients of $`y^2,y^4`$ are at least $`30.6,74.6`$, by completing squares. Thus $`|G|\le2.2`$ implies $`y^2<0.123`$ and $`\Re F>3-4\cdot0.123-1/(4-6\cdot0.123)>2.2`$.

For the reciprocal chart put $`q(z)=G(1,z)`$. This polynomial has four real roots, so all coefficients in $`|q(x+iy)|^2`$ as a polynomial in $`y^2`$ are nonnegative. The coefficient of $`y^2`$ is
```math
16+32x+32x^2-144x^3+200x^4-48x^5+4x^6\ \ge\ 12
                \qquad (-1\le x\le1).
```
For $`x\ge0`$ use $`x^2(1-x)\le4/27`$. For $`x=-t\le0`$ bound $`144t^3+200t^4`$ below by its tangent at $`t=0.18`$, then complete the square. If $`|q(x+iy)|\le0.78`$ and $`|x+iy|\le1`$, we have $`y^2<0.051`$, whence
```math
\Re F(1,x+iy)\ge1+(11/3)x^2-0.051(4-6x+18x^2)>0.78.
```
This proves (2). Use the first estimate on the first doubling, the second on all later ones, and retain the dyadic contribution as in [`dyadic-pell.md`](dyadic-pell.md) §1. Then
```math
H(P)>2\log2+\tfrac14\log2.2
                                       +\tfrac1{12}\log0.78>1.56. \tag{3}
```

Assuming $`\mathcal L<412.4`$, we get $`H(R)=4\mathcal L/\mathcal A_E<4\cdot412.4/9.73`$. The generator choice in [`dyadic-pell.md`](dyadic-pell.md) §1 gives $`\ell<154`$ by (3). For $`\ell=151`$ take the two combinations $`(u,v)=(13,3),(7,-10)`$, or simultaneously negate the second coordinates. These have norms $`151,-151`$ and satisfy the same congruence in (2) of [`dyadic-pell.md`](dyadic-pell.md) for the chosen sign. Their squared lengths before dividing by $`\ell^2`$ are $`187H(R)+78B_{\rm abs}(R,SR)`$ and $`249H(R)-140B_{\rm abs}(R,SR)`$, with both cross signs reversed in the second choice. Both candidates satisfy (3), but the smaller height is at most
```math
\frac{140\cdot187+78\cdot249}{218\cdot151^2}
                                 \frac{4\cdot412.4}{9.73}<1.56 .
```
This excludes $`151`$. The small primes through 47 are excluded by [`dyadic-graph.md`](dyadic-graph.md). The remaining list is (1).

## 2. The diagonal as a function of a logarithm

Set $`c=\pi/\sqrt{389}>0.159,\ T=2^{24},\ Y=8192`$, and write $`a_j`$ for the normalized newform coefficients. For $`D\le2^{17}`$ the Bessel expansion of [`dyadic-uniform.md`](dyadic-uniform.md) gives the following diagonal at zero second coordinate:
```math
4\sum_{j\ {\rm odd}}\frac{b_j}{j^2}K_0(cj/D),\qquad
       b_j=\sum_{\substack{d\mid j\\389\nmid d}}
                       d\,\chi_{-4}(d)\,a_{(j/d)^2}.
```
The integers $`b_j`$ are multiplicative and satisfy $`|b_j|\le j\tau_4(j)`$, since the ordinary divisor function satisfies $`\tau(n^2)\le\tau_3(n)`$. Here $`\tau_k`$ is the ordered $`k`$-fold divisor count. For
```math
B(X)=\sum_{j\ {\rm odd}}\frac{b_j}{j^2}
                                         \log^+(X/j)
```
the diagonal equals $`4\int_0^\infty tK_0(t)B(tD/c)\,dt`$. Indeed
```math
K_0(v)=\int_v^\infty tK_0(t)\log(t/v)\,dt
```
by the modified Bessel equation and exponential decay, and $`\int_0^\infty tK_0(t)\,dt=1`$. All interchanges are absolutely convergent. For $`t\ge20`$ the argument $`X=tD/c`$ satisfies $`1+\log X\le t`$. The elementary harmonic sum gives $`|B(X)|\le(1+\log X)^5`$. The resulting tail contribution in absolute value is at most
```math
4\int_{20}^\infty t^6 e^{-t}\,dt
                    \le4\cdot20^6 e^{-20}/0.7<1
```
using $`t^6\le20^6 e^{0.3(t-20)}`$.

For $`t\le20`$ we have $`X<T`$. Write $`B_Y`$ for the sum restricted to integers with prime factors at most $`Y`$. Each omitted integer has exactly one prime $`p>Y`$ to the first power. Thus
```math
B(X)=B_Y(X)+\sum_{Y<p<T}\frac{b_p}{p^2}\,B_Y(X/p).
```
If $`p\equiv1\bmod4`$ then $`b_p=a_p^2`$, while for $`p\equiv3\bmod4`$ we have $`b_p=a_p^2-2p`$. Hence $`|b_p|/p\le4,2`$ respectively. With $`M_i=\sup_{0<X\le2^i}|B_Y(X)|`$ we use
```math
|B(X)|\le M_{24}
             +\sum_{i=14}^{24} M_{25-i}
                   \sum_{2^{i-1}<p<2^i}\frac{3+\chi_{-4}(p)}{p}.    \tag{4}
```
The script bounds the full diagonal including the tail by $`123.532`$.

For verification, the program computes all coefficients of $`B_Y`$ by a multiplicative sieve. It uses prime point counts through $`8192`$. At $`p\ne389`$ the values $`a_{p^{2j}}`$ start with $`1,a_p^2-p`$ and satisfy the recurrence with characteristic polynomial $`X^2-(a_p^2-2p)X+p^2`$. The integers $`b_{p^j}`$ are $`a_{p^{2j}}+p\chi_{-4}(p)b_{p^{j-1}}`$. At 389 they are one. Between successive odd integers $`j,j+2`$, $`B_Y`$ is linear in $`\log X`$, and its slope increases by $`b_j/j^2`$ on including a retained $`j`$. The program bounds both endpoints by propagating the value and slope with directed rounding. For $`d=j+1`$ the increment of the logarithm lies in
```math
[\,2/d,\ 2/d+2/(3d(d^2-1))\,]
```
by the odd power series for the logarithmic ratio. Including the next endpoint when it lies beyond a dyadic cutoff is harmless for an upper bound.

## 3. A weighted divisor count

The terms at nonzero second coordinate have absolute sum, after the alternating $`d`$-sum in [`dyadic-uniform.md`](dyadic-uniform.md) §6, bounded by
```math
\frac8D\sum_{h\ge1,\ x>0\ {\rm odd}}
       \frac{|a_n|}{\sqrt n}\frac{K_0(cV)}V,\qquad
              n=x^2+D^2h^2,\quad V=\sqrt n/D .                    \tag{5}
```
Here and below the alternating sum is bounded before absolute values are placed on the other terms.

Define a multiplicative function $`g`$ on odd integers by $`g(1)=1,\ g(p^j)=g_p`$ for $`j\ge1`$. At $`p=389`$ take $`g_p=0`$, and at $`p>Y`$ take $`g_p=1`$. Otherwise round up to the next multiple of $`1/10000`$, allowing equality, the following quantity:
```math
\min\left(1,\max\left(0,\frac{|a_p|}{\sqrt p}-1,\
                 \frac{(1-a_p^2/(4p))^{-1/2}-1}{2}\right)\right).
```
We have
```math
|a_{p^j}|/p^{j/2}\le 1+jg_p,\qquad
          |a_n|/\sqrt n \le 2\sum_{d\mid n,\ d\le\sqrt n} g(d).      \tag{6}
```
The first follows for $`j\ge2`$ by the two bounds $`j+1`$ and $`1/|\sin\theta_p|`$, with $`a_p=2\sqrt p\cos\theta_p`$ at good primes. The cases $`j=1`$ and $`p=389`$ are immediate. For the second, first sum $`g`$ over every divisor. With uniform measure on divisors, the prime exponents are independent. The weight $`g(d)`$ and the indicator of $`d\le\sqrt n`$ are both decreasing in all exponents. Their covariance is nonnegative by induction on independent coordinates, starting with the one-variable assertion obtained by averaging products of differences. At least half the divisors satisfy the cutoff.

Let $`\rho_h(t)`$ count the roots modulo odd $`t`$ of $`x^2\equiv-h^2`$. For $`p^b\parallel h`$ odd, put
```math
\begin{split}
 A(h)&=\prod_{p^b\parallel h,\ p\ {\rm odd}}
                              (1+2\sum_{j=1}^b p^{-j}),\\
 C(h)&=\prod_{p^b\parallel h,\ p\equiv3\bmod4}
                              (1+2g_p\sum_{j=1}^b p^{-j}),\\
 E_*&=\prod_{p<T,\ p\equiv1\bmod4}(1+2g_p/(p-1)).
 \end{split}
```
Using the local root series of [`dyadic-uniform.md`](dyadic-uniform.md) §6 at $`1/p`$ gives
```math
\sum_{t\le T,\ t\ {\rm odd}}\frac{\rho_h(t)g(t)}t
                              \le E_* C(h).                        \tag{7}
```
In detail, at a split prime the unweighted local sum is $`(p+1)/(p-1)`$, independent of $`b`$. At an inert prime it is $`1+2\sum_{j=1}^b p^{-j}`$, including $`b=0`$ for primes absent from $`h`$. In each case the terms other than the constant are multiplied by $`g_p`$.

We also need
```math
\sum_{t\le X,\ t\ {\rm odd}}\rho_h(t)
                               \le A(h)(0.4X+h).                   \tag{8}
```
For $`h=1`$ the root count sums to one quarter of the number of primitive lattice points of odd squared norm at most $`X`$. This is the Gaussian integer factorization into choices of one prime over each split prime power, up to the four units. The program checks the upper bound $`0.4X+1`$ through $`1024`$ by counting primitive pairs $`u>0,v\ge0`$ of opposite parity. For larger $`X`$, bound the number in the full opposite-parity lattice coset by $`\pi(\sqrt X+1)^2/2`$ and subtract at least $`\pi(\sqrt X/3-1)^2/2`$ for points divisible by three. These disk bounds use the tiling by squares of area two and circumradius one. After division by four the result is $`(\pi/9)X+(\pi/3)\sqrt X<0.4X`$. For general $`h`$, convolve with the majorizing local polynomial
```math
(1+z)\sum_{j=0}^{b-1}p^j z^{2j}+p^b z^{2b}
```
from [`dyadic-uniform.md`](dyadic-uniform.md). At $`1/p`$ its value gives the factor of $`A(h)`$, and at 1 its value is $`p^b`$ times that factor. This proves (8).

Use the terms of (6) with $`d\le T`$ for the moment. For fixed $`h`$, sum over odd $`0<x\le D u`$. For each odd $`d`$, the residue classes satisfy $`x^2\equiv-D^2h^2\bmod d`$, with $`\rho_h(d)`$ possibilities and one odd lift of each modulo $`2d`$. Count on the symmetric interval $`[-Du,Du]`$ and divide by two. The number of positive choices is at most $`\rho_h(d)(Du/(2d)+1/2)`$. Since $`d\le D\sqrt{u^2+h^2}`$, (7) and (8) bound the resulting cumulative sum of the right side of (6), divided by $`D`$, by
```math
E_* C(h)\,u+A(h)\big(0.4\sqrt{u^2+h^2}+h/D\big).
```
Integrate this majorant against the negative derivative of the decreasing weight $`K_0(c\sqrt{u^2+h^2})/\sqrt{u^2+h^2}`$ from zero to infinity. Include the initial value of the majorant in integrating by parts. The result, summed over $`h`$ and with the factor eight in (5), is at most
```math
\begin{split}
 8\sum_{h\ge1}\bigg\{&
   E_* C(h)\frac{K_0(ch/2)^2}{2}\\
   &+ A(h)\left[0.4\left(K_0(ch)+
        \sum_{j\ge h}\frac{K_0(cj)}j\right)+\frac{K_0(ch)}{32}\right]
                        \bigg\}.                                  \tag{9}
 \end{split}
```
For the main integral substitute $`u=h\sinh t`$ and use
$`\int_0^\infty K_0(ch\cosh t)\,dt=K_0(ch/2)^2/2`$, obtained by changing variables to the half-sum and half-difference in the two full-line integrals. In the error term substitute $`v=\sqrt{u^2+h^2}`$, bound $`\int_h^\infty K_0(cv)\,dv/v`$ by the decreasing series, and use $`D\ge32`$.

## 4. Numerical and tail checks

The program evaluates $`E_*`$ by a prime sieve. It uses $`c>0.159`$ throughout (9). For $`1\le j\le512`$ it bounds $`K_0(0.159j/2)`$ from above by the left rectangle rule of step $`1/128`$ through 8, using
```math
\cosh t\ge\sum_{k=0}^6 t^{2k}/(2k)!,
        \qquad e^{-x}\le(1+x/2^{14})^{-2^{14}}.
```
The remaining integral is below $`2^{-42}`$, by $`\cosh t\ge e^t/2`$ and $`0.159 e^8/4>100`$. It sums (9) through $`h=256`$. For the inner sum at $`j>256`$, $`\sum e^{-0.159j}/j<2^{-42}`$ suffices. The contribution in (9) from $`h>256`$ is less than one, since $`E_*<3,\ C(h)\le A(h)\le h,\ K_0(v)\le e^{-v}`$ for $`v\ge2`$, and $`1/(1-e^{-0.159})<7`$. For example $`40\sum_{h>256}h e^{-0.159h}<1`$.

It remains to include omitted divisors $`d>T`$ in (6). These require $`V>128`$, since $`D\le2^{17}`$. Use the full unweighted estimate $`2\tau(n)`$ there. The cumulative count for $`\tau(n)`$ from [`dyadic-uniform.md`](dyadic-uniform.md) §6, divided by $`D`$, is at most $`(5/3)V^2(15+3V/8)`$. Integration by parts from $`128`$, including the boundary term, bounds this tail by
```math
\frac{80}{3}\left[
 128(15+48)e^{-0.159\cdot128}
       +\int_{128}^\infty(30+9V/8)e^{-0.159V}\,dV\right]<1 .
```
These two unit allowances are included in the bound on (5).

The arithmetic uses fixed scale $`2^{42}`$, with explicit floor and ceiling operations on signed 128-bit numerators. The coefficient products fit into signed 64-bit integers since $`j\tau_4(j)\le8j^2`$ by pairing divisors and using $`\tau(n)\le2\sqrt n`$. The accumulated absolute slopes in §2 are at most $`(1+\tfrac12\log T)^4`$ before rounding. The interval accumulations for $`B_Y`$ fit as well, since the sum of the logarithmic steps is below 18. Additional range checks are made before the final products. The outputs round upward and give
```math
E_*<2.598,\quad
       \text{diagonal}<123.532,\quad
       \text{bound on (5)}<288.840,\quad
       \mathcal L<412.371 .
```
The last comparison in §1 finishes the proof. This argument does not decide the five remaining cases.
