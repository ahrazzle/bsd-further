# Effective primitive heights and two finite lists

**Research draft, 20 December 2026.** The program reproduces 34 upper bounds and the two lists below. The conclusions about divisors depend on the four analytic arguments linked here. The lists give necessary conditions. They do not assert that any listed prime divides the index. The note has no Lean verification or external review.

Take $`N=389,\ E:y^2+y=x^3+x^2-2x`$ and the Gaussian tower, CM points and odd index $`J_a`$ of [`dyadic-reflection.md`](dyadic-reflection.md). Write
```math
D=2^{a-1},\quad m=D/4,\quad R=R_a=\sigma^m(1-\epsilon)Y_a .
```
We prove
```math
H(R_a)<73\qquad(9\le a\le42).                         \tag{1}
```
Here $`H`$ is the absolute height of [`dyadic-minimum.md`](dyadic-minimum.md). For $`a\ge9`$ and primes $`\ell\equiv15,17\bmod32`$ dividing $`J_a`$, the complete list of remaining possibilities satisfies

| $`\ell\equiv15\bmod32`$ | $`a`$ at most | $`\ell\equiv17\bmod32`$ | $`a`$ at most |
|---|---:|---|---:|
| 239, 271 |34| 977 |9|
| 367, 431, 463 |35| 241 |27|
| 719, 751, 911 |37| 337, 401, 433 |28|
| 1039, 1103, 1231, 1327, 1423 |38| 593, 881 |29|
| 1487, 1583 |39| 1009, 1201, 1297 |30|

The table gives necessary conditions. In particular by [`dyadic-fricke.md`](dyadic-fricke.md) only primes $`\ell\equiv\pm1\bmod32`$ can divide $`J_a`$ at $`a\ge40`$. The proof combines the analytic identities of [`dyadic-transfer.md`](dyadic-transfer.md), [`dyadic-square.md`](dyadic-square.md), [`dyadic-quadratic.md`](dyadic-quadratic.md) and [`dyadic-scattering.md`](dyadic-scattering.md) with earlier arithmetic tests. It uses only the first 4096 coefficients of the newform in addition to those tests.

## 1. The input to the operator

Keep the notation of the four analytic notes. We always use the unnormalized integral norm on $`\Gamma_0(4N)\backslash\mathbb H`$, dividing squared norms on higher covers by the covering degree. Thus rational changes of variables preserve the norm after passage to a common cover. In this note $`P,Q,W,Z,V`$ are the operators in [`dyadic-quadratic.md`](dyadic-quadratic.md), while $`P_r`$ is the additive projection onto frequencies $`r\bmod4`$. Set
```math
G_j=y^{5/4} f(jz)\overline{\theta(z)},\quad
    G=G_1,\quad B_2=G_2,\quad
    F=G+2B_2+2G_4 .
```
The following identities hold.
```math
\begin{split}
 W G&=4G_4,\quad W B_2=B_2,\quad V G_4=G/4,\quad
       V B_2=-(G+B_2)/2,\\
 P G&=G,\qquad P B_2=-G/3 .
 \end{split}                                                       \tag{2}
```
Indeed for the matrix $`\beta`$ there, $`\beta z=L_N(4z-1)`$ and
$`2\beta z=\left(\begin{smallmatrix}2&-1\\N&(1-N)/2\end{smallmatrix}\right)(2z)`$, with $`L_c=\left(\begin{smallmatrix}1&0\\c&1\end{smallmatrix}\right)`$. Apply (3) there to $`\theta`$ and the level-$`N`$ weight-two law to $`f`$. For $`V`$, summing translations selects frequencies divisible by four. Only even theta indices contribute in either case, and for $`B_2`$ use $`\sum a_{2n}e(nz)=-2f(z)-2f(2z)`$. The last line follows from $`VW=(3P-I)/2`$. Thus
```math
\|F\|^2=4\|B_2\|^2-\tfrac34\|G\|^2+\langle G,WG\rangle
            \le4\|B_2\|^2+\|G\|^2/4 .
```

We use the polynomials
```math
b_0(x)=(1-3x)/2,\qquad b_1(x)=(1+3x)/2,\qquad
 b_{n+2}(x)=\tfrac32 x b_{n+1}(x)-\tfrac12 b_n(x).
```
Then $`Q V^nF=b_n(Z)Q B_2`$. Indeed $`QWP B_2=(1+Z)Q B_2`$ as $`W B_2=B_2,\ QWQ=-ZQ`$. Use $`F=G+2B_2+WG/2`$ for $`QF`$, and $`QV=-QW/2`$ for $`QVF`$. The remaining identities follow by recurrence.

For $`L_j=P_1 V^{a-1+j}F,\ q=\sum_j t_j b_{a+j}`$ and $`c>-1/2`$ this gives the bound for any finite linear combination
```math
\left\|\sum_j t_j L_j\right\|^2
 \le \frac34\left(\|B_2\|^2+\frac{2c}9\|G\|^2\right)
       \max_{-1\le x\le1}\frac{(1-x)|q(x)|^2}{1+c(1+x)} .           \tag{3}
```
In fact $`\|P_1 U\|^2=(3/2)\|QV U\|^2`$ for any input $`U`$. Since $`Z`$ commutes with $`P,W`$ and equals $`PW+WP-W`$, we have
```math
\langle(1+Z)B_2,B_2\rangle=2\|P B_2\|^2,\qquad
 2\|q(Z)Q B_2\|^2=\langle(1-Z)|q|^2(Z)B_2,B_2\rangle.
```
Apply the spectral theorem and (2).

## 2. Fourier estimates on the input forms

We prove
```math
19<\|G\|^2<29.2,\qquad
       \|B_2\|^2<8.6,\qquad \|F\|<6.61,\qquad C_E<5 .                \tag{4}
```
Over the standard fundamental domain of the full modular group, the cosets at level $`4N`$ are indexed by the independent projective bottom rows modulo $`4`$ and $`N`$. At $`4`$ the six representatives for the theta calculation are $`I,L_2,S T^j`$ for $`0\le j<4`$, with $`S z=-1/z,\ T z=z+1`$. Their weight-normalized theta transforms in absolute value are
```math
|\theta(z)|,\quad |\theta_*(z)|,\quad
              2^{-1/2}|\theta((z+j)/4)|,\qquad
    \theta_*(z)=\sum_{n\in\mathbb Z}e((n+1/2)^2 z).
```
For $`L_2`$ use $`L_2 z=1/2-1/(4(z+1/2))`$ and Poisson summation with the twist $`(-1)^n`$. For $`S`$ this is ordinary Poisson summation. Since $`\theta((z+j)/4)=\theta(z)+i^j\theta_*(z)`$, the squared sum over the six is $`3(|\theta|^2+|\theta_*|^2)`$. For $`y\ge t=0.866`$,
```math
\begin{split}
  |\theta|^2+|\theta_*|^2&\le U(y)=1+4.1(e^{-2\pi y}+e^{-\pi y}),\\
  \tfrac12|\theta((z+j)/4)|^2&\le T_0(y)=\tfrac12+2.1(e^{-\pi y/2}+e^{-\pi y}).
 \end{split}
```
These follow from $`|\theta|\le1+2r/(1-r^3)`$, $`|\theta_*|\le2r^{1/4}/(1-r^2)`$, $`r=e^{-2\pi y}<0.0044`$, and the triangle inequality.

At $`N`$, the sum of squares of the slash transforms of $`f`$ over $`I,S T^j`$ for $`0\le j<N`$ equals
```math
|f(z)|^2+N^{-2}\sum_{j<N}|f((z+j)/N)|^2 ,
```
where the sum starts at zero. This follows by Fricke. For the $`B_2`$ norm, if the lower-left entry $`c`$ of a coset representative $`\gamma`$ is even, use
$`2\gamma z=\left(\begin{smallmatrix}a&2b\\c/2&d\end{smallmatrix}\right)(2z)`$.
If $`c`$ is odd, take $`j\in\{0,1\}`$ with $`d-cj`$ even and use
```math
2\gamma z=
                 \begin{pmatrix}2a&b-aj\\c&(d-cj)/2\end{pmatrix}
                       ((z+j)/2).
```
This gives a factor $`1/4`$ on the weight-two transform in the latter case. Each $`j`$ occurs twice. In both cases for fixed bottom row modulo four the changed rows permute the $`N+1`$ projective classes at $`N`$.

Put $`D_\ell(y)=\ell^{-1}\sum_{n\ge1}a_n^2 e^{-4\pi ny/\ell}`$. Enlarge the domain to a full strip at $`t`$, and integrate in the horizontal direction after the above bounds. The complete residue sums and the two half-width intervals in the odd case give exact Fourier orthogonality, so
```math
\begin{split}
 \|G\|^2&\le3\sum_{\ell=1,N}\int_t^\infty\sqrt y\,U(y)D_\ell(y)\,dy,\\
 \|B_2\|^2&\le\sum_{\ell=1,N}\int_t^\infty\sqrt y\,
       \left(U(y)D_\ell(2y)+T_0(y)D_\ell(y/2)/4\right)dy.
 \end{split}
```
For a lower bound on $`\|G\|^2`$ take the full width at $`y\ge1`$, replace $`U(y)`$ in the first integral by the lower bound $`0.99`$ on $`|\theta|^2`$, and keep $`n\le128`$ at $`\ell=N`$. The upper integrals are evaluated using Jensen's inequality
```math
\int_t^\infty\sqrt y\, e^{-c y}\,dy
                      \le\frac{e^{-ct}}c\sqrt{t+1/c}.
```
At $`t=1`$ a lower bound is $`e^{-c}\max(1,\sqrt\pi/(2\sqrt c))/c`$ by integrating $`1`$ and $`\sqrt{y-1}`$ separately.

For $`b(z)=-\log(y^6|\Delta(z)|)`$ we have
$`b(z)\le 2\pi y-6\log y+0.11`$ on this strip, by $`24r/(1-r)^2<0.11`$. The majorant is positive. To bound $`(f,f)\bar b_f`$ in [`dyadic-square.md`](dyadic-square.md) §6 use the two $`D_\ell(y)`$ again with this majorant and without $`\sqrt y`$. The required integral against $`e^{-cy}`$ is at most
```math
\frac{e^{-ct}}{c}\left(2\pi(t+1/c)+1-\frac6{1+ct}\right).
```
Indeed $`-6\log t+0.11<1`$, and after integration by parts use $`E_1(v)\ge e^{-v}/(1+v)`$ by Jensen's inequality.

The script gives upper bounds $`29.074,8.539,107`$ on the two squared norms and $`(f,f)\bar b_f`$ and checks the stated lower bound. Now (2) gives the bound on $`\|F\|`$. Use $`(f,f)=40\mathcal A_E/(8\pi^2)`$ and $`\mathcal A_E>9.73`$ from [`dyadic-short.md`](dyadic-short.md). Formula (10) of [`dyadic-square.md`](dyadic-square.md) with $`b(i)<6.4,\ -\zeta'(2)/\zeta(2)<0.571`$ gives $`C_E<5`$. This proves (4).

## 3. Two strip bounds

Consider $`L=P_1 U`$, where $`U`$ has the original level-$`4N`$ law. Let $`Y_0=1/(16N)`$, and take horizontal width one throughout. We have
```math
\int_{y>Y_0}|L|^2\,d\mu\le4\|L\|^2,\qquad
 \int_{y>4Y_0}|L|^2\,d\mu\le\tfrac83\|L\|^2,\qquad
                d\mu=dX\,dy/y^2 .                                  \tag{5}
```
For the first, $`\widetilde L(z)=L(z/4)`$ has invariant absolute value on $`\Gamma_0(4N)`$. Indeed the permutation $`j\mapsto j'`$ for $`g_j z=(z+j)/4`$ of [`dyadic-transfer.md`](dyadic-transfer.md) §1 is a translation modulo four, since $`ad\equiv1`$ and $`a\equiv d\bmod4`$. Hence the additive character introduces only a common phase. Apply the strip estimate of §3 there to $`\widetilde L`$ at height $`4Y_0`$. Dilation preserves the norm and $`|\widetilde L|`$ has period one, giving the factor four. On the lower strips $`I_r=(2^{-r-1}Y_0,2^{-r}Y_0]`$ the corresponding factor is $`4\pi 2^{r+1}`$.

For the second bound, put $`M=Q W U`$. Since $`\|P_1 U\|^2=(3/8)\|M\|^2`$ we have $`P_1 W P=0`$, so $`L=P_1 W M`$. Therefore
```math
\widetilde L=e^{-\pi i/4}\frac14
                  \sum_{j=1}^4 i^{-j} M|L_N T^{j-1}
```
by the product calculation in [`dyadic-quadratic.md`](dyadic-quadratic.md) §2. The four matrices represent distinct cosets of $`\Gamma_0(4N)`$ in $`\Gamma_0(N)`$ by their bottom rows modulo four. Above $`1/N`$ a width-one strip embeds in the level-$`N`$ quotient by the same determinant estimate. Its four translates by the indicated representatives are therefore disjoint in the level-$`4N`$ quotient up to null sets. Cauchy–Schwarz bounds the integral of $`|\widetilde L|^2`$ there by $`\|M\|^2/4`$. This gives the second inequality in (5).

For a real kernel $`K(y)`$ use the functional
```math
J_K(L)=8\pi\int_0^\infty y^{-5/4}K(y)
           \sum_{u>0\ \mathrm{odd}}e^{-2\pi u^2 y}\widehat L_{u^2}(y)\,dy .
```
Let $`K_j=(-1)^{2^j}B(y/4^j)`$ with $`B`$ from [`dyadic-transfer.md`](dyadic-transfer.md). We require the seven kernels $`K_j`$ for $`0\le j\le6`$ and
```math
K_\pm=\sum_{j=0}^6(\pm z_0)^j K_j,
                  \qquad z_0\in\{9/10,24/25\}.
```
For a height interval $`I`$ put
```math
I(K)=\int_I y^{-1/2}h(y)|K(y)|^2\,dy,\qquad
  h(y)=\sum_{u>0\ \mathrm{odd}}e^{-4\pi u^2 y}
         \le\min\!\left(\frac1{8\sqrt y},
                    \frac{e^{-4\pi y}}{1-e^{-32\pi y}}\right).
```
Use Poisson summation at a half-integer shift and the alternating Gaussian sum for the first estimate, and the squared gaps for the second.

Take intervals $`I_l=(Y_0,4Y_0],\ I_h=(4Y_0,2^{14}Y_0]`$, with calculated upper bounds $`l,h_0`$ on their two integrals $`I(K)`$, respectively. In each case $`h_0\ge2l`$. By (5), Bessel and Cauchy–Schwarz, the contribution from their union is bounded by
```math
16\pi\left(\sqrt{l/3}+\sqrt{2h_0/3}\right)\|L\|.
                                                                      \tag{6}
```
Indeed writing $`t`$ for the fraction of $`4\|L\|^2`$ in $`I_h`$, maximize $`\sqrt{(1-t)l}+\sqrt{t h_0}`$ for $`0\le t\le2/3`$. This applies also to combinations of $`L_j`$, by taking the corresponding combination of $`U`$.

For $`K_j`$ add to the norm bound in (6) at most
```math
16\pi\sum_{r\ge0}\sqrt{\pi 2^{r+1}\log(2)/8}\,
                  \frac{\exp(-\pi 4^j 2^r)}{\pi 4^j 2^r}             \tag{7}
```
on the low strips. This follows from $`|B(y)|\le E_1(\pi/(16Ny))`$ and $`E_1(v)\le e^{-v}/v`$. The sum over all $`j\ge0`$ in (7) is below $`0.548`$, and that over $`j\ge1`$ is below $`0.0001`$. One may sum $`r=0,1`$ separately, use ratio at most $`0.001`$ after $`r=2`$, and bound $`j\ge1`$ by the $`j=1`$ contribution times $`1.001`$.

On $`y>2^{14}Y_0>2.63`$ we have $`|K|\le7(8+y)`$ for all nine kernels, by bounding $`E_1(v)`$ by $`1+(-\log v)_+`$. With $`h(y)\le2e^{-4\pi y}`$ the extra norm is below $`0.0002`$, by integrating the exponential times the quadratic and replacing $`y^{-1/2}`$ by one. Thus for (6) the program adds $`0.55`$ for $`K_0,K_\pm`$ and $`0.001`$ otherwise.

Finally, for $`j\ge7`$ let $`A=\pi 4^j/(16N)`$. We have $`|K_j|\le(y/A)e^{-A/y}`$ and $`h(y)\le e^{-2\pi y}/\sqrt y`$, the latter by extracting $`e^{-2\pi y}`$ and comparing the remaining Gaussian with its integral. On the strip $`y>Y_0`$ use the first estimate in (5) and $`2A/y+\pi y\ge2\sqrt{2\pi A}`$. The resulting functional norm is at most
```math
16 A^{-1} e^{-\sqrt{2\pi A}}.
```
The sum for $`j\ge7`$, including (7), is below $`0.002`$. Since $`\|L_j\|\le\|F\|<6.61`$, their total contribution to the off-diagonal is below $`0.02`$.

## 4. Interpolating two neighboring inputs

For the kernel norms in the order $`K_0,\ldots,K_6,K_+,K_-`$, the following are upper bounds, rounded up here. The script uses its original rational bounds.
```math
\begin{array}{c|rrrrrrr|rr}
 z_0&0&1&2&3&4&5&6&+&-\\ \hline
 9/10 &90.478&58.226&33.093&14.284&3.657&0.360&0.013&31.110&124.520\\
 24/25&90.478&58.226&33.093&14.284&3.657&0.360&0.013&35.456&125.971
\end{array}
```
Take $`z_0=9/10`$ if $`a\le14`$, and $`24/25`$ otherwise. By [`dyadic-square.md`](dyadic-square.md) §2 the off-diagonal equals $`\sum_{j\ge0}J_{K_j}(L_j)`$. The first seven summands together equal
```math
J_{K_+}\left(\frac{L_1+z_0 L_0}{2z_0}\right)
 -J_{K_-}\left(\frac{L_1-z_0 L_0}{2z_0}\right)
 +\sum_{j=2}^6 J_{K_j}(L_j-z_0^{j-r}L_r),\qquad r=j\bmod2 .
```
Use the triangle inequality with (3), taking $`c=4,-2/5,0`$ for the three kinds of terms, respectively. Call this upper bound plus $`0.02`$ for the rest $`U_a`$. Both signs of $`c`$ are allowed by (4).

Use the diagonal error bound (2) of [`dyadic-scattering.md`](dyadic-scattering.md) with $`\log(1+\sqrt2)<0.882`$ and (4). We obtain
```math
H(R_a)<1.422(a-1)+5+\frac{400}{973}\left(U_a+\frac{112}{\sqrt D}\right).
                                                                      \tag{8}
```
Here $`H(R_a)=4M(D)/\mathcal A_E`$ and the coefficient of $`\log D`$ in the height is $`80/39`$. The upper bounds on $`10 H(R_a)`$ from (8), in order starting at $`a=9`$, are
```math
\begin{array}{rrrrrrrrrrrrrrrrr}
605&558&529&511&500&493&487&484&484&487&490&495&501&509&517&526&535\\
545&555&565&576&587&598&609&620&632&644&656&668&680&692&705&717&730 .
\end{array}
```
This proves (1) subject to the numerical checks described next.

## 5. Rational certification of integrals and maxima

Run in the [checks directory](../checks/) with Python 3.10 or later and assertions enabled. Keep the dependencies of [`dyadic-forward.md`](dyadic-forward.md) in that directory.

```sh
python3 -B dyadic-effective.py
```

All decisions use integers or rational numbers. The elementary bounds in the script can be checked as follows.

* **Fixed-point functions.** Use scale $`S_0=10^{24}`$. The floors for $`\pi,\log2`$ follow by Machin's formula with the alternating arctangent series and the series for $`2\operatorname{arctanh}(1/3)`$. For the first, the error after 24 terms is at most $`20/(49\cdot5^{49})`$. To compute other logarithms, reduce to $`[1,2)`$ using powers of two. The same hyperbolic series through degree 53 has remainder at most $`2(1/3)^{55}/(55(1-1/9))`$, so the total log error is below $`100/S_0`$. For $`\exp(-x)`$ use the bounds $`(1-x/2^{20})^{2^{20}}`$ when the base is nonnegative and $`(1+x/2^{20})^{-2^{20}}`$, rounding after each squaring toward the required side. The upper bound $`1/S_0`$ suffices at $`x\ge64`$. Square roots use integer square roots with one last unit added for upper bounds.
* **Constants.** The harmonic sum at 500 with correction $`-1/(2n)`$ gives $`\gamma`$ to within $`1/(12n^2)`$ from below by the trapezoidal error for $`1/x`$ on $`[n,\infty)`$ or the Euler summation formula. In particular $`0.577215<\gamma<0.577217`$. Sum $`\zeta(2),-\zeta'(2)`$ through 200 and use integral tails. For $`q=e^{-2\pi}`$ the bounds $`0.0018674<q<0.0018675`$ imply $`2\pi+24q<b(i)<2\pi+24q/(1-q)^2`$.
* **Input sums.** Count points directly using the quadratic character of $`4x^3+4x^2-8x+1`$ at odd primes, with $`a_2=-2`$. The singular reduction at $`389`$ gives $`a_{389}=1`$. Use multiplicativity and the good or multiplicative Hecke recursion. Beyond 4096, $`a_n^2\le4n^2`$ by the Hasse bound and the elementary divisor estimate. All exponential arguments at the cutoff height satisfy $`ct\ge n/72`$. The successive majorants $`4n^2e^{-n/72}`$ have ratio below $`0.987`$. Even with a multiplier of $`1000`$ for all other factors in the upper integrals of §2 the omitted sums are below $`0.001`$ each.
* **Kernel values.** Write $`B(y)=B_*(y)-B_*(y/N^2)/N`$, where $`B_*`$ is the function $`b_1`$ of [`dyadic-scattering.md`](dyadic-scattering.md) §3. It is increasing by the alternating derivative series there. On $`16Ny\le2^{14}`$ the omitted term is bounded by $`E_1(\pi N^2/2^{14})/N<10^{-12}`$. For $`16Ny\ge64`$ approximate $`B_*(y)`$ by
```math
\frac\pi4\big(\log(16Ny)+\gamma-4\log2+b(i)/3-\log\pi\big)
```
by (6) there and (13) of [`dyadic-square.md`](dyadic-square.md), with error at most $`(\pi/2)E_1(4\pi)<5\cdot10^{-7}`$. The offset after the logarithm differs from $`-1.23075`$ by less than $`0.00007`$. At lower arguments use the alternating sum over positive odd $`j`$ of $`E_1(x)/j,\ x=\pi j^2/(16Ny)`$. Stop once the lower bound on $`x`$ reaches 16. The omitted terms together are bounded by $`e^{-16}/16`$. For included terms use
```math
E_1(x)=-\gamma-\log x-\sum_{k\ge1}
                                  \frac{(-x)^k}{k\,k!}
```
through 90 terms. Here $`j\le 19`$ and $`x<16.01`$. The alternating tail is below $`10^{-20}`$. The argument error in forming powers is at most $`500/S_0`$ for included terms, since $`j^2/(16Ny)<6`$. For the summed series the resulting error is bounded by $`500e^{16.01}/S_0`$, and the errors from truncating the successive powers divided by factorials are bounded by $`90(e^{16.01}+1)/S_0`$, by propagating each single rounding error. These errors and the logarithm error are below $`10^{-11}`$, apart from $`10^{-6}`$ allowed separately for $`\gamma`$. Thus $`0.0002`$ covers the total error in each value of $`B`$.
* **Kernel quadrature.** Subdivide each dyadic interval $`16Ny\in[2^k,2^{k+1}]`$, $`0\le k<14`$, into 64 equal parts. Use the two endpoints with the error allowance just proved and monotonicity of $`B_*`$ to enclose each kernel on each part, adding intervals with their signs for $`K_\pm`$. The decreasing factor $`y^{-1/2}h(y)`$ is bounded at the left endpoint. This gives $`l,h_0`$ for (6).
* **Polynomial maxima.** Put $`x=2t-1`$ and generate $`2^n b_n(2t-1)`$ by the recurrence. For a polynomial $`\sum_i a_i t^i`$ of degree at most $`d`$, its Bernstein coefficients in degree $`d`$ are $`\sum_{i\le j}a_i\binom ji/\binom di`$. The value lies between the extreme coefficients on $`[0,1]`$ by the binomial theorem. Convert $`2(1-t)q(2t-1)^2`$ and round all coefficients up in units of $`1/S_0`$. During midpoint subdivision by de Casteljau's algorithm round every average up. On each interval divide the maximum by the smaller endpoint of the positive affine denominator in (3). Keep a positive running value updated by the rounded endpoint ratios. Discard an interval only when its upper bound is at most $`1.01`$ times this value, and subdivide otherwise. Hence $`1.01`$ times the final value bounds the desired maximum.

## 6. Arithmetic comparison

It suffices to treat $`9\le a\le42`$ by [`dyadic-combined.md`](dyadic-combined.md) and [`dyadic-forward.md`](dyadic-forward.md). In this section write $`W_a`$ for the integer $`W`$ of [`dyadic-combined.md`](dyadic-combined.md), and use the quartic order $`O`$, its basis $`1,X,Y,Z`$, unit normalization $`R=\pi P`$, height functional $`\lambda`$ and Gram matrix $`G`$ of [`dyadic-units.md`](dyadic-units.md). The bound $`H(R)>1.477\sqrt{W_a}`$ gives $`W_a<2444`$, so it is one or a single prime by the lower bound $`239`$ there.

Apply the 144 vertices of [`dyadic-combined.md`](dyadic-combined.md) §1 at $`\eta=0`$ to $`\lambda`$ when $`k\le A\le2k`$. When $`A\ge2k`$, normalize the matrix down by $`2k/A`$. Its entries satisfy the homogeneous inequalities on the slice $`2k`$, with the eight known vertices of [`dyadic-units.md`](dyadic-units.md). This scaling can only reduce every quadratic value. Thus in both cases the cofactors at the combined vertex list, with the inverse diagonal convexity of [`dyadic-combined.md`](dyadic-combined.md) §3, bound the coordinates of $`\pi`$ up to overall sign by
```math
[0,15]\times[-13,13]\times[-10,10]\times[-12,12].
```
Enumerate these columns and for each candidate prime norm take the minimum of $`\lfloor10\lambda(\pi^2)\rfloor`$ over the columns and the vertex list, capped at 730. This is a valid lower bound on $`10 H(R)`$ under the corresponding division hypothesis. Test it against §4 at every layer.

For the class $`15\bmod32`$ and $`35\le a\le42`$, apply (6) of [`dyadic-forward.md`](dyadic-forward.md) with its spectral bound, using the actual trace at $`\ell`$ in (4) there. Its proof through §5 applies here verbatim, since the starting four steps and the reduction to the edge walk only require $`j=a-8\ge2`$ and the short path injectivity at these starting depths, which holds already at $`\ell=239`$. The short-walk parameter $`H`$ there uses the same condition $`4\cdot 2^{2(H+2)}<\ell^3`$. The range $`a\ge43`$ in that note was used to select the finite comparison in §6.

For the class $`17\bmod32`$ apply [`dyadic-combined.md`](dyadic-combined.md) for $`a>32`$ and (4) of [`dyadic-osculation.md`](dyadic-osculation.md) for $`d=16,\ t=142`$. Use also the following eight full-frame tests under (4) of [`dyadic-frames.md`](dyadic-frames.md), with $`q=2,\ b=32`$. The table gives the earliest layer at which each listed test is applied.
```math
\begin{array}{r|rrr}
   \ell&a&d&t\\ \hline
   401&29&5&125\\
   433&29&5&125\\
   593&30&5&125\\
   881&30&8&492\\
   977&31&6&209\\
   1009&31&6&209\\
   1201&31&7&329\\
   1297&31&8&494
\end{array}
```
Use $`L=\lfloor\ell/32\rfloor`$ terms per residue class with $`32L<\ell`$. For both cusp choices $`u=1,3`$, the script verifies independence of every nonconstant monomial of degree less than $`d`$ in (5) there, then inserts degree-$`d`$ columns whenever independent. At the final degree retain enough to attain the smaller of the two counts $`t`$, giving downward closure with the constant included. The nonconstant series start at positive powers so the constant is automatically independent. Each row has $`t<\ell`$ and
```math
2^{a-4}t>3120\big((\ell-1)d(\ell+t)+t(t-1)\big),
```
which excludes this and every higher layer. The final list in the script gives exactly the upper limits in the opening table.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).

The companion calculation is in [`dyadic-effective.py`](../checks/dyadic-effective.py).
