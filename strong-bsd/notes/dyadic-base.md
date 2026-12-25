# Exact initial values for the dyadic tower at 389

Use the notation, rank results and inputs of [`dyadic-tower.md`](dyadic-tower.md) and [`dyadic-reflection.md`](dyadic-reflection.md). In particular the low-corank theorem over $`\mathbb Q`$ applies to the three twists of $`E:y^2+y=x^3+x^2-2x`$ by $`b=2,-2,-1`$, of respective ranks $`1,0,1`$. We prove
```math
\#\mathrm{Ш}(E^{(b)}/\mathbb Q)=1\quad (b=2,-2,-1),\qquad
      Y_2=\pm P',\qquad x(P')=1/8,\quad 2y(P')+1=3/(8\sqrt2).
```
Consequently $`\Delta_{E^{(-1)}}(B_a)=\prod_{j=3}^a J_j^2`$ and $`\Delta_E(B_a)=\Delta_E(\mathbb Q)\prod_{j=3}^a J_j^2`$. The rational rank-two coefficient remains in the latter equality.

## 1. Generators

The two points on $`E`$ used for the positive ranks have coordinates
```math
(x,2y+1)=\left(1/8,3/(8\sqrt2)\right),\quad
                \left(-13/4,33i/4\right),
```
respectively. They lie in the minus eigenspaces for $`\mathbb Q(\sqrt2)`$ and $`\mathbb Q(i)`$, which identify with the rational twists by $`2`$ and $`-1`$. The three twists have trivial rational torsion since their points embed in $`E(H_2)`$.

On the minus eigenspace the coordinate $`x`$ is rational. Write $`x=u/v`$ in lowest terms and $`M=\max(|u|,|v|)`$. Under doubling the numerator and denominator become
```math
F=u^4+4u^2v^2-2uv^3+3v^4,\qquad
 G=4u^3v+4u^2v^2-8uv^3+v^4 .
```
These are coprime. At primes dividing $`v`$ use $`F`$, and at two with $`v`$ odd use $`G`$. At odd primes with $`v`$ a unit, put $`D(x)=4x^3+4x^2-8x+1`$. Then $`G(x,1)=D(x)`$ and $`F(x,1)=(D'(x)/4)^2-(2x+1)D(x)`$. Common vanishing requires a singular reduction. At 389 both quadratic fields are unramified and reduction stays $`I_1`$, so every local point reduces to the smooth locus. All other odd fibers are good.

We have $`M^4\le F\le\max(|F|,|G|)\le17M^4`$, the lower bound following from $`4u^2-2uv+3v^2\ge v^2`$. Iterating gives
```math
\log M\le B_{\rm abs}(P,P)\le\log M+\tfrac13\log17 .
```
The height is unchanged under twist identification since the two $`x`$-heights differ by a bounded amount before passing to the canonical limit. If either displayed point were a multiple of index at least two of a generator $`R`$, then
```math
h_x(R)\le(\log13+\tfrac13\log17)/4<\log3 .
```
At $`x=0,1,-1,2,-2,1/2,-1/2`$ the values of $`D`$ are $`1,1,9,33,1,-3/2,11/2`$. None belongs to $`2\mathbb Q^{\times2}`$ or $`-\mathbb Q^{\times2}`$. This proves both generator claims.

## 2. Lower bounds for the BSD denominators

The two nonzero regulators are at least $`\log8`$ and $`\log13`$. The primitive real and imaginary period lengths $`\omega_+,\omega_-`$ on $`E`$ are both larger than $`\pi/2`$. Indeed the three roots $`e_1>e_2>e_3`$ of $`D`$ lie in $`(1/2,1),(0,1/2),(-3,-2)`$, and the two cycles through infinity have lengths
```math
\int_0^\infty\frac{dt}{\sqrt{t(t+b_1)(t+b_2)}}
        >\int_0^\infty\frac{dt}{\sqrt t(t+4)}=\pi/2 ,
```
using the two positive differences from the extreme root at the relevant end.

For $`b=\pm2`$ the real periods of the twists are $`\sqrt2\,\omega_\pm`$ as in §5 of [`dyadic-reflection.md`](dyadic-reflection.md). For $`b=-1`$ take $`X=-4x,\ Y=-4i(2y+1)`$, giving
```math
Y^2=X^3-4X^2-32X-16,\qquad
           dX/(2Y)=\omega_E/(2i).
```
The discriminant is $`2^{12}\cdot389`$. A nonminimal model at two would imply good reduction there, impossible since twisting the good representation by the ramified character of $`\mathbb Q_2(i)`$ gives nontrivial inertia on an odd Tate module. The real period is therefore $`\omega_-`$, using both components. Only the lower bound one for finite component orders is needed.

## 3. Short upper bounds for the leading terms

Write $`\chi_b`$ for the quadratic character of twist $`b`$. Its conductor $`f_b`$ is $`8,8,4`$ in the order $`2,-2,-1`$. These are coprime to 389 and the twisted conductors are $`389 f_b^2`$. Set $`z_b=2\pi/(f_b\sqrt{389})>1/26`$. With $`a_n`$ the normalized coefficients of $`E`$, the central value in rank zero and the derivative in rank one are respectively
```math
2\sum_{n\ {\rm odd}}\frac{a_n\chi_b(n)}n e^{-nz_b},
   \qquad
   2\sum_{n\ {\rm odd}}\frac{a_n\chi_b(n)}n E_1(nz_b),\qquad
   E_1(t)=\int_t^\infty e^{-x}\frac{dx}{x}.
```
These follow by splitting the completed Mellin integral at its symmetry point, using the signs fixed by the analytic ranks. In rank one integrate the logarithmic kernel by parts.

Here are all data needed for rational bounds. For $`n=1,3,\ldots,39`$ the $`a_n`$ are
```math
1,-2,-3,-5,1,-4,-3,6,-6,5,10,-4,4,4,-6,4,8,15,-8,6 .
```
For odd primes up to 39 these can be obtained as $`-\sum_{x\bmod p}(D(x)/p)`$, then by multiplicativity and $`a_{p^k}=a_pa_{p^{k-1}}-pa_{p^{k-2}}`$. The respective character lists, repeated with period four on these odd indices, are
```math
(1,-1,-1,1),\quad (1,1,-1,-1),\quad (1,-1,1,-1).
```
Put $`\rho=26/27`$, so $`e^{-nz_b}\le\rho^n`$. In rank one use $`E_1(t)\le\log(1+1/t)`$ by $`e^{-x}\le1/(1+x)`$. An upper bound $`w_n`$ on the derivative weight is therefore $`4`$ for $`n=1`$, $`3`$ for $`n=3`$, $`2`$ for $`5\le n\le15`$ and $`1`$ for $`17\le n\le39`$. Use $`w_n=\rho^n`$ in rank zero. In order $`2,-2,-1`$, direct addition gives
```math
2\sum_{\substack{1\le n\le39\\ n\ {\rm odd}}}
           \frac{\max(a_n\chi_b(n),0)}n w_n
                 <22,\quad 6,\quad 19
```
respectively. Beyond these terms use $`E_1(t)\le e^{-t}/t`$ and $`|a_n|\le2n`$. Each tail is bounded in absolute value by $`4\rho^{41}/(1-\rho^2)<12`$.

The resulting bounds $`34,18,31`$ are less than $`9`$ times the respective lower bounds $`\sqrt2(\pi/2)\log8,\sqrt2(\pi/2),(\pi/2)\log13`$. By the low-corank formula each Sha order is thus less than nine. It is an odd square by the two-primary vanishing and Cassels–Tate, hence one. The first nontrivial character calculation in §5 of [`dyadic-reflection.md`](dyadic-reflection.md) now gives index one for $`Y_2`$, proving the claimed identification up to sign.
