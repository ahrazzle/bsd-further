# Three local norms for testing a missing divisor

Keep $`a\ge4,\ D=2^{a-1},\ n=D/2,\ 0\ne P\in L,\ h=h(P)`$ from [`dyadic-minimum.md`](dyadic-minimum.md) §6. Let $`x=x(P)`$ and let $`A(X)`$ be its primitive integral polynomial of degree $`n`$, with leading coefficient $`2^h b^2`$ for an odd positive integer $`b`$. Write
```math
C_0=A(0),\qquad C_1=A(1),\qquad
      C_2=2^{n-\min(n,h)}A(1/2),
\quad g_h=\frac12+\frac{23h+4\min(n,h)}{32n}\log2 .
```
Then $`C_0,C_1,C_2`$ are positive odd integers and
```math
\boxed{\quad D_0=b^{46} C_0^4 C_1 C_2^4
                   <\exp\big(32n(H(P)-g_h)\big),\qquad
                       3^5\mid D_0 .\quad}                        \tag{1}
```
This combines the archimedean bound of [`dyadic-green.md`](dyadic-green.md) with the leading coefficient information in [`dyadic-minimum.md`](dyadic-minimum.md) (12)–(13).

## 1. Norm identities and a test

All norms below are from $`B_{a-1}`$ to $`\mathbb Q`$, also equal to the dyadic local norm since two is totally ramified. This field is totally imaginary since the defining odd reflection is not conjugate to complex conjugation. Thus the three polynomial values are positive. At the dyadic place $`x`$ has normalized valuation $`-h/n`$, where $`h`$ is odd, giving the oddness assertions. Indeed
```math
\mathrm N(x)=\frac{C_0}{2^h b^2},\quad
          \mathrm N(x-1)=\frac{C_1}{2^h b^2},\quad
          \mathrm N(2x-1)=\frac{C_2}{2^{(h-n)_+} b^2}.
```
Apply [`dyadic-green.md`](dyadic-green.md) (2), averaging over conjugates and using the exact finite contribution $`\log(2^h b^2)/n`$. Substitution gives (1), including the divisibility by comparing the contributions over three in §1 of that note with $`D_0`$.

Suppose the candidate $`P`$ arises from odd division as in [`dyadic-minimum.md`](dyadic-minimum.md) §6. On the formal group the division is unique. Given the resulting dyadic $`x`$, form three units
```math
t_0=2^{-h}\mathrm N(1/x),\quad
    t_1=\mathrm N(1-1/x),\quad
    t_2=\begin{cases}
      \mathrm N(1-2x)&h<n,\\
      \mathrm N(1-1/(2x))&h>n .
    \end{cases}
```
Here the impossible case $`h=n`$ has been omitted. Then, modulo any $`2^q`$ to which the units are known, one must have
```math
\begin{split}
 C_0&\equiv b^2/t_0,\qquad C_1\equiv C_0 t_1,\\
 C_2&\equiv
       \begin{cases}
          b^2 t_2 & h<n,\\
          C_0 t_2 & h>n .
       \end{cases}
 \end{split}                                                       \tag{2}
```
With an upper bound $`U`$ for $`H(P)`$, enumerate the positive odd integers
```math
b< \min\left\{
   \exp\big(32n(U-g_h)/46\big),\
   \exp\big((n(U-0.254)-h\log2)/2\big)\right\}.
```
The second bound uses $`g>0.254`$ at infinity. For each $`b`$, the least positive representatives in (2) give lower bounds on the corresponding integers. If their product with exponents as in (1), including the factor $`b^{46}`$, already exceeds the upper bound there with $`H(P)`$ replaced by $`U`$, this $`b`$ is impossible. The same holds on equality. Also $`C_0<\exp(n(U+0.083))`$ by the other archimedean estimate in [`dyadic-green.md`](dyadic-green.md) §2 and the identity for $`\mathrm N(x)`$. This test retains odd common factors among the polynomial values. Failure for all $`b`$ excludes the division. A pass by itself does not imply divisibility.

For example at $`n=32,h=23,U=1`$, $`g_h>0.920`$, so it suffices to consider $`b=1,3,5`$. The size restrictions above apply even without enough precision for unique rational reconstruction.

## 2. Congruences without a computed local point

For a positive integer $`k`$ start at $`k_n=k`$, and successively put
```math
k_{m/2}=\min\{k_m,\lfloor(k_m+m+1)/2\rfloor\},
                      \qquad m=n,n/2,\ldots,2 .
```
Write $`s_n(k)=k_1`$. Then $`t_1\equiv1\bmod 2^{s_n(h)}`$ and $`t_2\equiv1\bmod 2^{s_n(|n-h|)}`$.

Indeed, at each step the totally ramified quadratic field extension with top field of absolute degree $`m`$ has different exponent $`m+1`$ by [`dyadic-minimum.md`](dyadic-minimum.md) §1, including exponent three for $`\mathbb Q_2(\sqrt{-2})/\mathbb Q_2`$. If $`v(z)\ge k_m`$ in integer valuations upstairs, its norm has valuation at least $`k_m`$ downstairs. Its trace has valuation at least $`\lfloor(k_m+m+1)/2\rfloor`$ there, by dividing by the corresponding power of a downstairs uniformizer to land in the inverse different. Now expand $`\mathrm N(1+z)=1+\mathrm{Tr}(z)+\mathrm N(z)`$. The initial upstairs exponents for $`t_1,t_2`$ are $`h,|n-h|`$ respectively, proving the claims.

At $`n=32`$ these observations give
```math
D_0\ge
          \begin{cases}
                129\cdot33^4& h=23,\\
                81^4& h=27 .
          \end{cases}                                              \tag{3}
```
If $`b>1`$ its power alone suffices. For $`b=1`$ the congruences give $`C_1\equiv C_0\bmod64`$ and $`C_2\equiv1`$ modulo $`32`$ or $`16`$, respectively. At the anti-rational place over three from [`dyadic-green.md`](dyadic-green.md) §1 there is no pole since $`b=1`$. Hence $`2x-1`$ vanishes there and $`3\mid C_2`$. In particular $`C_2\ge33`$ in either case. If the rational place has $`x=0`$ or $`1`$ modulo three, then $`3\mid C_0 C_1`$. The positive odd integers $`C_0,C_1`$ then give $`C_0^4 C_1\ge129`$. In detail when $`C_0=1`$, the first multiple of three congruent to one modulo 64 is $`129`$. If $`C_1=1`$, the same applies to $`C_0`$, and when both exceed one use $`3^5`$. In the remaining case $`x=-1`$ modulo three at both places, so $`9\mid C_2`$. The places are distinct on $`B_{a-1}`$ since the rotations representing them differ by $`D/4`$, nonzero modulo $`D/2`$ and not identified by the defining reflection coset. The least positive multiples of nine congruent to one modulo $`32`$ or $`16`$ are $`225`$ or $`81`$, proving (3).
