# Extending the short derivative estimate through level twenty

The conclusion of [`dyadic-short.md`](dyadic-short.md) holds for $`6\le a\le20`$. The two extra levels use its original computation and the following small supplement.

```sh
g++ -std=c++17 -O3 -Wall -Wextra dyadic-bridge.cc -o dyadic-bridge
./dyadic-bridge
```

Keep $`Y=8192,\ T=2^{24}`$, and put $`L=Y^2=2^{26}`$. On levels $`19,20`$ we have $`D\le2^{19}`$. The new diagonal cutoff is $`L`$ and the divisor sum of [`dyadic-short.md`](dyadic-short.md) §3 now goes up to $`L`$. An odd integer up to that bound has at most one prime factor larger than $`Y`$, to the first power. The program checks
```math
\begin{split}
 M&=\prod_{\substack{p\le Y\\p\equiv1\bmod4}}
  \left(1+\frac{2g_p}{p-1}\right)
 \left(1+\sum_{\substack{Y<p<L\\p\equiv1\bmod4}}\frac2p\right)<2.45,\\
 A&=\prod_{2<p\le Y}
 \left(1+\frac{|b_p|}{p^2}+\frac{|b_{p^2}|}{p^4}+\frac{48}{p^3}\right)
 \left(1+\sum_{Y<p<L}\frac{3+\chi_{-4}(p)}p\right)<500 .
 \end{split}
```
Products and sums are over primes. The supplementary check uses the same point counts, rounding of $`g_p`$, fixed-point scale and coefficient recursion as [`dyadic-short.cc`](../checks/dyadic-short.cc).

At $`t\le20`$, $`X=tD/c<L`$. In the notation of [`dyadic-short.md`](dyadic-short.md) §2,
```math
|B(X)|\le \sup_{0<W\le T}|B(W)|+A\log^+(t/5).
```
Indeed $`T\ge5D/c`$, and the absolute sum of the slopes of the individual terms of $`B`$ up to $`X=L`$ is at most $`A`$. For the omitted powers at $`p\le Y`$ use
```math
\sum_{k\ge3}\binom{k+3}3p^{-k}
          \le(20/p^3)/(1-7/12)=48/p^3.
```
The extra integral is at most $`4A K_0(5)<8`$, since $`K_0(5)\le e^{-5}\sqrt{\pi/10}<0.004`$ by $`\cosh v\ge1+v^2/2`$. The tail estimate at $`t>20`$ is unchanged since $`1+\log(20\cdot 2^{19}/0.159)<20`$. Hence the diagonal is below $`123.532+8`$.

In (7) of [`dyadic-short.md`](dyadic-short.md) one may use $`M`$ instead of $`E_*`$ for the split-prime factors, by the restriction on large prime factors. The inert-prime product $`C(h)`$ is unchanged. Thus in (9) the sums before multiplication by $`M`$ and $`8`$ have the same upper bounds $`10.733,\ 7.987`$ as in [`dyadic-short.cc`](../checks/dyadic-short.cc). The unit allowance for $`h>256`$ still suffices. Divisors $`d>L`$ still imply $`V>128`$. In the cumulative bound for the remaining tail replace $`15`$ by $`17`$, as $`\log D<14`$. This tail is at most
```math
\frac{80}3\left[128(17+48)e^{-0.159\cdot128}
                +\int_{128}^\infty(34+9V/8)e^{-0.159V}\,dV\right]<1 .
```
Therefore
```math
\mathcal L<123.532+8+8(2.45\cdot10.733+7.987)+2<408.
```
Section 1 of [`dyadic-short.md`](dyadic-short.md) excludes all primes $`7,9\bmod16`$ outside $`\{71,73,89,103,137\}`$ in the two extra layers as well.

The companion calculation is in [`dyadic-bridge.cc`](../checks/dyadic-bridge.cc).
