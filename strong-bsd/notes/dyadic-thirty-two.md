# The first two residual primes modulo thirty-two

Let $`a\ge6,\ m=2^{a-3}`$. For the odd index $`J_a`$ of [`dyadic-reflection.md`](dyadic-reflection.md) we have
```math
\gcd(J_a,79\cdot113)=1.
```
Thus [`dyadic-fricke.md`](dyadic-fricke.md) excludes all prime divisors outside the classes $`\pm1\bmod16`$, and the following statement adds detail for the two classes $`15,17\bmod32`$. Write
```math
W_a=\left(\prod_{\substack{\ell\mid J_a\\
              \ell\equiv15,17\bmod32}}
                  \ell^{v_\ell(J_a)}\right)^{4/m}.
```
Then $`W_a`$ is an integer with all prime factors at least $`239`$, and
```math
W_a < 94\,371\,840\,000.
```
Indeed the two specified congruence classes are exactly the primes with $`v_2(\ell^2-1)=5`$. Use [`dyadic-marked.md`](dyadic-marked.md) with $`h=5,\ g=4`$, together with [`dyadic-fricke.md`](dyadic-fricke.md), to get $`W_a<(1200\cdot4^4)^2`$. The primes below $`239`$ in these classes are $`17,47,79,113`$. The first two were already excluded by [`dyadic-graph.md`](dyadic-graph.md). This estimate alone gives at most four prime factors counted with multiplicity, since $`239^5>94\,371\,840\,000`$.

The checks for $`79,113`$ use [`dyadic-thirty-two.py`](../checks/dyadic-thirty-two.py), [`dyadic-fricke.py`](../checks/dyadic-fricke.py), [`dyadic-graph.py`](../checks/dyadic-graph.py) and [`dyadic-linear.cc`](../checks/dyadic-linear.cc), with Python 3.10 or later and C++17. Keep assertions enabled.

```bash
g++ -std=c++17 -O3 -Wall -Wextra dyadic-linear.cc -o dyadic-linear
python3 -B dyadic-thirty-two.py ./dyadic-linear
```

The graph and specialization calculation is identical to [`dyadic-fricke.md`](dyadic-fricke.md) §1. Use the indicated sign of Frobenius and impose the negative Fricke sign. At $`a=6,7`$ the program tests the full CM lists by taking the greatest common divisor of the value polynomial and $`X^{2^{a-2}}+1`$ over $`\mathbb F_\ell`$. The gcd is constant in each case. For $`a\ge8`$, the parent depth is $`n=a-5\ge3`$. The short test of [`dyadic-graph.md`](dyadic-graph.md) §2 applies with $`32`$ leaves and $`16`$ frame checks.

Starting at all four possible depth-three states obtained by the prescribed first step and two nonbacktracking steps, the program uses depth-first search to find a good path returning to a state already on that path. The path stack keeps only states passing all frame checks. A return to an active state produces the cycle and proves existence of a good state at every depth at least three. The table gives the greatest Fricke transport depth, dimension with both signs imposed, and the starting depth and length of the cycle.

| $`\ell`$ | $`r`$ | $`\delta`$ | depth for Fricke | dimension | cycle starts | period |
|---:|---:|---:|---:|---:|---:|---:|
|79|751|+|18|6019|316|380|
|113|347|+|17|2779|958|501|

These checks give the two asserted nondivisibilities independently of the simultaneous height estimate.
