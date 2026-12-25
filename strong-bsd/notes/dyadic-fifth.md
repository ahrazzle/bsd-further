# At most eight possible products in the classes 15 and 17 modulo 32

Keep $`a\ge6,\ m=2^{a-3}`$ and $`W_a`$ from [`dyadic-thirty-two.md`](dyadic-thirty-two.md). Thus $`W_a`$ is the integer
```math
W_a=\left(\prod_{\substack{\ell\mid J_a\\
                      v_2(\ell^2-1)=5}}\ell^{v_\ell(J_a)}\right)^{4/m}
```
with prime divisors at least $`239`$. If it is composite, the following are the only possibilities.

| $`W_a`$ | Possible levels |
|---:|:---|
| $`239^2`$ | 57 through 77 |
| $`239\cdot241`$ | 58 through 75 |
| $`239\cdot271`$ | 63 through 77 |
| $`239\cdot337`$ | 73 through 77 |
| $`241^2`$ | 58 through 75 |
| $`241\cdot271`$ | 63 through 75 |
| $`241\cdot337`$ | 74 through 75 |
| $`271^2`$ | 69 through 78 |

We use the simultaneous division in [`dyadic-marked.md`](dyadic-marked.md) with $`h=5,\ e=4,\ g=4`$ and $`X=\sqrt{W_a}`$. The script [`dyadic-fifth.py`](../checks/dyadic-fifth.py) uses the affine arithmetic in [`dyadic-pell.py`](../checks/dyadic-pell.py). Run with Python 3.10 or later and assertions enabled. The large sieve computation for the mean at the lowest levels is already contained in [`dyadic-short.cc`](../checks/dyadic-short.cc) and [`dyadic-bridge.cc`](../checks/dyadic-bridge.cc).

## 1. The archimedean minimum

The point $`P`$ chosen as a shortest vector of $`IR`$ in [`dyadic-marked.md`](dyadic-marked.md) satisfies
```math
H(P)>1.64 .                             \tag{1}
```
The dyadic contribution is at least $`2\log2`$, as proved there. For the archimedean contribution we use the even Green function $`g_E`$ of [`dyadic-uniform.md`](dyadic-uniform.md) §4, written there as $`g`$. The curve $`E`$ has all its two-torsion real. In the uniformization by the real differential, complex conjugation preserves the period lattice and acts trivially on it modulo twice the lattice. Thus for every period $`\omega`$, both $`(\omega+\bar\omega)/2`$ and $`(\omega-\bar\omega)/2`$ are periods. We have a rectangular lattice with generators $`L,iM`$, $`L,M>0`$.

On this torus, $`g_E`$ has a minimum at the nonzero two-torsion point $`(L+iM)/2`$. To verify this, let $`K_t`$ be the ordinary heat kernel at zero with respect to Euclidean area. Up to a constant the Green function is
```math
4\pi\int_0^\infty (K_t(z)-1/(LM))\,dt .
```
Indeed the Laplacian is $`4\pi(1/(LM)-\delta_0)`$ by the heat equation, the same as for $`g_E`$. The difference is constant by Fourier expansion. The integral is convergent away from zero by the periodized Gaussian formula near $`t=0`$ and Fourier decay for large $`t`$.

The heat kernel factors into the two circle kernels, positive and each minimized at half the period. Here is an elementary check on a circle of length $`L`$. Put $`q=e^{-4\pi^2t/L^2}`$ and $`z=e^{2\pi ix/L}`$. The kernel times $`L`$ is $`\sum_{n\in\mathbb Z}q^{n^2}z^n`$, proportional by a positive constant to
```math
B(z)=\prod_{j\ge1}(1+q^{2j-1}z)(1+q^{2j-1}/z).
```
Indeed the product converges normally on compact annuli and $`B(q^2z)=q^{-1}z^{-1}B(z)`$, giving the Laurent coefficients by recurrence from the positive constant coefficient. Each paired factor on the unit circle is positive and minimized at $`z=-1`$. This proves the assertion simultaneously in the two directions.

At a nonzero two-torsion point with $`x`$-coordinate $`u`$, the defining duplication limit gives
```math
g_E=\tfrac14\log|F(u,1)|,\qquad
              F(u,1)=u^4+4u^2-2u+3,
```
since the second homogeneous coordinate becomes zero at the first step. The roots of $`4u^3+4u^2-8u+1`$ lie in $`(-\infty,0),(0,0.14),(0.5,1)`$ by signs. On all three intervals $`F>2.78`$, using the quadratic part alone. Therefore $`2\log2+\tfrac14\log2.78>1.64`$ suffices for (1).

## 2. A four-dimensional estimate

For a rank-$`j`$ Euclidean lattice let $`V`$ be its covolume and $`t`$ its shortest nonzero length. Write $`\gamma_j`$ for the supremum of $`t^2/V^{2/j}`$, finite by the packing argument in [`dyadic-marked.md`](dyadic-marked.md) §4. We give the short proof that $`\gamma_4\le\sqrt2`$.

In rank three scale $`t=1`$ and take a shortest vector $`v`$ and a shortest vector $`w`$ independent of it. Write $`u=\|w\|^2\ge1`$ and after sign choice $`0\le s=v\cdot w\le1/2`$, by minimality. They span the full lattice in their plane, since any additional coset would give a nonzero representative in the centered parallelogram of length strictly below $`\|w\|`$, contradicting minimality or primitivity of $`v`$. The plane lattice has covering radius at most the circumradius of the triangle $`0,v,w`$, namely
```math
R_0^2=\frac{u(1+u-2s)}{4(u-s^2)} .
```
Indeed this triangle and its central reflection tile the plane by translation, and the barycentric mean of the squared distances to the vertices is the squared circumradius minus the squared distance to the circumcenter. At the next parallel lattice layer, one may therefore find a vector of squared length at most $`V^2/(u-s^2)+R_0^2`$. It has squared length at least $`u`$, giving
```math
V^2\ge u(3u-1+2s-4s^2)/4\ge1/2 .
```
Thus $`\gamma_3\le2^{1/3}`$.

In rank four take a shortest vector of the dual lattice, of length $`\mu`$. The perpendicular section of the original lattice has covolume $`\mu V`$, since this primitive dual vector gives successive layers spaced by $`1/\mu`$. Thus $`t^2\le\gamma_3(\mu V)^{2/3}`$, while $`\mu^2\le\gamma_4 V^{-1/2}`$. Taking the supremum gives $`\gamma_4\le\gamma_3\gamma_4^{1/3}`$ as required.

Apply this to $`IR`$, with the covolume from [`dyadic-marked.md`](dyadic-marked.md) §4. By arithmetic-geometric mean the estimate there becomes
```math
H(P)\le2^{5/4} H(R)/X<2.379 H(R)/X.           \tag{2}
```
In particular
```math
X<270000 .                        \tag{3}
```
Otherwise (1)–(2) give $`H(R)>186000`$, hence $`a>96000=1500g^3`$ by (9) of [`dyadic-marked.md`](dyadic-marked.md) and the small-level bounds. The collision estimate in its §5 uses only this range and $`X<2ga`$, the latter automatic by (1)–(2) and $`H(R)<1.5a`$ there. It gives $`H(P)>0.17a/(200g^3)`$. Hence
```math
X<2.379\cdot1.5\cdot200\cdot4^3/0.17<270000,
```
a contradiction.

## 3. Finite comparison

For $`6\le a\le20`$, the calculation of [`dyadic-bridge.md`](dyadic-bridge.md) works throughout, as its hypotheses on $`D`$ are $`32\le D\le2^{19}`$. Use the actual printed upper bounds $`2.385,\ 101`$ for $`M,A`$ in that computation. The primitive mean is below
```math
123.532+4\cdot101\cdot0.004+8(2.385\cdot10.733+7.987)+2 ,
```
so $`H(R)<164`$ by $`\mathcal A_E>9.73`$. This height bound holds through $`a=28`$ by [`dyadic-siblings.md`](dyadic-siblings.md). Now (1)–(2) give $`X<239`$, which excludes every composite $`W_a`$ in this range.

For $`a\ge29`$ use the same auxiliary parameters as [`dyadic-siblings.md`](dyadic-siblings.md) §5 at $`a=29`$. Its separation condition remains true. With $`q_0=10^6,\ w=130000`$, the bounds $`u\le471881,\ s<472500\cdot10^6,\ s-t>151.5\cdot10^6`$, and the invariant and coefficient bounds $`4.164(a-1)+16,\ 14800`$, we get
```math
H(R)<1.965a+53.                          \tag{4}
```

The data in [`dyadic-fifth.py`](../checks/dyadic-fifth.py) give $`2951`$ pairs $`r,x`$, indexed by increasing primes $`\ell\equiv15,17\bmod32`$ in $`[239,270000)`$. For each pair the program verifies primality, the conditions on $`r`$ in [`dyadic-marked.md`](dyadic-marked.md), and that an affine point with the listed $`x`$-coordinate has exact order $`\ell`$ over $`\mathbb F_{r^2}`$ as in [`dyadic-pell.md`](dyadic-pell.md) §5. The data were found by testing factors of $`r+1\pm a_r`$ for inert primes. The checks are independent of the point counts used in the search.

Thus for such $`\ell`$ a necessary condition for divisibility of $`W_a`$ is
```math
2^{a-23}<(600ar)^2,
```
by (2)–(3) of [`dyadic-marked.md`](dyadic-marked.md). The largest $`r`$ is $`34653959`$ and all entries become excluded by $`a=105`$. In particular at $`a\ge108`$ every composite $`W_a`$ is impossible, since its least prime factor would be at most $`X<270000`$.

It remains to consider $`29\le a<108`$. Here $`X<400`$ by (1), (2) and (4). Thus a composite $`W_a`$ would be a product of exactly two primes counted with multiplicity, both less than $`700`$ since $`700\cdot239>400^2`$. Enforcing the last displayed necessary condition on both primes and the bound
```math
W_a < \big((2379/1640)(1.965a+53)\big)^2
```
gives the table by integer arithmetic. These constraints concern the full integer $`W_a`$, including powers of a single prime.
