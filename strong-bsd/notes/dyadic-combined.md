# Green bounds on four simultaneous divisions

Keep $`a\ge6`$, $`D=2^{a-1}`$, $`m=D/4`$, $`R=\sigma^m(1-\epsilon)Y_a`$ and the odd relative index $`J_a`$ of [`dyadic-minimum.md`](dyadic-minimum.md). Put
```math
W=\left(\prod_{\ell\mid J_a,\ \ell\equiv15,17\bmod32}
                     \ell^{v_\ell(J_a)}\right)^{4/m}.
```
The product is over primes. We obtain
```math
\begin{split}
        H(R)&>1.477\sqrt W,\qquad H(R)>1.560\sqrt W\quad(a=7),\\
        \ell\mid J_a,\quad \ell\equiv17\bmod32&\ \Longrightarrow\ a\le32,\\
        \ell\mid J_a,\quad \ell\equiv15\bmod32&\ \Longrightarrow\ a\le57.
\end{split}                                                        \tag{1}
```
We also recover $`W=1`$ or a prime without the large graph calculation of [`dyadic-reach.md`](dyadic-reach.md). The inert assertion below uses the general deformation estimate of [`dyadic-deformations.md`](dyadic-deformations.md).

## 1. The four cuts

Use $`O,I,P,\pi,G,A,\lambda`$ and the unit inequalities in [`dyadic-units.md`](dyadic-units.md) §§1–3. Thus $`I R\subset L,\ R=\pi P,\ |\mathrm N\pi|=W`$ and $`H(R)=\lambda(\pi^2)`$. In (6) there replace $`c_j`$, for $`2\le j\le5`$, by
```math
c_j=\frac12+0.693\left(\frac{27}{16}\beta_j
                      -\frac{(2\beta_j-1)_+}{8}\right)
                      +\frac{10\cdot1.098}{32}\eta,\qquad
  \beta_j=1-\frac j8+3\eta .
```
Take $`\eta=0`$ for the global bound and $`\eta=1/64`$ at $`a=7`$. The drops $`jD/8`$ in depth are exact. These lower bounds follow from (1) of [`dyadic-green.md`](dyadic-green.md) by monotonicity in the depth.

Set $`k=2c_4`$. For $`A\ge2k`$ we have $`\det G/8\ge(2k)^4/32`$ from the homogeneous inequalities alone. For $`k\le A\le2k`$ start with the eight known homogeneous vertices at each of the two endpoints of this interval. Apply all the inhomogeneous cuts as in [`dyadic-units.md`](dyadic-units.md) §4. There are 144 final vertices in each case. The smallest values of $`\det G/8`$ are
```math
\begin{array}{c|c}
   \eta & \min\det G/8 \\ \hline
   0 &81859623132515911009729/17179869184000000000000\\
   1/64 &417742522407364256388596257/70368744177664000000000 .
 \end{array}
```
These and the homogeneous bounds exceed $`1.477^4,1.560^4`$, respectively. Concavity of $`\log\det G`$ and $`H(R)\ge(\det G/8)^{1/4}\sqrt W`$ give the first line of (1).

## 2. Small and large layers

By [`dyadic-thirty-two.md`](dyadic-thirty-two.md), $`W`$ is an integer whose prime factors are at least $`239`$. Use the height bounds of [`dyadic-fifth.md`](dyadic-fifth.md) §3, independent of the prime table there,
```math
H(R)<164\quad (6\le a\le28),\qquad H(R)<1.965a+53\quad (a\ge29).
```
For the second bound one can use (9) of [`dyadic-siblings.md`](dyadic-siblings.md) with $`q_0=10^6,w=130000`$ at every $`a\ge29`$. Its separation condition holds at $`29`$ and only becomes weaker. With $`u\le471881`$, $`s<472500\cdot10^6`$, $`s-t>151.5\cdot10^6`$, the bound follows already from
```math
H(R)<0.471881(4.164(a-1)+16)
             +0.0148\frac{472500}{151.5}+26\cdot10^{-6}+1 .
```
For $`a\le57`$ these give $`\sqrt W<166/1.477<113`$, excluding all composites. For $`a\ge29`$ any prime factor of $`W`$ satisfies
```math
\ell\le W<U(a)=((1.965a+53)/1.477)^2 .           \tag{2}
```
For an inert prime in the class $`15\bmod32`$, (1) of [`dyadic-deformations.md`](dyadic-deformations.md) gives $`2^a\le156((a-11)^2+5)16^3\ell^2`$. This fails at $`58`$ since $`U(58)<12780`$ and $`2^{58}>156(47^2+5)16^3\cdot12780^2`$. It fails thereafter since the upper bound increases by a factor at most $`(48/47)^2(59/58)^4<2`$.

## 3. A norm constraint at layer 33

At $`a=33`$ we have $`H(R)<118`$. If $`W`$ has a split prime factor above $`5009`$, it equals that prime by §2. The candidates from (2) are
```math
5233,\ 5297,\ 5393,\ 5521,\ 6257,\ 6353 .
```
The case $`A\ge2k`$ is impossible since $`(2k)^4\,5233^2>32\cdot118^4`$. On the compact region of §1 with $`\eta=0`$ write $`\pi`$ as its integral coordinate column in the basis $`1,X,Y,Z`$. Then $`\pi^{\mathsf T}G\pi=H(R)`$. At every vertex the diagonal entries of $`118 G^{-1}`$ are strictly smaller than the respective squares of $`20,18,14,15`$. By Cauchy–Schwarz each coordinate squared is at most $`(G^{-1})_{ii} H(R)`$. The diagonal inverse bound extends to the entire region since
```math
(G^{-1})_{ii}=\max_z(2z_i-z^{\mathsf T}Gz)
```
is convex.

Allowing an overall change of sign, enumerate all integral columns in the box
```math
[0,19]\times[-17,17]\times[-13,13]\times[-14,14].
```
There are respectively $`92,100,100,92,90,86`$ columns of absolute norm equal to the six candidates. For each, $`\lambda(\pi^2)>119`$ at every one of the 144 vertices. This linear inequality therefore holds throughout the region, giving a contradiction.

## 4. The split rank checks

For $`\ell\equiv17\bmod32`$ we use (4) of [`dyadic-osculation.md`](dyadic-osculation.md) with $`d=16,t=142`$. At $`a=38`$ already
```math
2^{a-4}t>
           1560\big((U(a)-1)d(U(a)+t)+t(t-1)\big).
```
This persists with increasing $`a`$, for instance by writing $`U(a)-1`$ as a product of two positive affine functions with positive constant terms. The right-hand side grows by a factor at most $`(39/38)^4<2`$. The cusp orders used in that test are at most 240, and $`\ell\ge241`$.

For $`33\le a\le37`$, retain primes below $`U(a)`$ passing that test, except those eliminated for $`a=33`$ by §3. There are 42 different primes. We test each at the first level where it remains. Put $`q=4`$ for $`2801,2833,3697,3761,3793`$ and $`q=2`$ otherwise, $`b=16q`$. Apply the full-frame criterion (4) of [`dyadic-frames.md`](dyadic-frames.md). As there, take the lower degrees in full and cap the last degree in each residue class, with
```math
h=\left\lfloor\frac{\ell-1}{b}\right\rfloor-16 .
```
Take the first degree $`d\in[4,16]`$ giving a contradiction
```math
2^{a-4}t>
              1560q\big((\ell-1)d(\ell+t)+t(t-1)\big).
```
Here $`t`$ counts the selected nonconstant monomials, with the constant understood in the downward closure. The truncation length in the variable $`z^b`$ is the largest selected class size plus sixteen. For $`\ell=5009`$ instead use $`d=16,h=153,t=4608`$ and length $`156`$. The same strict inequality holds there and $`32\cdot156=4992<5009`$. In every case the expansion cutoff in $`z`$ is at most $`4992`$ and strictly below $`\ell`$. Thus $`t<\ell`$ and all the pivot orders are distinct modulo $`\ell`$. The rank checks pass for both cusp choices, proving the split assertion. This finishes (1) and gives $`W=1`$ at $`a\ge58`$.

## 5. Verification

Use Python 3.10 or later and a C++17 compiler with assertions enabled. Run alongside [`dyadic-units.py`](../checks/dyadic-units.py), [`dyadic-frames.py`](../checks/dyadic-frames.py), [`dyadic-frames.cc`](../checks/dyadic-frames.cc), [`dyadic-osculation.py`](../checks/dyadic-osculation.py) and [`dyadic-uniform.py`](../checks/dyadic-uniform.py).

```bash
g++ -std=c++17 -O2 -Wall -Wextra dyadic-frames.cc -o dyadic-frames
python3 -B dyadic-combined.py ./dyadic-frames
```

The Python script reuses the exact arithmetic routines and clipping test of [`dyadic-units.py`](../checks/dyadic-units.py). It checks inverse diagonal bounds by cofactors and the norm enumeration directly. The frame expansion and rank program now accepts primes down to $`1777`$. The rank tests use at most 156 coefficients per block and primes at most $`7121`$, within the arithmetic bounds of [`dyadic-frames.md`](dyadic-frames.md).

The companion calculation is in [`dyadic-combined.py`](../checks/dyadic-combined.py).
