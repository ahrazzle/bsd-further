# The real leading coefficient on the rank-two companion

Calculation pending review. Write $`D=45363=3\cdot15121`$ and
```math
B=E_{-D}:\quad y^2=x(x+10D)(x+17D).
```
The two points $`P,Q`$ and the rank computation are in [`cassels-companion.md`](cassels-companion.md) §1. I use the full logarithmic $`x`$-height, the full real period, and the minimal differential. The normalization here is
```math
\mathcal B(B)=\frac{L''(B,1)}{2\Omega_B R_B}
                           \frac{\#B(\mathbb Q)_{\rm tors}^2}{\prod c_v}.
```

## 1. The point lattice

Translate $`X=x+17D`$. The roots are now $`0,7D,17D`$. For any nontorsion rational $`T`$ write $`X(2T)=M/Z`$ in positive coprime coordinates. Then $`M>17DZ`$ and $`M,Z,M-7DZ,M-17DZ`$ are all squares by the two-Kummer coordinates of a double. Since the last two squares differ by $`10DZ`$, reduction modulo four forces $`Z`$ even and hence divisible by four. Duplication in these coordinates has the form
```math
(M,Z)\mapsto((M^2-119D^2Z^2)^2,\ 4MZ(M-7DZ)(M-17DZ)).
```
There is no common-factor loss after that first double. The numerator is odd. At an odd common prime the reduced abscissa must be a repeated root of the cubic, by evaluating the first expression at each root. But two of the squares would then both be divisible by the prime, whereas their difference has valuation exactly one, since $`7D,17D,10D`$ are squarefree and $`Z`$ is a unit there.

Set $`u_0=DZ/M`$ and iterate
```math
u_{j+1}=\frac{4u_j(1-7u_j)(1-17u_j)}{(1-119u_j^2)^2},
    \qquad
    4h_x(T)=\log M+\frac12\sum_{j\ge0}4^{-j}\log(1-119u_j^2).
```
This follows by telescoping the duplication formula. Every logarithm has argument between $`10/17`$ and one, so after 64 terms an error $`2^{-128}`$ suffices in the formula for $`4h_x`$. In particular
```math
h_x(T)>\tfrac14\big(\log(68D)+\tfrac23\log(10/17)\big)>3.6 .
```
The determinant on the proposed basis uses off-diagonal entry $`(h_x(P+Q)-h_x(P)-h_x(Q))/2`$. The interval calculation gives
```math
|R_0-1117.9297934220300515803772410521282113|<4\cdot10^{-35}.
```
The area of the full rank-two lattice is at least $`\sqrt3\cdot3.6/2`$ by reducing against a shortest vector. Since $`R_0<1120`$, the index is less than eleven.

The original two-descent excludes an even index. For $`\ell=3,5,7`$ take $`P+jQ`$ in order for $`0\le j<\ell`$, followed by $`Q`$. The following list gives, for each line, a good reduction prime $`q`$ where $`\ell`$ divides $`m_q=\#B(\mathbb F_q)`$ and multiplication by $`m_q/\ell`$ does not kill the indicated reduction.

| $`\ell`$ | Reduction primes |
|---:|---|
|3|13, 13, 47, 13|
|5|37, 37, 41, 37, 37, 37|
|7|31, 31, 31, 89, 31, 31, 31, 31|

The tests in [`cassels-companion-points.gp`](../checks/cassels-companion-points.gp) exclude divisibility on every line. The torsion has order four by the two ramified good primes, since inertia at each acts by negation on prime-to-residue-characteristic torsion. Thus saturation modulo torsion at the three odd primes follows, proving $`R_B=R_0`$.

## 2. Local factors

Since the negative discriminant $`-D`$ is fundamental and prime to 19040, the conductor is $`N=19040D^2=39180545681760`$. The sign is positive by the quadratic twist formula. At $`2,5,7,17`$ this is an unramified twist, with geometric types III and three fibers of type $`I_2`$ as in [`cassels-full-analytic.md`](cassels-full-analytic.md). At $`3,15121`$ the three distinct roots of the original reduced cubic give split $`I_0^*`$ after twisting. The model is minimal by the discriminant valuations. The finite product is $`2^4\cdot4^2=256`$. The real period, including both components, is
```math
\Omega_B=\frac{2\pi}{\operatorname{AGM}(\sqrt{17D},\sqrt{10D})}.
```
The arithmetic rank is two, so the established rank-zero implication forces $`L(B,1)=0`$. The sign takes care of the first derivative. The remaining test for analytic rank two is nonvanishing of the second derivative.

## 3. The folded sum in 958 blocks

Set $`h=2\pi/\sqrt N`$, $`M=52000000`$, and use the Fourier coefficients $`a_m`$ of $`B`$. The folding argument of [`cassels-full-analytic.md`](cassels-full-analytic.md) §2 gives
```math
\frac{L''(B,1)}{2}=2\sum_{m\ge1}\frac{a_m}{m}J(hm),\qquad
 J(x)=\int_1^\infty e^{-xv}\frac{\log v}{v}\,dv.
```
The equality with the squared logarithm integral there is integration by parts. For the central check use $`e^{-hm}`$ in place of $`J(hm)`$. The PARI/GP script computes the traces at all 3,113,842 odd primes through $`M`$ on the small model of $`E`$. The C++ program independently sieves that interval and checks the complete ordered prime list and Hasse bounds. It multiplies the odd prime traces by the product of Legendre symbols modulo 3 and 15121, then uses
```math
a_{pj}=a_p a_j-\mathbf1_{p\nmid N,\ p\mid j}\,p\,a_{j/p}
```
with the second term understood as zero unless both conditions hold. All even coefficients vanish. For composite indices the program checks the elementary bound $`|a_m|\le2m`$.

For a block starting at $`b`$, set $`d=\lfloor b/128\rfloor`$, end at $`\min(b+2d,M)`$ and take $`c=\min(b+d,M)`$. Then $`t=(m-c)/c`$ satisfies $`|t|\le1/128`$. Form the 29 exact integer moments $`\sum_m a_m(m-c)^j`$, for $`0\le j\le28`$, in the block. At $`x=hc`$ the needed coefficients are those of $`J(x(1+t))/(1+t)`$ multiplied by $`c^{-1-j}`$. Write $`D_t=(1+t)d/dt`$. The relations
```math
D_tJ=H,\qquad D_tH=e^{-x(1+t)}
```
give both series recursively. Start at $`t=0`$ with
```math
H=\gamma+\log x+\sum_{j\ge1}\frac{(-x)^j}{j!\,j},\qquad
 J=\frac{(\gamma+\log x)^2}{2}+\frac{\pi^2}{12}
                      +\sum_{j\ge1}\frac{(-x)^j}{j!\,j^2}.
```
For $`0<x<53`$ the tails after 320 terms are below $`2^{-340}`$ by the factorial bound and a geometric majorant. The computation uses 448-bit ball arithmetic and adds this error at each center.

On $`|t|=1/2`$, the integral bounds the absolute value of the divided series by $`2J(x/2)\le8/x^2`$, since $`J(y)\le e^{-y}/y^2`$ for real $`y>0`$. The series with the exponential in place of $`J`$ has bound two. As $`h>10^{-6}`$, Cauchy's bound for both remainders on the block is at most
```math
8\cdot10^{12}\frac{64^{-29}}{1-1/64}.
```
The sum of $`2|a_m|/c`$ over all indices is at most $`5M`$, so the total error from the block expansions is below $`10^{-30}`$. Beyond $`M`$, the two tail bounds for the central and derivative checks are respectively
```math
4e^{-52}\cdot10^6,\qquad
                    4e^{-52}\cdot10^6/52^2 .
```
They follow by decreasing integral comparison. Together with the block errors these are covered by $`2^{-52}`$ and $`2^{-63}`$, respectively.

## 4. Results

The central ball contains zero. The two positive intervals give
```math
\begin{aligned}
 \left|\frac{L''(B,1)}2-145.493666478908756967\right|&<2.1\cdot10^{-19},\\
                       |\mathcal B(B)-1|&<7.5\cdot10^{-22}.
 \end{aligned}
```
Thus both ranks are two. The interval does not force the normalized coefficient to be rational and gives no upper bound on Sha. All arithmetic statements in [`cassels-nine.md`](cassels-nine.md) are logically separate from this test.

To reproduce with the installed tools on a system with PARI/GP, FLINT and GMP, use Bash. The prime file has 3,113,842 lines and occupied about 42 MiB in this run. Its SHA-256 checksum was 166da422cc6cf68fcc147bc5f2415e9fc7f9b14fa1c496b70f02ae8ff8e393d3.

```bash
set -eu
dir=$(mktemp -d "${TMPDIR:-/tmp}/companion.XXXXXXXX")
gp -q -f cassels-companion-points.gp
gp -q -f cassels-companion-primes.gp > "$dir/ap"
g++ -std=c++20 -O2 -Wall -Wextra cassels-companion-analytic.cc -o "$dir/companion" -lflint -lgmpxx -lgmp
"$dir/companion" "$dir/ap"
```

The companion calculation is in [`cassels-companion-primes.gp`](../checks/cassels-companion-primes.gp).

The companion calculation is in [`cassels-companion-analytic.cc`](../checks/cassels-companion-analytic.cc).
