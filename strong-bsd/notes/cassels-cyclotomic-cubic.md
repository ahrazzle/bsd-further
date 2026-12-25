# A rank jump at conductor nine and one twisted derivative

Calculation for review. Let
```math
E:y^2=x(x-10)(x-17),\qquad C=E_{-3}:y^2=x(x+30)(x+51),
 \qquad F=\mathbb Q(t),\quad t=2\cos(2\pi/9).
```
Thus $`F=\mathbb Q(\mu_9)^+`$, with $`t^3-3t+1=0`$. The odd primitive characters modulo nine give a pair of exact central zeros on $`E`$. On $`C`$ these are the two nonconstant characters of $`F`$.

The point calculation and two-descent give
```math
\operatorname{rank} C(F)=2,\qquad
 \mathrm{Ш}(C/F)[2^\infty]=0,\qquad C(F)_{\rm tors}=C[2].
```
For $`\chi(-1)=-1,\ \chi(4)=\exp(2\pi\mathrm i/3)`$ modulo nine, let $`H`$ be the full logarithmic $`x`$-height over $`F`$ of the point below, summed over places. The analytic calculation gives
```math
\operatorname{ord}_{s=1}L(C/F,s)=2,\qquad
 \mathcal B_F(C)=\frac{|L'(E,\chi,1)|^2}{\Omega_C^2 H^2},
 \qquad |\mathcal B_F(C)-1|<1.2\cdot10^{-37}.                         \tag{1}
```
Here $`\Omega_C`$ is the full real period over the rationals and $`\mathcal B`$ includes torsion, Tamagawa, field discriminant and regulator factors. The analytic work uses the exact imaginary-period comparison specified in §4 below. Neither the rank proof nor the interval uses the cyclotomic Euler system. The interval cannot prove the equality to one.

## 1. A rational line and its three intersections

The line $`y=18x-51`$ cuts $`C`$ at the three conjugates of
```math
P=(r,18r-51),\qquad r=25t^2-58t+31.
```
The intersection polynomial is $`x^3-243x^2+3366x-2601`$, the minimal polynomial of $`r`$. The three points sum to zero. The good rational primes 37 and 53 split completely, and the two reduction orders are 40 and 44. These bound the torsion by four, applying prime-to-residue-characteristic injectivity at both primes and the other prime at 37 and 53 themselves. Hence the torsion consists just of the four rational points killed by two. In particular $`P`$ is nontorsion. Its span under the cyclic group of order three is two-dimensional over $`\mathbb Q`$, since the orbit is killed by the irreducible quadratic $`1+Z+Z^2`$.

## 2. Two-descent over the cubic

The ring of integers is $`\mathbb Z[t]`$, with discriminant 81. The Minkowski bound is two and 2 is inert, so the class number is one. A basis of global squareclasses with even valuations away from $`2,3,5,7,17`$ is given by
```math
-1,\ t,\ t^2-2,\ 2,\ 2-t,\ 5,\ 7,\ 3+t,\ 3+(t^2-2),\
                          3+(2-t-t^2).
```
The first three have independent signatures and exhaust the unit rank modulo squares. The remaining generators give the seven distinct primes, since $`2,5,7`$ are inert, $`2-t`$ has norm three, and the three conjugate generators of norm 17 lie above the split prime 17. Outside this set the model has good odd reduction and the local Kummer condition is unramified.

Use the Kummer coordinates $`x,x+30`$ with the usual derivative in the vanishing coordinate at a root. Two torsion images are
```math
(1530,30),\qquad (-30,-630).
```
The signs of $`x,x+30`$ coincide at each real embedding. The local Kummer spaces have dimension two at odd places and five at 2, by the local point group structure and full two-torsion. The following table supplements the two torsion images to span them. Each triple denotes the coefficients of an abscissa in $`1,t,t^2`$.

| place | additional abscissae |
|---|---|
| 2 | $`(-3,3,-2),(-3,3,2),(-2,-3,-3)`$ |
| 3 | none |
| 5 | $`(-3,-3,1)`$ |
| 7 | $`(-3,-3,2)`$ |
| $`17,\ t\equiv14`$ | $`(-3,-3,-2)`$ |
| $`17,\ t\equiv13`$ | $`(-3,-3,-3)`$ |
| $`17,\ t\equiv7`$ | $`(-3,-3,-1)`$ |

The script [`cassels-cyclotomic-cubic.py`](../checks/cassels-cyclotomic-cubic.py) checks the product of the three root differences is a square at each supplementary abscissa. At a unique odd place above a rational prime one may test the norm since the local degree is odd and the two squareclass spaces have the same dimension. Above 17 use the three simple roots lifted modulo $`17^4`$, checking that no tested value vanishes at this precision. At 2 the valuation parity and the unit class modulo eight suffice since $`1+8\mathcal O_{F,2}`$ consists of squares. The code enumerates the 448 units and their 28 squares, then forms a binary basis of the quotient. It tests the local ranks and reduces the combined system of necessary conditions. There are 20 binary variables and 16 independent equations. The point orbit and the torsion already give a four-dimensional point quotient by two, by the rank lower bound. This proves the rank and two-primary assertions.

## 3. Saturation and the regulator

Put $`\pi=2-t,\ d=3/\pi^2`$. Change to $`X=(x+51)/\pi^2,\ Y=y/\pi^3`$, with roots $`0,7d,17d`$. The element $`d`$ is totally positive and generates the prime above three. For any nontorsion $`T`$ let $`u=d/X(2T)`$. At each embedding $`X(2T)>17d`$, and $`X(2T),X(2T)-7d,X(2T)-17d`$ are all squares. The denominator ideal of $`X(2T)`$ is divisible by four. Indeed if the coordinate were integral at 2 then the last two squares would be congruent modulo two, hence modulo four, contradicting the valuation of $`10d`$. A negative valuation must be even.

For local coprime numerator and denominator coordinates $`M,Z`$ of $`X(2T)`$, duplication gives
```math
\big((M^2-119d^2 Z^2)^2,\quad4 M Z (M-7dZ)(M-17dZ)\big).
```
No new common divisor occurs. At 2 the numerator is a unit. At an odd prime a common divisor requires a repeated root modulo that prime. Two square differences would then have positive valuation while their difference has valuation one, since each of $`7d,10d,17d`$ generates a squarefree ideal. This is impossible. Thus writing $`\mathfrak a`$ for the numerator ideal of $`X(2T)`$,
```math
\begin{aligned}
 u_0&=u,\qquad
 u_{j+1}=4u_j(1-7u_j)(1-17u_j)/(1-119u_j^2)^2,\\
 4h_x(T)&=\log N\mathfrak a+
      \tfrac12\sum_{\sigma:F\hookrightarrow\mathbb R}\sum_{j\ge0}
                 4^{-j}\log(1-119\sigma(u_j)^2).
 \end{aligned}
```
This follows by telescoping the numerator norms of the successive doubles, since all three real coordinates are positive. The formula uses the summed projective height, for which the numerator norm represents the finite denominator contribution times the real product of $`X`$. This applies even when a particular real coordinate is less than one, by using the local maximum with $`17d`$ at that place. This choice differs by a bounded amount from the ordinary height and disappears in the canonical limit.

The arguments of the logarithms lie between $`10/17`$ and one. Hence
```math
h_x(T)>\tfrac14(\log(17^3\cdot3\cdot64)+2\log(10/17))>3.17.
```
For $`P`$, the numerator norm is $`277163795208169`$, checked in [`cassels-cyclotomic-cubic.gp`](../checks/cassels-cyclotomic-cubic.gp). Evaluating 64 terms and allowing $`2^{-126}`$ in $`4H`$ for the tail gives
```math
|H-8.22168311751283730912285421202312801025|
                             <4\cdot10^{-39}.
```
Two conjugates have pairing $`-H/2`$, by the trace-zero relation. Their lattice has area $`\sqrt3 H/2`$. The full lattice has area at least $`\sqrt3\cdot3.17/2`$ by reduction against a shortest vector. The index is therefore less than three. An index of two would produce a fixed line on the orbit lattice modulo two, impossible since $`Z^2+Z+1`$ remains irreducible there. Thus the two conjugates generate modulo torsion and the regulator is $`3H^2/4`$.

## 4. Central zeros and derivative

Let $`\zeta=\exp(2\pi\mathrm i/9)`$. The imaginary edge calculation of [`companion-three.md`](companion-three.md) §5 applies to the cusps of denominator nine, all equivalent to zero. The three signed sums for $`a\equiv\pm4^j\bmod9`$ are exactly $`(0,0,0)`$ in units of the primitive imaginary period. These are the row for twist $`-3`$ at conductor nine of [`cassels-cyclotomic-four.cc`](../checks/cassels-cyclotomic-four.cc). This also follows directly from the integer path weights at $`1/9,2/9,4/9`$, each zero. The odd Gauss sum identity gives
$`L(E,\chi,1)=L(E,\overline\chi,1)=0`$.

For $`N=19040`$, the original sign is positive as in [`cassels-full-analytic.md`](cassels-full-analytic.md) §1. Use the primitive twist functional equation of conductor $`81N`$ and sign
```math
\epsilon=\chi(N)\tau(\chi)^2/9=-\zeta,\qquad
 \tau(\chi)=\sum_{a\bmod9}\chi(a)\zeta^a .
```
Set $`k=2\pi/(9\sqrt N)`$. Splitting the Mellin integral at its symmetry point gives, since the central term vanishes,
```math
\begin{split}
   L'(E,\chi,1)&=S-\epsilon\overline S,\\
   S&=\sum_{n\ge1}\frac{a_n(E)\chi(n)}{n}E_1(kn),\qquad
   E_1(x)=\int_x^\infty e^{-u}\,\frac{du}{u}.
 \end{split}
```
In fact the differentiated upper integral has kernel $`\int_x^\infty e^{-u}\log(u/x)\,du=E_1(x)`$. The derivative of the reflected integral has the opposite sign.

The program [`cassels-cyclotomic-cubic.cc`](../checks/cassels-cyclotomic-cubic.cc) computes the coefficients by residue counts and Hecke recurrence. With $`k>1/200,\ |a_n|/n\le2,\ E_1(x)\le e^{-x}/x`$, truncating both sums at 18,000 costs at most
```math
\frac{4e^{-90}}{90(1-e^{-1/200})}<2^{-121}.
```
With 384-bit balls the real and imaginary parts have centers
```math
7.727631113694015737903374531112015998,\qquad
 2.812627706774005162639548859822188582
```
with errors below $`7\cdot10^{-37}`$. The trivial factor over $`F`$ has $`L(C,1)=4\Omega_C`$ by [`cassels-four.md`](cassels-four.md) §4. The two nonconstant factors are the conjugate twists just computed. Thus the analytic rank is exactly two.

## 5. Periods and checks

At three the twist parameter now has valuation one after the change of coordinates in §3. This gives type $`I_0^*`$ with split residual cubic, local number four, and the differential correction of three. All other places are unramified. The types III at two and $`I_2`$ at five and seven contribute two apiece, and the three places above 17 contribute eight together. Hence the full Tamagawa product is 256. The period over $`F`$ is
```math
\Omega_{C/F}=\Omega_C^3\,3/\sqrt{81}=\Omega_C^3/3,\qquad
 \Omega_C=2\pi/\operatorname{AGM}(\sqrt{51},\sqrt{30}).
```
Using $`L''(C/F,1)/2=4\Omega_C |L'(E,\chi,1)|^2`$, torsion order four and regulator $`3H^2/4`$ gives (1). The derivative calculation also bounds $`\big||L'(E,\chi,1)|/(\Omega_C H)-1\big|`$ by $`6\cdot10^{-38}`$.

For the point, two-descent and interval checks, run the following with PARI/GP and FLINT available.

Run from the [checks directory](../checks/).

```bash
gp -f -q cassels-cyclotomic-cubic.gp
python3 -B cassels-cyclotomic-cubic.py
build=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra cassels-cyclotomic-cubic.cc -o "$build/cubic" -lflint -lgmp -lmpfr
"$build/cubic"
```
