# Four calibrations and one Frobenius class

Use $`E:y^2=x(x-10)(x-17)`$, $`N=19040`$, and
```math
\begin{gathered}
       \omega^\pm>0,\qquad
       E(\mathbb C)=\mathbb C/(\omega^+\mathbb Z+i\omega^-\mathbb Z),
       \qquad y_0=\omega^-/\omega^+,\qquad \Omega_E=2\omega^+,\\
       C_E=L''(E,1)/2,\qquad
       R_E=\det H,\qquad \mathcal B=C_E/(\Omega_E R_E).
 \end{gathered}
```
Periods use the minimal differential. Heights are the full canonical logarithmic abscissa heights, including in $`H`$, the height matrix of the ordered rational generators in [`marked-59-poisson.md`](marked-59-poisson.md). We retain the analytic order-two input for $`E`$. Write $`\chi_D`$ for the primitive character of fundamental discriminant $`D`$, with $`\chi_1=1`$, and
```math
L_D(s)=L(E\otimes\chi_D,1+s),\qquad
  \mathcal G(s)=\frac{L_1(s)L_{40}(s)}{L_{-7}(s)L_{-280}(s)} .
```
Here the subscript 1 refers to the original elliptic curve. The three other characters are exactly the nontrivial characters of $`\mathbb Q(\sqrt{10},\sqrt{-7})/\mathbb Q`$.

First we give exact calibrations of the three twists. The two rank-one calibrations use a split auxiliary Gross–Zagier comparison and elementary height bounds. **No low-corank BSD formula is used.** The inputs include modularity, the multiplier bound $`c_\phi\in\{1,2\}`$ for $`E`$ in [`marked-eisenstein.md`](marked-eisenstein.md) §6 and [`cassels-period-proof.md`](cassels-period-proof.md), the classical rank-zero and rank-one theorems, the split conductor-one Gross–Zagier theorem in the normalization specified in §4, and the finite computations described below. The proofs should be checked with these inputs.

We then prove that $`\mathcal G(0)`$ is recovered from the traces in just the Frobenius class
```math
\mathcal C=\{q\nmid N:(10/q)=1,\ (-7/q)=-1\}.                \tag{1}
```
No such prime divides any of the integer dilations $`h(P)`$ in [`marked-59-poisson.md`](marked-59-poisson.md). The reconstruction in §7 requires no zero-location hypothesis. At the end we describe a shorter conditional prime sum. These computations identify a remaining real comparison with **two regulators of rank two over the same real quadratic field**. They do not prove that comparison.

## 1. Curves and constants

For $`D=40,-7,-280`$ put $`d=10,-7,-70`$, respectively. Translate the abscissa of $`E`$ by subtracting 9 and take its twist
```math
X_d:\quad Y^2=X^3-73d^2X+72d^3 .
```
These equations are minimal. The Tate reductions, in prime order $`2,5,7,17`$, are as follows. The second column gives the conductor, followed by its local exponents, component numbers and traces.

| $`D`$ | $`N_d`$ | $`v_q(N_d)`$ | $`c_q`$ | $`a_q(X_d)`$ |
|---|---:|---|---|---|
| 40 | 190400 | $`6,2,1,1`$ | $`4,4,2,2`$ | $`0,0,1,1`$ |
| $`-7`$ | 133280 | $`5,1,2,1`$ | $`2,2,4,2`$ | $`0,1,0,1`$ |
| $`-280`$ | 1332800 | $`6,2,2,1`$ | $`4,4,4,2`$ | $`0,0,0,-1`$ |

The original traces at these places are $`0,-1,-1,-1`$. Thus the Dirichlet twists of its coefficients include the correct factors at every prime, even where a twisting character is ramified at a prime of the level. The rational torsion on each curve has order four. The three roots are rational, and reduction at 3 has four points. Reduction at 11 has order prime to 3, so there is no extra three-primary torsion.

Let $`w_d^+,iw_d^-`$ be the real and imaginary periods of $`X_d`$, with $`w_d^\pm>0`$, and put $`\Omega_d=2w_d^+`$. For $`d>0`$ these positive lengths are $`(\omega^+,\omega^-)/\sqrt d`$. For $`d<0`$ they are $`(\omega^-,\omega^+)/\sqrt{|d|}`$. Indeed the differential of the map from $`X_d`$ to $`E`$ has multiplier $`\sqrt d`$. For the two negative twists define
```math
R_{-7}^*=(65,132),\qquad
      R_{-70}^*=(-20795/81,5165875/729),\qquad
      H_d=H_{X_d}(R_d^*).
```
Below we show these are generators modulo torsion. The exact analytic results are
```math
\boxed{\begin{aligned}
       L_{40}(0)&=4\Omega_{10},\\
       L_{-7}'(0)&=2\Omega_{-7}H_{-7},\\
       L_{-280}'(0)&=8\Omega_{-70}H_{-70}.
 \end{aligned}}                                                       \tag{2}
```
Consequently the apparent singularity at zero is removable and
```math
\boxed{\displaystyle
     \mathcal G(0)
      =\frac{7 R_E}{4y_0^2 H_{-7}H_{-70}}\mathcal B .}               \tag{3}
```
Indeed the two factors on the bottom have simple zeros, and the leading coefficient of their product is $`64(\omega^-)^2 H_{-7}H_{-70}/(7\sqrt{10})`$.

## 2. The twist maps at the actual levels

Let $`\phi:X_0(N)\to E`$ take infinity to $`O`$ and have differential multiplier $`c_\phi\in\{1,2\}`$. For $`m=|D|`$, sum the translates
```math
\sum_{a\bmod m} \chi_D(a)\phi(z+a/m)
```
in the elliptic group and apply the twist isomorphism $`E\to X_d`$. This gives a map on $`X_0(N_d)`$, since $`N_d=\operatorname{lcm}(N,m^2)`$ in all three cases. In fact for $`\gamma=\left(\begin{smallmatrix}u&v\\w&x\end{smallmatrix}\right)\in\Gamma_0(N_d)`$ the product
```math
\begin{pmatrix}1&a/m\\0&1\end{pmatrix}
          \gamma\begin{pmatrix}1&-b/m\\0&1\end{pmatrix}
```
lies in $`\Gamma_0(N)`$ when $`b\equiv ax/u\equiv ax^2\bmod m`$. Thus the summands are permuted with their signs. The map extends at every cusp, for example by first descending the finite sum on a common congruence cover of all the translates. It takes infinity to $`O`$. The Gauss sum and the local check above give its pullback differential as the normalized twisted differential times
```math
c_d=c_\phi\sqrt{D/d}\in\{1,2,4\}
```
up to sign, removable by negation. The map descends to $`\mathbb Q`$ by its rational pullback differential and value at infinity. More explicitly, it induces a homomorphism from the Jacobian, defined over $`\overline{\mathbb Q}`$ by rigidity. The rational differential determines that homomorphism uniquely in characteristic zero, so all its Galois conjugates agree.

The plus period comparison for $`D=40`$ can also be made directly at the original level. In the Gauss sum
```math
\sqrt{40}\,L_{40}(0)=\sum_{a\bmod40}\chi_{40}(a)F_E(a/40),
       \qquad F_E(z)=\sum_{n\ge1}a_n(E)e^{2\pi inz}/n ,
```
use cusp limits. The cusps with a fixed numerator class modulo $`\gcd(40,N/40)=4`$ and denominator 40 are equivalent at level $`N`$. The weights sum to zero on each such class by the nontrivial character modulo 5. Therefore after multiplication by $`c_\phi`$ the sum is a closed elliptic period. It is real, so $`\sqrt{40}\,L_{40}(0)/\omega^+\in\frac12\mathbb Z`$. The interval in §5 gives the integer 16, proving the first line of (2).

## 3. Rank and primitivity for the negative twists

The Fricke and derivative tests in §5 give sign $`-1`$ and nonzero derivative on both negative twists. We use the classical analytic rank-one theorem to infer rank one. To show primitivity one only needs a small height estimate, for which we give a finite check.

Write $`A=-73d^2,\ B=72d^3`$, and at the primitive abscissa $`a/b`$ the duplication polynomials are
```math
U=a^4-2Aa^2b^2-8Bab^3+A^2b^4,\qquad
 V=4b(a^3+Aab^2+Bb^3).
```
The maximum of their absolute values is between $`\max(|a|,|b|)^4`$ and $`C\max(|a|,|b|)^4`$, with $`C=\max(1+2|A|+8|B|+A^2,4(1+|A|+|B|))`$. For the lower bound use $`U\ge a^4+b^4`$, by the negative discriminant of the remaining quadratic after division by $`b^2`$. Only the bad primes can divide the common factor. At a good prime with $`b`$ a unit the numerator at a root of the cubic is the square of its derivative, up to unit scaling, and for $`b`$ divisible by a prime the numerator is a unit.

At a bad prime recursively lift all common zeros of $`U(x,1),V(x,1)`$ until there are none. The resulting upper bounds on the local factors are

| $`d`$ | 2 | 5 | 7 | 17 |
|---|---:|---:|---:|---:|
| $`-7`$ | 4 | 25 | $`7^6`$ | $`17^2`$ |
| $`-70`$ | 64 | $`5^6`$ | $`7^6`$ | $`17^2`$ |

Write $`B_*`$ for their product. With $`h_x(P)=\log\max(|a|,|b|)`$, $`h_x(O)=0`$, summing the geometric series of duplication errors gives
```math
\begin{aligned}
         h_x(P)&\le H_{X_d}(P)+\tfrac13\log B_* ,\\
  \left|4^{-5} h_x(32P)-H_{X_d}(P)\right|
         &\le \log\max(B_*,C)/(3\cdot4^5)<0.011 .                   \tag{4}
 \end{aligned}
```
The lower and upper finite height tests give $`4.16<H_{-7}<4.22`$ and $`7.02<H_{-70}<7.08`$. If the given point had free index at least two, a nontorsion point of height at most $`7.08/4`$ would exist. Its primitive abscissa size is $`<200000`$ by (4), since $`B_*^{1/3}<33000`$ and $`e^{7.08/4}<6`$. The bounded enumeration through 200000 gives respectively 8 and 4 points of nonzero ordinate, all of height $`>4`$ by the same five-duplication test. These counts include both signs. This proves primitivity.

## 4. A split auxiliary field and exact derivatives

Take $`K=\mathbb Q(\sqrt{-111})`$. This has odd fundamental discriminant, units just signs and all four level primes split. For $`d=-7,-70`$, the companion twist by the character of $`K`$ has conductor $`111^2 N_d`$ and sign $`+1`$, by the coprime primitive twist formula. The sign changes because the character is odd and all level primes split. Let $`L_d^*(1)`$ be its central value. Then
```math
r_d=\sqrt{111}\,L_d^*(1)/w_d^-=
                \begin{cases}64&d=-7,\\256&d=-70.\end{cases}        \tag{5}
```
Indeed the cusps of denominator 111 prime to the level are all equivalent. The odd Gauss sum gives an imaginary period after multiplication by $`c_d`$, so $`r_d\in\frac14\mathbb Z`$. The finite intervals in §5 force (5). This uses the imaginary length of the **negative twist**, equal to $`\omega^+/\sqrt{|d|}`$.

Use the conductor-one split Gross–Zagier theorem with the full class-group sum $`T_d`$ of maximal-order Heegner points, normalized by subtracting the cusp at infinity, and mapped to $`X_d(K)`$ by §2. The version we use is
```math
L_D'(0)L_d^*(1)
       =\frac{2\mathcal A_d}{\sqrt{111}\,c_d^2}\,H_{X_d}(T_d),
      \qquad
      \mathcal A_d=\int_{X_d(\mathbb C)}
          |\omega_{X_d}\wedge\overline{\omega_{X_d}}|=2w_d^+w_d^- . \tag{6}
```
Here $`X_d`$ denotes the elliptic curve. The diagonal is the absolute Poincaré height, equal to the full canonical abscissa height. This is the classical theorem as stated in §2, “Split Gross–Zagier normalization”, of the [October 7 exact low-corank manuscript](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf), also used in [`tame-quintic.md`](tame-quintic.md) §1. Only that classical identity is imported from the normalization discussion. There is no division by the class number and no hypothesis that the differential multiplier is one.

By (5) and the analytic rank-zero theorem the anti-invariant part of $`X_d(K)\otimes\mathbb Q`$ vanishes. Thus $`2T_d`$ agrees with $`T_d+\overline{T_d}`$ up to torsion. By §3 its free projection is $`kR_d^*`$ for some integer $`k`$. Equation (6) yields
```math
\frac{r_d L_D'(0)}{4w_d^+ H_d}
           =\frac{H_{X_d}(T_d)}{c_d^2 H_d}
           =\left(\frac{k}{2c_d}\right)^2 .                        \tag{7}
```
This is a square of a multiple of $`1/8`$. For $`c=\prod_q c_q(X_d)`$, the finite checks below prove
```math
\left|\frac{8L_D'(0)}{c\,w_d^+H_d}-1\right|<0.005 .
```
Thus the left side of (7) is within relative error $`0.005`$ of $`r_dc/32`$, equal respectively to $`64`$ and $`1024`$. The only possible squares on the indicated grid are $`8^2`$ and $`32^2`$, since even the lower neighbor of $`32^2`$ differs by more than $`0.007`$ in relative value. This proves the two remaining formulas in (2). It also fixes the free indices of the actual trace points as $`8c_{-7}`$ and $`32c_{-70}`$ relative to the displayed rational generators in the rationalized free line.

## 5. Finite replay and error bounds

Run with cypari2.

```sh
python3 -B marked-59-calibration.py
```

The PARI inputs are the Tate reductions on the given equations, good-prime counts at 3 and 11, the integral Hecke coefficient list of $`E`$, and the bounded rational point enumeration by ellratpoints in §3. We describe the analytic checks to specify the accuracy needed. All rounded operations in the program use integers.

For a twist of conductor $`M`$ set $`\lambda=2\pi/\sqrt M`$, $`a_n=\chi_D(n)a_n(E)`$. The function $`g(u)=e^u f_D(i e^u/\sqrt M)`$ satisfies $`g(-u)=\epsilon g(u)`$ with $`\epsilon`$ the functional sign. Thus nonzero $`g(0)`$ forces $`+1`$, and nonzero $`g'(0)`$ forces $`-1`$. Their tests are
```math
\sum_n a_n e^{-\lambda n},\qquad
    \sum_n a_n(1-\lambda n)e^{-\lambda n}.
```
By the usual folded Mellin formula the central value for sign $`+1`$ is $`2\sum a_n e^{-\lambda n}/n`$, and for sign $`-1`$ the first derivative is
```math
2\sum_{n\ge1}\frac{a_n}{n}\,E_1(\lambda n),\qquad
              E_1(x)=\int_x^\infty e^{-v}\frac{dv}{v}.
```
Indeed on the upper half the derivative brings in $`\log(y\sqrt M)`$, and integration by parts gives $`E_1`$. The tests give the following intervals, displayed slightly enlarged.

| $`D`$ | sign test | central value or derivative |
|---|---|---|
| 40 | $`10<g(0)<11`$ | $`2.375<L_{40}(0)<2.379`$ |
| $`-7`$ | $`-19<g'(0)<-18`$ | $`5.484<L_{-7}'(0)<5.489`$ |
| $`-280`$ | $`-9<g'(0)<-8`$ | $`11.677<L_{-280}'(0)<11.682`$ |

The following bounds justify the comparisons in the program.

* With $`S=2^{144}`$ the two alternating inverse tangent series of Machin's formula certify $`\lfloor S\pi\rfloor`$. The scaled frequency has error at most $`2/S`$ in ordinary units. The lengths $`\omega^+,\omega^-`$ are $`\pi`$ divided by the arithmetic-geometric means of $`(\sqrt{17},\sqrt7)`$ and $`(\sqrt{17},\sqrt{10})`$ respectively. The six steps leave a checked gap at most $`2^{30}/S`$, with rounding errors less than $`3^8/S`$ by induction on the interval $`[2,5]`$. The final period errors are $`<2^{34}/S`$.
* For the three rows the scaled frequencies divided by $`S`$ lie between $`1/200`$ and $`1/50`$, and for the two companions between $`1/21000`$ and $`1/6000`$. The 48-term exponential with its constant term has error $`<110/S`$ including rounding and frequency error, by the factorial tail and the contracting recurrence. The powers through 450000 have error $`<10^8/S`$ by telescoping. At $`|a_n|\le 2n`$ all the accumulated rounding errors in the exponential sums are $`<10^{-20}`$.
* Truncate the three Fricke tests and the first value at scaled argument 32. For the tests the omitted absolute sum is at most
```math
\frac{2}{\lambda^2}
                  \int_{31.97}^\infty t(1+t)e^{-t}\,dt <10^{-5},
```
by the decreasing sum comparison, also allowing for rounding the cutoff. The central-value tail is smaller. For the companions truncate at argument 21. The tails are $`<4\cdot21000 e^{-20.99}<0.00007`$. Thus even after multiplication by $`\sqrt{111|d|}/\omega^+<100`$, the checked errors less than $`0.01`$ from the integers in (5) imply true errors $`<0.02`$. For $`D=40`$ the program checks distance $`<0.01`$ from 16 for the scaled value in §2, sufficient with these bounds.
* For the derivatives keep the terms with scaled argument $`t\le16`$, replacing $`E_1(t)`$ by
```math
\log(16/t)+\sum_{j=1}^{128}\frac{(-16)^j-(-t)^j}{j!\,j}.
```
The tail of the series after 128 is $`<10^{-50}`$, by the factorial bound. For each argument the rounding error in the power recurrence, with unit error per step in scaled units, is bounded by $`e^{16}/S`$ at every step, by the factorial denominators. The logarithm uses powers of two and the 64-term odd series in $`(a-b)/(a+b)`$ for $`1\le a/b\le2`$. Its tail is $`<10^{-60}`$ per reduced logarithm and rounding error $`<10^4/S`$ by geometric contraction. This applies also to (4), with fewer than $`2^{16}`$ reductions by two in the finite tests. Allowing for rounding of $`t`$ using the derivative $`-e^{-t}/t`$ does not affect the following coarser bounds. At most 3200 terms incur the missing $`E_1(16)\le e^{-16}/16`$, each with multiplier at most 4. The rest of the omitted sum is at most $`4\cdot 200 e^{-15.97}/15.97`$. The total derivative error is $`<0.0002`$.
* Before enlarging the intervals the program compares the folded derivative to $`c\, w_d^+\,4^{-5} h_x(32R_d^*)/8`$, finding relative error less than $`0.001`$. The finite approximations to $`H_{-7}`$ and $`H_{-70}`$ lie respectively between $`4.18,4.20`$ and $`7.04,7.06`$. Combining the period and derivative errors and (4) gives the $`0.005`$ bound used in (7).

## 6. The three twists on the same coefficient sequence

Use the integer $`h(P)`$, weight $`w(P)`$, coefficients $`c_n`$ and harmonic numbers $`J_n`$ of [`marked-59-poisson.md`](marked-59-poisson.md) §4. The splitting in [`incidence-character-pencil-modular-coset.md`](incidence-character-pencil-modular-coset.md) gives
```math
\chi_D(h(P))=1\qquad(D=1,40,-7,-280)                          \tag{8}
```
for **every** rational point, including the torsion orbit. In detail, the bad primes do not divide $`h(P)`$. At a good prime $`q\mid h(P)`$, the point $`(10,0)`$ has a half modulo $`q`$, so $`10`$ and $`-7`$ are squares modulo $`q`$. The two characters and their product all give 1, including at prime powers in $`h(P)`$.

Thus $`c_n\chi_D(n)`$ are obtained by replacing only the modular primitive in that power series by its twist. For $`\Re s>1/2`$ one has exactly
```math
\sum_{n\ge1}c_n\chi_D(n)n^{-s}
       =L_D(s)\sum_{P,Q} w(P)(h(P)h(Q))^{-s}.
```
The rightmost factor is absolutely convergent for $`\Re s>0`$ and independent of the choice of the four characters. In particular the cross-ratio of the four series, ordered as in $`\mathcal G`$, has meromorphic continuation equal to $`\mathcal G`$, regardless of continuation of the individual point sums.

There is also a version by finite rational sums. Let $`r_D=2,0,1,1`$ in order $`D=1,40,-7,-280`$, and set
```math
U_D=\lim_{X\to\infty}
           \frac{\sum_{n\le X}\chi_D(n)c_n(J_X-J_n)^2}{J_X^{4-r_D}}.
```
Then, writing $`A=4\pi^3/(\Omega_E R_E)`$, we have
```math
U_1=2A C_E,\qquad U_{40}=A L_{40}(0)/6,\qquad
            U_D=2A L_D'(0)/3\quad(D=-7,-280).
```
Indeed the summatory weight through logarithmic size $`t`$ is $`A t^2+o(t^2)`$ in all four cases by (8). Apply (11) of [`marked-59-poisson.md`](marked-59-poisson.md), with the same error proof and harmonic replacement there. The new linear term uses
$`\int_{[0,T]} (T-v)dM(v)\sim A T^3/3`$. Consequently
```math
\mathcal G(0)
                     =\frac43\,\frac{U_1 U_{40}}{U_{-7}U_{-280}}.   \tag{9}
```
Both products have total logarithmic degree six before passage to the limits. The numerical factor in (9) comes from the different orders in the separate convolutions.

## 7. Unconditional reconstruction from one class of primes

For $`x_q=q^{-1-s}`$, define
```math
J(s)=\frac{1-x_5}{1+x_5}\frac1{1-x_7^2},\qquad
  V_q(s)=\frac{1+a_q(E)x_q+q x_q^2}{1-a_q(E)x_q+q x_q^2}.
```
In the half-plane $`\Re s>1/2`$,
```math
\boxed{\displaystyle \mathcal G(s)
                         =J(s)\prod_{q\in\mathcal C} V_q(s)^2 .}     \tag{10}
```
Indeed write $`\alpha=(10/q),\ \beta=(-7/q)`$ at a good prime. The four coefficients of the trace in the local factors carry signs $`1,\alpha,\beta,\alpha\beta`$. They cancel in pairs if $`\beta=1`$ or $`\alpha=-1`$. Otherwise they give $`V_q(s)^2`$. By §1 the factors at 2 and 17 are one, the factor at 5 is $`(1-x_5)/(1+x_5)`$, and the factor at 7 is $`1/(1-x_7^2)`$. In particular
```math
J(0)=\frac{2}{3}\frac{49}{48}=\frac{49}{72}.
```
No prime of (1) occurs in the indices $`h(P)`$ in (8).

Here is a finite reconstruction requiring only the traces in (1), the specified local factors and the numerical levels. In particular it can be used without assuming convergence of an Euler product at the center or any location of noncentral zeros. It uses a large cutoff and is intended as a mathematical determination, without a claim of efficient computation.

For $`n\ge8`$ take $`s_j=1+j/n,\ 1\le j\le n`$. Use the finite product in (10) through $`q\le n^{4n}`$ to compute rationals $`v_j`$ within $`n^{-n}`$ of that finite product including $`J(s_j)`$, multiplied by $`7^{-1-s_j}`$. All rational powers in this prescription can be enclosed by integer arithmetic. Seek rational polynomials $`P_n,Q_n`$ of degree at most $`\lfloor n/2\rfloor`$, with coefficients of absolute value at most $`n`$, satisfying
```math
Q_n(0)=1,\qquad
        |P_n(s_j)-v_j Q_n(s_j)|\le n^{-\lfloor n/4\rfloor}
                            \quad(1\le j\le n).                     \tag{11}
```
This is finite rational linear feasibility. Use any solution, and output zero at infeasible stages. All sufficiently large stages are feasible, and independently of these choices
```math
7P_n(0)=\mathcal G(0)+O(e^{-c n\log n})                  \tag{12}
```
for some fixed $`c>0`$. In particular (12) does not use the equality sought for $`\mathcal B`$.

To prove this, put
```math
\Lambda_D(s)=\left(\frac{\sqrt{N_d}}{2\pi}\right)^{1+s}
                       \Gamma(1+s)L_D(s),
```
using $`N`$ for $`D=1`$. The two entire functions $`\Lambda_1\Lambda_{40}/s^2`$ and $`\Lambda_{-7}\Lambda_{-280}/s^2`$ are even and have nonzero constant terms. Normalize both by dividing by the second function's value at zero, and call the resulting pair $`a,b`$, so $`b(0)=1`$. They satisfy
```math
a(s)/b(s)=7^{-1-s}\mathcal G(s)
```
because $`NN_{10}/(N_{-7}N_{-70})=1/49`$. On the circle of radius $`R\ge2`$, each is bounded by $`\exp(O(R\log R))`$. This follows from the usual split Mellin representation for each completed form with exponential decay at both ends after the Fricke substitution, or from the standard growth bound for completed weight-two cusp forms. On the real interval $`[1,2]`$ the denominator is bounded away from zero by absolute Euler convergence. Hasse's bound gives a uniform error $`O(n^{-2n})`$ from omitting the primes above $`n^{4n}`$, by summing $`q^{-3/2}`$ even over all integers. Hence $`v_j=a(s_j)/b(s_j)+O(n^{-n})`$.

Taylor truncations of $`a,b`$ at degree $`\lfloor n/2\rfloor`$ have bounded coefficients and uniform error $`\exp(-(\tfrac38+o(1))n\log n)`$ on $`[1,2]`$, as an upper bound by Cauchy's estimate at radius $`n^{3/4}`$. Thus the inequalities in (11) hold with room to spare for large $`n`$, and a rational approximation retaining $`Q_n(0)=1`$ proves feasibility.

For any solution, the entire function $`F=P_n b-Q_n a`$ satisfies
$`|F(s_j)|\ll n^{-\lfloor n/4\rfloor}`$
by (11) and the bound $`Q_n(s_j)=O(n^2 2^{n/2})`$. Interpolate at the $`n`$ sample points. The sum of absolute Lagrange weights at zero is at most
```math
\sum_{j=1}^n \frac{(2n)^{n-1}}{(j-1)!(n-j)!}
                =\frac{(4n)^{n-1}}{(n-1)!}=e^{O(n)}.
```
For the Cauchy remainder at zero on $`|s|=\sqrt n`$, the ratio of nodal products is bounded by $`(2/(\sqrt n-2))^n`$. On that circle $`|F|\le\exp((\tfrac14+o(1))n\log n)`$ by the degree, coefficient and entire growth bounds. It follows that $`F(0)=P_n(0)-\mathcal G(0)/7=O(e^{-c n\log n})`$, proving (12).

## 8. Two rank-two curves over the real field

Let $`F=\mathbb Q(\sqrt{10})`$ and $`B=X_{-7}`$. We compare $`E/F`$ and $`B/F`$. In this section use the regulator of the full height **relative to $`F`$**, given by twice the absolute height at each entry. For the period use the product over the two real embeddings of the full real periods, with the finite minimal differential corrections, divided by $`\sqrt{40}`$. Write $`c(Y/F)`$ for the product of the finite component numbers and $`t(Y/F)`$ for the torsion order. Define
```math
M(Y/F)=
         \frac{L^*(Y/F,1)\,t(Y/F)^2}
           {\Omega_{Y/F}\operatorname{Reg}_{Y/F}\,c(Y/F)}
```
with $`L^*`$ the leading Taylor coefficient. We prove
```math
\boxed{\begin{array}{c|cc}
                &E/F&B/F\\ \hline
    \operatorname{rank}&2&2\\
    t(Y/F)&4&4\\
    \operatorname{Reg}_{Y/F}&4R_E&4H_{-7}H_{-70}\\
    \Omega_{Y/F}&\Omega_E^2/\sqrt{40}&\Omega_{-7}^2/\sqrt{40}\\
    c(Y/F)&32&128\\
    M(Y/F)&\mathcal B&1 .
 \end{array}}                                                       \tag{13}
```
No order of a Tate–Shafarevich group over $`F`$ is asserted in (13).

For the ranks, Artin formalism gives the numerator and denominator of $`\mathcal G`$ respectively as these two field $`L`$-functions. The free rational eigenspaces are those of $`E,X_{10}`$ for the first and $`B,X_{-70}`$ for the second. The rank-zero theorem applied to (2), and the rank calculations above, give $`2+0`$ and $`1+1`$. At 3 the field splits, and the residue orders of both curves are 4. At 11 the field is inert, and both orders over $`\mathbb F_{121}`$ are $`12^2-4^2=128`$. Thus the torsion is precisely the four rational two-torsion points.

The two evident bases in the free lattice are $`P_1,P_2`$ of [`marked-59-poisson.md`](marked-59-poisson.md) and $`R_{-7}^*,\iota R_{-70}^*`$, respectively, with $`\iota:X_{-70}\to B`$ dividing abscissae by 10 and ordinates by $`10\sqrt{10}`$. For either basis the full free quotient by these generators is killed by two. Indeed the sum and difference with a conjugate lie in the respective rational eigengroups, and the negative eigengroup corresponds to rational points on the twist. Here this applies to the literal group difference, with no need for integral diagonalization modulo torsion.

We check the remaining two-index issue. At the three roots $`r`$ of a split cubic use the usual rational two-descent coordinates $`x-r`$, replacing the zero factor when $`x=r`$ by the product of the other two, and using ones at the origin. These coordinates multiply modulo squares under addition. A rational number is a square in $`F`$ just when it or ten times it is a rational square. In the indicated root order $`(0,10,17)`$ for $`E`$ and $`(-56,-7,63)`$ for $`B`$, the two generator vectors are respectively
```math
\begin{array}{c|cc}
  E&(1,-9,-16)&(8,-2,-9)\\
  B&(121,72,2)&(4913,-3025,-14365)/162 .
 \end{array}
```
In each row multiply any subset of its two vectors by one of the four torsion vectors. Only the empty subset with the identity torsion vector gives three squares in $`F`$. This is checked by the 16 tests per row in the replay. Thus no nonzero free combination modulo two can be twice a point up to torsion. The bases are full. The two eigenlines for $`B/F`$ are orthogonal by Galois invariance, and $`\iota`$ preserves absolute canonical heights. This proves the regulator line of (13).

Here are the local checks, in the same prime order as §1. There is one prime above each of $`2,5,7,17`$. The first two ramify and the last two are inert.

* At 2 the two curves are locally isomorphic since $`-7`$ is a square in $`\mathbb Q_2`$. Their minimal discriminant valuations over $`\mathbb Q_2`$ are 6, hence 12 on extending the given models. The conductor over $`F_2`$ has exponent $`5+6-2\cdot3=5`$. Indeed induction of the restricted two-dimensional representation is the original plus its twist by the local character of $`F_2/\mathbb Q_2`$. The conductor-discriminant formula adds twice the local discriminant exponent 3 to the conductor over $`F_2`$ since the residue degree is one. Thus there is no good reduction, so the models of discriminant valuation 12 are minimal. The reduction is additive, and the geometric component group has order at most four. In the original model $`(10,0)`$ reduces to a singular point and has a half over $`F_2`$, since $`10`$ and $`-7`$ are squares there. That half has component of order four. Thus both local factors are 4.
* At 5 the multiplicative reductions with discriminant valuation two become multiplicative with valuation four. The splitting type is unchanged by this ramified extension with trivial residue extension. It is nonsplit for $`E`$ and split for $`B`$, giving factors 2 and 4. The given models remain minimal.
* At 7 the multiplicative reduction of $`E`$ becomes split, of type $`I_2`$, giving 2. For $`B`$ the additive factor is already 4, the maximal geometric size, so it stays 4 over the unramified extension. At 17 both curves have split multiplicative reduction of type $`I_2`$ after base change. There is no minimality correction at either inert prime by unramified base change.

This gives $`c(E/F)=4\cdot2\cdot2\cdot2`$ and $`c(B/F)=4\cdot4\cdot4\cdot2`$ with no finite period correction. The period line of (13) follows. Inserting (2) in the leading terms gives the last line. In particular the comparison with the ratio of full algebraic factors over this field is precisely (3). It leaves the same $`\mathcal B`$ as the rational problem.

## 9. A shorter prime sum assuming zero location

This section alone assumes the Riemann hypothesis for the four elliptic $`L`$-functions in $`\mathcal G`$. For $`q\in\mathcal C`$ write $`b_{q,j}=\alpha_q^j+\beta_q^j`$, using the two roots of $`X^2-a_q(E)X+q`$. For $`T\to\infty`$ one has
```math
\begin{aligned}
   &4\sum_{\substack{q\in\mathcal C,\ j\ {\rm odd}\\j\ge1,\ q^j\le e^T}}
         \frac{b_{q,j}}{j q^j}\left(1-\frac{j\log q}{T}\right)\\
     &\qquad =
      \log\left(\frac{18 R_E\mathcal B}{7 y_0^2 H_{-7}H_{-70}}\right)
       +\frac{(25/24)\log7-(5/12)\log5}{T}
       +o(T^{-1}).                                                \tag{14}
 \end{aligned}
```
In particular there is no prime-square correction.

Here are analytic details of the smoothing. Set $`g(s)=\log(\mathcal G(s)/J(s))`$, using the real branch to the right of zero. This logarithm is holomorphic on $`\Re s>0`$ by the hypothesis, and regular at zero by the cancellation of orders. Its series from (10) for $`\Re s>1/2`$ is exactly the odd-power sum before the weight. The even completed ratio in §7 gives $`\mathcal G'(0)/\mathcal G(0)=\log7`$. Differentiating $`J`$ then gives the displayed $`1/T`$ coefficient $`g'(0)`$.

For precision, the following standard logarithm bound suffices. For $`0<\sigma\le1`$ and integer $`|n|\ge 3`$,
```math
\int_n^{n+1}|g(\sigma+it)|\,dt\ll\log(2+|n|).
```
Indeed apply the logarithmic derivative of the Hadamard product to each completed $`L`$-function, subtracting its value at $`1+it`$ in our shifted variable. There are $`O(\log(2+|n|))`$ zeros per unit interval, by the usual fixed-conductor zero count, also obtained by Jensen on fixed disks centered at $`1+it`$ using the absolute Euler lower bound there, polynomial vertical growth and Stirling's formula. The distant zeros contribute $`O(\log(2+|n|))`$ by the sum of inverse squared distances. The gamma derivatives cost at most the same by Stirling, and the initial $`L`$-logarithm and derivative at $`1+it`$ are bounded by absolute convergence. Integrating horizontally, nearby zeros contribute only logarithms $`\log(\sigma+i(t-\gamma))`$ with bounded argument, by the assumed zero location. Their absolute integrals are uniformly bounded per zero. The same argument on bounded intervals separated from zero works with finitely many such logarithms. It gives convergence in local $`L^1`$ to the boundary values as $`\sigma\downarrow0`$.

The sum in (14) is the integral of $`e^{Ts}g(s)/(Ts^2)`$ on $`\Re s=1`$, divided by $`2\pi i`$, by the first Riesz kernel. Subtract $`g(0)+g'(0)s/(1+s)`$ from $`g(s)`$. Its contribution is $`g(0)+g'(0)(1-e^{-T})/T`$. The remainder divided by $`s^2`$ is regular at zero and has integrable boundary values by the bound just proved. Move to positive lines tending to zero, using horizontal segments at heights chosen by the integral bound, or the same logarithm estimate away from the zero ordinates. More explicitly, integrating the bound also in $`\sigma\in(0,1]`$ gives horizontal segments in each unit strip with integral $`O(\log(2+|n|))`$ in $`\sigma`$, sufficient after division by $`s^2`$. Passage to the boundary follows by the local $`L^1`$ statement and the summable tail bound. Riemann–Lebesgue gives $`o(1/T)`$ from the remainder. This proves (14).

The right side would have $`\mathcal B=1`$ if the remaining real equality held. Neither the unconditional reconstruction (12) nor the conditional smoothing (14) evaluates that factor independently of the elliptic leading terms.

The companion calculation is in [`marked-59-calibration.py`](../checks/marked-59-calibration.py).
