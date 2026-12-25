# The torsor difference as sums of squares on actual congruence classes

Use $`E:y^2=x(x-10)(x-17)`$, its full abscissa height $`H`$, and the arithmetic test of [`incidence-character-pencil-divisor-duality.md`](incidence-character-pencil-divisor-duality.md). In particular $`M=(\lceil e^{2T}\rceil!)^{1+\lceil10T\rceil}`$, and $`\mathcal W_{M,d}`$ is the group of $`M`$-torsion Weil–Châtelet classes locally soluble off $`d`$ with local characters annihilating the indicated formal subgroups at $`d`$. Use the same smooth nonnegative $`\psi`$ with $`\psi(x)=x^2/2`$ near zero, and fix $`0<\sigma<1`$ with support in $`[-\sigma,\sigma]`$.

Let $`h(P)`$ be the positive **integer** of [`incidence-character-pencil-modular-denominators.md`](incidence-character-pencil-modular-denominators.md). Let $`\mathcal C_d`$ be the partition of $`E(\mathbb Q)`$ by congruence modulo $`d`$, and $`I_d=|\mathcal C_d|`$. With $`H_{\max}=t(\log t)^2`$, define for $`b=1,2`$
```math
V_T(b)=\frac{T^2}{140(2\pi t)^2}
       \sum_{d\ge1}\frac{d}{|\mathcal W_{M,d}|}
         \psi\!\left(\frac{\log(d/b)}{T}\right)
         \sum_{C\in\mathcal C_d}
           \left(\sum_{\substack{P\in C\\H(P)\le H_{\max}}}
                     h(P)e^{-(2+1/(2t))H(P)}\right)^2 .            \tag{1}
```
Use $`t=\exp(e^{2T})`$ for the full limit. This large scale avoids a uniform Diophantine hypothesis. Section 3 gives an ordinary exponential scale along an unbounded sequence. With $`B_E=C_Ed_E^2/(\Omega_E cR_E)`$, we obtain
```math
\boxed{\displaystyle
        \lim_{T\to\infty}\left(\frac{V_T(2)}2-V_T(1)\right)
                 =\frac{\pi}{280\sqrt{17}}\,
                                      \frac{B_E}{|\mathcal X|}.}    \tag{2}
```
As before the quotient is taken as zero if $`\mathcal X`$ is infinite. Thus the arithmetic target for this particular curve is a universal geometric constant, $`\pi/(280\sqrt{17})`$. The finite test uses no elliptic period, regulator or Frobenius coefficients in its definition.

## 1. Determinants on a fixed class

Write $`a(P)=h(P)e^{-2H(P)}`$, $`S=(10,0)`$ and $`\Delta(P,Q)=\det(v(P),v(Q))^2`$ with the real normalization in the modular-denominators note. In the dyadic test of the divisor-duality note insert
```math
\frac{\Delta(P,Q)+\Delta(P+S,Q)}{2}
```
into the pair sum, with the congruence $`P\equiv Q\bmod d`$ unchanged in both terms. The resulting finite sums are exactly (1), by the pointwise identity (4) of the modular-denominators note. Neither the second congruence class nor the torsor weight is translated. In particular this is a conservation identity **before** passage to Haar probability or a large height limit.

For the analysis put $`\Gamma=E(\mathbb Q)/\mathcal T`$ with $`\mathcal T`$ the torsion, and use the norm $`\sqrt H`$ on the rank-two lattice. Let $`K_d\subset E(\mathbb Q)`$ be the simultaneous congruence kernel and $`\Lambda_d`$ its projection to $`\Gamma`$. Then
```math
[\Gamma:\Lambda_d]=I_d|\mathcal T\cap K_d|/d_E.
```
The distinction matters in counting the frequencies even though the prefactor below uses the full $`I_d`$.

## 2. A nonnegative theta expansion

Use $`y_0=\Im\tau>0`$ and the real coordinate $`u`$ of the modular-denominators note. The homomorphism $`\alpha=2u\bmod1`$ kills the full rational torsion. Lift it from $`\Gamma`$ to a real linear form, still denoted $`\alpha`$, and write $`\Theta=\theta_3(0|\tau)`$ in the angle convention. By the one-point identity (8) there,
```math
a(P)=\Theta^{-1}\sum_{n\in\mathbb Z}
                    e^{-\pi y_0 n^2+2\pi i n\alpha(\bar P)} .
```
The weight lies between $`(7/17)^{1/4}`$ and one. Extend the height sums in (1) temporarily to all rational points. For a fixed $`d,t`$ their sum of squares satisfies
```math
\begin{aligned}
 S_{d,t}
  &:=\frac1{(2\pi t)^2}\sum_{C\in\mathcal C_d}
          \left(\sum_{P\in C} a(P)e^{-H(P)/(2t)}\right)^2\\
  &=\frac{d_E^2}{R_E\Theta^2 I_d}
       \sum_{\rho\in\Lambda_d^\vee/\Gamma^\vee}
         \left(\sum_{\substack{n\in\mathbb Z\\\ell\in\Gamma^\vee}}
         e^{-\pi y_0 n^2-2\pi^2t\|\ell-n\alpha-\rho\|^2}\right)^2. \tag{3}
 \end{aligned}
```
Here $`{}^\vee`$ denotes the dual lattice and the dual norm is used. Indeed finite character orthogonality on $`E(\mathbb Q)/K_d`$ gives $`1/I_d`$ times the sum of the absolute squares of the character sums. Characters nontrivial on $`\mathcal T`$ give zero by translation invariance of both weights under all rational torsion. The others have the indicated representatives $`\rho`$. Sum first over torsion and apply Gaussian Poisson summation on $`\Gamma`$ to each frequency. Its factor is $`2\pi t/\sqrt{R_E}`$, proving (3).

This formula includes every imprimitive character. It also has a real lattice interpretation. The one-point weight times $`\Theta`$ is
```math
y_0^{-1/2}\sum_{j\in\mathbb Z}
                           e^{-\pi (j+\alpha(\bar P))^2/y_0}
```
by one-dimensional Poisson summation. Thus the square on each class is a Gaussian sum in two copies of a rank-three lattice coset, including the finite number of torsion lifts. No averaging over independent real coordinates is imposed.

In (3) the term with both inner copies at $`n=0,\ell=0`$ and $`\rho=0`$ gives the lower bound $`d_E^2/(R_E\Theta^2 I_d)`$. All surplus terms are nonnegative and nonincreasing in $`t`$. They tend to zero for every fixed $`d`$, since $`n\alpha`$ is never rational modulo the dual lattice when $`n\ne0`$. A rational value on a nontorsion generator would force a multiple of that point to vanish in the real group. For (2) we need the absolute errors after summation over the growing family.

## 3. Uniform control of the nonzero frequencies

The sum in (3) for the tested $`d\le2e^{\sigma T}`$ satisfies, for every fixed $`A>0`$,
```math
\sum_{\rho\in\Lambda_d^\vee/\Gamma^\vee}
         \left(\sum_{n,\ell}
          e^{-\pi y_0 n^2-2\pi^2t\|\ell-n\alpha-\rho\|^2}\right)^2
                          =1+O_{E,A}(e^{-AT}).                      \tag{4}
```
The constants here and below can also depend on the fixed tests and scales.

First, the Gaussian sum over $`\ell`$ for an arbitrary real shift $`s`$ is $`O_E(\exp(-\pi^2 t\,\operatorname{dist}(s,\Gamma^\vee)^2))`$ for $`t\ge1`$, by removing half the exponent and bounding the remaining shifted Gaussian at $`t=1`$. In particular the portion $`|n|>T`$ is $`O_E(e^{-c_1 T^2})`$ uniformly for each $`\rho`$, even in the square since the full inner sum is bounded. The number of $`\rho`$'s is at most $`I_d\le N_d\ll_{E,\epsilon}d^{1+\epsilon}`$, with $`N_d`$ the full local group size in the divisor-duality note. For $`n=0`$ the nonzero frequencies have norm at least $`c_2/I_d`$, as $`I_d\rho\in\Gamma^\vee`$.

For $`1\le |n|\le T`$, write $`r_\rho`$ for the order of $`\rho`$ in $`\Lambda_d^\vee/\Gamma^\vee`$, using $`r_0=1`$. There is a bound independent of the modulus
```math
\operatorname{dist}(n\alpha+\rho,\Gamma^\vee)
                        \ge \exp(-C_E' |n| r_\rho).
```
Here is the rank-two simultaneous approximation argument, adapted from an earlier calculation on arithmetic surfaces. In fixed lattice coordinates take $`m=|n|r_\rho`$ and $`k`$ a closest integral vector to $`m\alpha`$. By pigeonholing the residues $`v\cdot k\bmod m`$ on a square of side $`\lceil\sqrt m\rceil`$, then taking a difference, we find $`0\ne v\in\Gamma`$ with $`\|v\|\ll_E\sqrt m`$ and $`v\cdot k\equiv0\bmod m`$. Thus
```math
\|\alpha(v)\|_{\mathbb R/\mathbb Z}
                    \ll_E m^{-1/2}\operatorname{dist}(m\alpha,\Gamma^\vee).
```
For a lift $`R`$ of $`v`$, $`2R`$ is nonzero on the real identity circle with $`H(2R)\ll_E m`$. A small real distance $`s`$ from the origin gives $`x(2R)\asymp_E s^{-2}`$, while $`\log^+|x(2R)|\le H(2R)+O_E(1)`$. This bounds the left side below by $`\exp(-C_E''m)`$. Now multiply $`n\alpha+\rho`$ by $`r_\rho`$ to remove the rational shift and absorb the polynomial loss into the exponential.

In fact if $`1+\epsilon_{d,t}`$ denotes the left side of (4), then for $`t\ge2`$
```math
0\le\epsilon_{d,t}
            \ll_E\sum_{\rho\in\Lambda_d^\vee/\Gamma^\vee}
                    \exp\left(-c_3(\log t/r_\rho)^2\right).         \tag{5}
```
For each $`\rho`$ take the low range $`1\le|n|\le(\log t)/(4C_E'r_\rho)`$. The preceding distance bound makes its Gaussian cost $`O_E(e^{-c_4\sqrt t})`$, using $`\sum_n e^{-\pi y_0n^2}<\infty`$. The complementary nonzero $`n`$ give the stated estimate by the Gaussian tail in $`n`$. The $`n=0`$ terms after removing the central term have cost $`O_E(e^{-c_5t/r_\rho^2})`$ since $`r_\rho\rho\in\Gamma^\vee`$. The full inner sums are bounded, so these estimates pass to their squares, proving (5).

In particular (4) follows with $`t=\exp(e^{2T})`$. One can also take
```math
\log t=\exp\left(\sigma T+C_1\sqrt T/\log T\right)
```
for a sufficiently large constant $`C_1`$ depending on the curve and $`\sigma`$. Indeed
$`\log(N_d/d)\ll_E 1+\sum_{p\mid d}p^{-1/2} \ll_E 1+\sqrt{\log(2d)}/\log\log(3d)`$
by splitting at $`\log(2d)`$ and using Chebyshev's bound below that split and the number of prime factors above it. Hence $`r_\rho\le I_d\le N_d`$ makes $`(\log t)/r_\rho`$ exceed every power of $`T`$ uniformly on the tested range with this choice. The new bound controls moduli up to $`(\log t)^{1-o(1)}`$.

### A smaller scale along a sequence

Fix any $`\kappa>4\sigma`$. Choose numbers $`\sigma<\sigma'<\beta`$ with $`2(\sigma'+\beta)<\kappa`$. Let $`q_j`$ be the denominators of the continued-fraction convergents to the irrational number $`\alpha(P_0)`$ at a fixed nontorsion point $`P_0`$, and set
```math
T_j=\frac{\log q_j}{\beta},\qquad
                         t_j=e^{\kappa T_j}.
```
Then (4) holds with these parameters. Indeed $`I_d\le e^{\sigma'T_j}`$ for all large $`j`$, so $`|n|I_d<q_j`$ in the range $`1\le|n|\le T_j`$. The best-approximation property gives $`\|nI_d\alpha(P_0)\|_{\mathbb R/\mathbb Z}\ge1/(2q_j)`$. Evaluating $`I_d(\ell-n\alpha-\rho)`$ on the free projection of $`P_0`$ therefore bounds the dual norm of the original linear form below by $`c_6/(q_j I_d)`$. Thus $`t_j`$ times the squared norm is at least $`c_6^2\exp((\kappa-2\beta-2\sigma')T_j)`$, as needed. The $`I_d`$ in this denominator accounts for passage to the congruence lattice. In particular $`t=e^{3T}`$ is available along this sequence if $`\sigma<3/4`$.

## 4. The limit and what the conservation gives

The height cutoff omitted in (3) changes $`S_{d,t}`$ by $`O_{E,N}(t^{-N})`$ for any fixed $`N`$, uniformly in $`d`$, by the total Gaussian tail and $`0<a(P)\le1`$. With the scales of §3, (3)–(4) and the bound $`\sum_{d\le2e^T}d=O(e^{2T})`$ give
```math
V_T(b)=\frac{d_E^2}{140 R_E\Theta^2}\,
           T^2\sum_{d\ge1}\frac{d}{I_d|\mathcal W_{M,d}|}
                          \psi\!\left(\frac{\log(d/b)}T\right)+o(1).
```
By (5) of the divisor-duality note, $`1/(I_d|\mathcal W_{M,d}|)`$ may be replaced by $`1/(x_M N_d)`$, $`x_M=|\mathcal X[M]|`$, at total cost $`o(1)`$. The finite cohomological comparison is independent of $`t`$. Applying the pole cancellation and Taylor expansion (8)–(10) of that note yields
```math
\frac{V_T(2)}2-V_T(1)=
                  \frac{C_E d_E^2}{560 R_E c \Theta^2 x_M}+o(1).
```
Now $`\Theta^2=\Omega_E\sqrt{17}/(2\pi)`$, with the full real period. This proves (2) since the levels exhaust the torsion of $`\mathcal X`$. All rates here are independent of any growth estimate for $`x_M`$.

The exact conservation of §1 and the nonnegative expansion (3) provide a restriction on further attempts. In these limits every nonzero frequency of the congruence sums contributes $`o(1)`$ in total, even before the two signs of the dyadic difference are combined. Thus a computation confined to those frequencies cannot produce the missing constant. The term at zero frequency, after weighting by the torsor counts, still requires the absolute dyadic discrepancy. The proof above evaluates it by the analytic coefficient. It does not prove that the limit in (2) equals $`\pi/(280\sqrt{17})`$.

The companion script checks the sum-of-squares identity in finite congruence classes of the curve, and checks the character count, the Gaussian factors and the two torsion cases in (3) on finite-index lattice examples. The latter uses numerical Poisson comparisons, with no inference about the growing-modulus limit from finite data.

The companion calculation is in [`incidence-character-pencil-modular-transfer-check.py`](../checks/incidence-character-pencil-modular-transfer-check.py).
