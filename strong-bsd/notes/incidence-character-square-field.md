# The point lattice and the two-primary groups in the square mean

Use the positive squarefree twists, hypotheses, field $`K_d`$, and counts $`I_X,J_X`$ of [`incidence-character-square-mean.md`](incidence-character-square-mean.md), called the square mean note. Give each selected $`d`$ probability proportional to its summand of $`I_X`$. Equation (15) there shows that the summands of $`J_X`$ define **exactly the same probability**. Write $`\Pr_*`$ for it and $`v=\log T=\log\log X`$.

Every selected field has $`A(K_d)=A(\mathbb Q)`$. Let
```math
P_d=\operatorname{Sha}(A_d/\mathbb Q)[2^\infty],\qquad
     L_d=\operatorname{Sha}(A/K_d)[2^\infty].
```
In this note $`L_d`$ denotes a finite group. Use the rational computation $`\operatorname{Sha}(A/\mathbb Q)[2]=0`$ in [`cassels-full-two.md`](cassels-full-two.md) §5. Then for a constant $`c_\alpha>0`$,
```math
\boxed{\displaystyle
     2 L_d\simeq P_d,\qquad \dim_{\mathbb F_2} L_d[2]=2\omega(d)-6
          \quad\text{with probability }1-O(T^{-c_\alpha}).}       \tag{1}
```
In particular each elementary divisor of $`P_d`$ gains one in its exponent and the remaining factors of $`L_d`$ have order two. Moreover
```math
\boxed{\displaystyle
           \frac{\dim_{\mathbb F_2} L_d[2]-(2v-6)}{2\sqrt v}
                         \ \Longrightarrow\ \mathcal N(0,1).}      \tag{2}
```
This distribution result concerns the **weighted** arithmetic count. It makes no such assertion for the uniform distribution on these fields.

## 1. Divisibility under the weighted probability

Write $`Y=T^\alpha`$ as in the square mean note. We prove two estimates on the entire vector of bits $`\mathbf1_{p\mid d}`$ for $`Y<p\le e^L`$. Its law under $`\Pr_*`$ differs in total variation from independent Bernoulli probabilities $`1/p`$ by
```math
\begin{array}{ll}
     o(1), & L=T\exp(-v^{1/4}),\\
     O(T^{-c_\alpha}), & L=T^\beta/v^2,\quad
                              \beta=\max(\alpha,1/2).
  \end{array}                                                       \tag{3}
```
The constants may depend on the fixed data and $`\alpha`$. We give details because only fixed finite tests would not suffice.

First replace the integer weights by weights proportional to $`\Phi(d/X)F_Y L(A_d,1)^2`$. As in the proof of (3) of the square mean note, rounding costs $`O(T^{-1}(\log Y)^{5/2})`$ in total variation. In the two cases of (3), respectively, take
```math
H=T\exp(-v^{1/4}/2),\qquad H=C_1 T^\beta ,
             \qquad U=Xe^{-H}.
```
The second choice uses $`C_1`$ a sufficiently large fixed constant. We may next use $`A_U(d)^2`$ in place of $`L(A_d,1)^2`$, at cost $`O(v^C(H/T)^{1/4})`$ in total variation by (7)–(9) and (2) there. The same proof of those estimates holds for $`CY\le H=o(T)`$, since the only changes are the difference kernel and its integral. The total mass under the shortened square is still asymptotic to $`8 c_S X T\theta^5 C_A^2`$.

Let $`\mathcal P=\{p:Y<p\le e^L\}`$ and let $`D`$ be the random subset of these primes dividing $`d`$. For any $`|f|\le1`$ on the subsets of $`\mathcal P`$, the truncated inclusion-exclusion polynomial is
```math
U_f(D)=\sum_{\substack{J\subseteq D\\ |J|\le k}}
                   c_J,\quad
     c_J=\sum_{I\subseteq J}(-1)^{|J|-|I|} f(I),\qquad
                        k=\lceil C_2 v\rceil .
```
Thus $`|c_J|\le2^{|J|}`$. It agrees with $`f(D)`$ when $`|D|\le k`$, and in general
```math
|f(D)-U_f(D)|\le 2\cdot3^{k+1}\binom{|D|}{k+1}.           \tag{4}
```
For $`|D|>k`$ use $`\binom{|D|}j\le\binom{|D|}{k+1}\binom{k+1}j`$ for $`j\le k`$.

For each monomial $`\mathbf1_{J\subseteq D}`$, $`|J|\le k+1`$, apply §5 of the square mean note. Its additional progression modulus divides $`\prod_{p\in J}p\le\exp((k+1)L)`$, and the test is invariant under unit squares. Including the sums over all these monomials and the factors in (4), the exponential cost $`e^{CY}`$ in that proof is now at most $`\exp(C(Y+(k+1)L))`$, since the total absolute coefficient cost is bounded by this quantity as well. Take the Möbius cutoff $`\exp(C_3(Y+(k+1)L))`$ with $`C_3`$ large. In the first case $`H/(Y+(k+1)L)\to\infty`$. In the second, $`C_1`$ can be taken sufficiently large since $`Y\le T^\beta`$ and $`(k+1)L=o(T^\beta)`$. Thus the aggregate absolute error before normalization is $`O(Xe^{-Y})`$. The estimates for dual discriminants in (19)–(22) of the mixed note remain applicable, since (8) there is uniform over all fundamental discriminants.

In the zero frequency (11) of the square mean note, the additional local factor for $`p\in J`$ is
```math
\pi_p(z_1,z_2)=\frac1{(p+1)D_{p,Y}(z_1,z_2)}
                              =\frac1p+O(p^{-2}) .
```
This follows because $`p>Y`$, and selecting $`p\mid d`$ sets both Euler factors to one. The bound is uniform on the two Mellin lines by the local mean expansion, and these primes are large. Thus inserting $`U_f`$ multiplies the integrand by its independent expectation for the **complex** Bernoulli probabilities $`\pi_p`$. The product of these local signed measures differs from the independent product with probabilities $`1/p`$ by total absolute mass $`O(1/Y)`$ by telescoping, since each local absolute mass is at most $`1+C/p^2`$.

To handle the truncation on either side use
```math
\sum_{|J|=k+1}\prod_{p\in J}|\pi_p|
                             \le\frac{(2v)^{k+1}}{(k+1)!}
```
for large $`X`$, by the prime harmonic sum. In the model this bound needs only a bounded extra factor for the absolute mass at the other primes. In the arithmetic sum use (4) and nonnegativity of the shortened square, evaluating the polynomial on the right of (4) by the same zero-frequency formula. Taking $`C_2`$ sufficiently large the error in either integrand after multiplication by $`2\cdot3^{k+1}`$ is at most $`T^{-3}`$. By §§6–7 of the square mean note the absolute integral there is $`O(T v^C)`$, while the actual mean is comparable with $`T\theta^5`$. Consequently the difference of the normalized expectations of $`f`$ is at most
```math
O\big(v^C(Y^{-1}+T^{-3}+(H/T)^{1/4})\big).
```
This proves (3), uniformly in $`f`$.

## 2. The primes outside the window

For the larger window in (3) we need the bound
```math
\#\{p\mid d:p\le Y\text{ or }p>e^L\}
                                    =o_{\Pr_*}(\sqrt v).          \tag{5}
```
We supply the upper-bound details since an unspecified power of $`\log Y`$ in the normalized expectation would not suffice.

Use first the full analytic weights before rounding. We claim that outside one common event of vanishing weighted probability, the normalized cost of $`p\mid d`$ is $`O(1/p)+O(X^{-1/3})`$ for every $`p\le X^{1/1000}`$ outside $`S`$. Apply the block proof of (7) of the square mean note at its two zero arguments, with the extra nonnegative factor $`\mathbf1_{p\mid d}=1-\xi(p)^2`$. The support budget there can leave room for the factor $`X^{1/1000}`$ by taking the cutoff constants sufficiently small. The common discarded event is the first block being bad for the original $`F_Y`$-centered sums. Its weighted cost remains negligible by the last paragraph of §3 there. On the other events the model fixes one coordinate at zero. In each witness moment the centering changes by $`O(1)`$ at most, absorbed by the same moment bound, and the Taylor comparison with the model exponential still holds by the block tail estimate with this bounded displacement.

At cutoff $`L'`$ in that proof we need the sharper model bound $`O(L'\theta^5)`$ before the additional restriction. For the unweighted model $`\nu^\circ`$ the exponential mean of twice the real prime polynomial including squares is $`O(L')`$, by the same calculation at zero. At the tested primes changing to $`F_Y`$ multiplies this bound by $`O(\prod_{p\le Y,\ p\notin S}U_p(x_p))=O(\theta^5)`$ using §§6–7 there. To check this comparison, in the local exponential the first two powers of the Euler logarithm at shift zero agree through degree two with the actual local factor $`\ell_p(0,\xi)^2`$ after exponentiation. The cubic errors are summable and changing the local law from $`\nu^\circ`$ to $`\nu`$ costs $`O(p^{-2})`$. The taper at $`L'`$ in the prime polynomial changes the log ratio by
```math
2\sum_{p\le Y,\ p\notin S} \frac{a_p x_p}p
          \left(p^{-1/L'}(1-\log p/L')-1\right)
                   +O\left(\sum_{p\le Y}\frac{\log p}{pL'}\right).
```
Here small fixed primes contribute bounded errors. This sum is bounded by (4) there, integrating the log-weighted estimate from 0 to $`1/L'`$. The cutoffs are at least a fixed positive power of $`T`$. This proves the comparison uniformly at every block cutoff. Conditioning the additional coordinate at zero costs at most $`C/p`$ after including its original mass, since $`f_p(0)\le1`$ and the corresponding local exponential mean is bounded below. The same estimate applies to the independent earlier blocks when an exceptional witness on a later block is used, because fixing the coordinate changes just one block. This proves the claim by the block argument and normalization by $`T\theta^5`$.

There are $`O(1)`$ prime factors above $`X^{1/1000}`$. Summing the claim over the other omitted primes costs
```math
O(1+\log\log Y+v-\log L)=O(v^{1/4}+\log v).
```
Markov's inequality and the negligible rounding change prove (5). The independent sum in (3) for this larger window has mean and variance $`v+o(\sqrt v)`$ by the same prime sums. It satisfies the central limit theorem by boundedness of the Bernoulli summands and divergence of the variance. Hence $`(\omega(d)-v)/\sqrt v`$ tends to the standard normal under $`\Pr_*`$.

## 3. The common two-Selmer classes and field orders

Identify the two-torsion modules of $`A,A_d`$, and let $`U(d)`$ be the intersection of their two-Selmer groups in this common cohomology. On the base the group is the rational Kummer image by the stated vanishing of two-primary Sha. In the coordinates $`x,x-10`$, the points
```math
(1,12),\quad (8,12),\quad(0,0),\quad(10,0)
```
give the pairs of square classes
```math
(1,-1),\quad(2,-2),\quad
                         (170,-10),\quad(10,-70).
```
They are independent by inspection in the square classes of $`-1,2,5,7,17`$; hence they form a basis by rank two and full rational two-torsion. These are also the points used in §4 of [`cassels-full-analytic.md`](cassels-full-analytic.md) with the two torsion points added.

At every $`p\mid d`$, the common local Kummer image is zero. Indeed the twist is ramified and the base has good reduction at this odd prime. A common class is a norm modulo doubles by the matching-halves calculation in [`cassels-same-twist.md`](cassels-same-twist.md). The norm reduces to doubling and the formal kernel is uniquely two-divisible. Thus any nonzero base class surviving in the intersection has a fixed nonsquare coordinate $`a`$ with $`(a/p)=1`$ for all $`p\mid d`$. The smaller window in (3) gives
```math
\Pr_*\big((a/p)=1\text{ for every }p\mid d\big)
      \le \prod_{\substack{Y<p\le e^L\\ (a/p)=-1}}(1-1/p)
                          +O(T^{-c_\alpha})
      \ll \sqrt{\frac{\log Y}{L}}+O(T^{-c_\alpha}).
```
Here we used the prime harmonic sum in fixed quadratic classes, following also from the nonvanishing of the fixed Dirichlet function at one and Chebyshev's bound for smoothing. A union bound over at most 15 classes gives $`\Pr_*(U(d)\ne0)=O(T^{-c_\alpha})`$ after possibly reducing the exponent.

For $`U(d)=0`$, apply the sum and trace isogenies $`f,g`$ of §§2–3 of the same-twist note. The source two-primary group of $`f`$ is $`P_d`$ since the rational base group is trivial at two, and the target is $`L_d`$. The Kummer description gives $`\ker f=0`$ since it is a quotient of $`U(d)`$. Adjunction and perfect finite Cassels–Tate pairings give $`\operatorname{im}g=(\ker f)^\perp=P_d`$. Hence $`2L_d=fgL_d=fP_d\simeq P_d`$. Equation (15) of the square mean note gives $`|L_d|/|P_d|=2^{2\omega(d)-6}`$, proving (1). The central limit theorem of §2 gives (2).

In this calculation the local obstruction uses the actual Kummer classes of the original rational lattice. Its disappearance from the intersection explains why that part of the weighted arithmetic does not determine the real covolume. The group law (1) and the normal law (2) leave the scalar comparison (16) of the square mean note open.

The companion [`incidence-character-square-field-check.py`](../checks/incidence-character-square-field-check.py) checks the 15 Kummer classes over all sign patterns, the inclusion-exclusion error bound, and the elementary-divisor implication for finite module examples.
