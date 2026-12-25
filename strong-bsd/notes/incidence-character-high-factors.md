# Prime factors above a moving threshold in ternary cubic values

Let $`F`$ be the global minimal plane cubic of $`E/\mathbb Q`$ in [`incidence-character-lines.md`](incidence-character-lines.md), called the lines note. Write $`r\ge1`$ for the rational rank, $`d_E`$ for the torsion order, $`R_E`$ for the regulator in the canonical logarithmic $`x`$-height $`H`$ and
```math
A_E=\frac{d_E^2}{6r!R_E}
                               \left(\frac{2\pi}{\sqrt3}\right)^r .
```
Assume Dedekind RH in degrees at most three, including the Riemann zeta function. We use the standard prime ideal theorem under that hypothesis, the cubic line results of [`incidence-character-single-prime.md`](incidence-character-single-prime.md), called the prime note, and the elementary small-value argument of [`incidence-character-divisibility.md`](incidence-character-divisibility.md), called the divisor note. No elliptic RH or leading formula enters the calculation.

This note counts logarithms of factors remaining after removal of a least common multiple. It gives a secondary asymptotic and an exact expression for the lower-order terms with a power-saving error. Prime squares and cubes are necessary for the multiplicities. In rank two we give the first two coefficients after smooth averaging and separate the contribution of individual rational points from that of split lines.

## 1. The statistic

Choose a real radial Schwartz function $`\varphi`$ on $`\mathbb R^3`$ of integral one. Write $`\Phi(\xi)=f(\|\xi\|)`$ for its Fourier transform with exponential $`e(-x\cdot\xi)`$, $`e(a)=\exp(2\pi i a)`$. For $`f^*(s)=\int_0^\infty f(x)x^s\,dx/x`$ impose
```math
f^*(1)=(f^*)'(1)=f^*(2)=0.                 \tag{1}
```
These are signed tests. For example, take a smooth radial $`f_0`$ of compact support equal to one near zero and apply $`(1-D)^2(1-D/2)`$, $`D=-x\partial_x`$, to obtain $`f`$.

Let $`V>1`$, $`P=V^{1+\delta}`$, and put
```math
\begin{split}
  L_P&=\operatorname{lcm}(1,\ldots,\lfloor P\rfloor),\\
  \gamma_q&=q^{-3}\#\{v\bmod q:q\mid F(v)\},\\
  B(V,P)&=\sum_{\substack{v\in\mathbb Z^3\\ F(v)\ne0}}
       \varphi(v/V)\log\frac{|F(v)|}{\gcd(|F(v)|,L_P)},\\
  B_0(V,P)&=V^3\left(3\log V+\int_{\mathbb R^3}\varphi(x)\log|F(x)|\,dx
                       -\sum_{p^k\le P}\gamma_{p^k}\log p\right).
 \end{split}
```
Thus a prime of exponent $`j`$ in the cubic value contributes $`(j-\lfloor\log P/\log p\rfloor)_+\log p`$. All bad primes are included. The logarithmic singularity in $`B_0`$ is integrable. The sums with Schwartz tests can be truncated at $`\|v\|\le V^{1+\epsilon}`$ with error decreasing faster than every power for any fixed $`\epsilon>0`$.

For $`0<\delta<1/6`$,
```math
\boxed{\displaystyle
       \frac{P}{V^3}\big(B(V,P)-B_0(V,P)\big)
           =A_E(\delta\log V)^r+O_{E,f,\delta}((\log V)^{r-1/2}).} \tag{2}
```
For the additional choice of $`f`$ in §5 this holds for $`0<\delta<1/5`$. In particular for rank two the normalized quadratic coefficient is $`\pi^2 d_E^2/(9R_E)`$. This is an arithmetic evaluation of a term in the factor statistic. Inferring an elliptic leading formula still requires a second evaluation.

## 2. The full tail including all lower terms

Use primitive representatives $`U`$ up to sign of rational points on the projective cubic. Write $`\Lambda_U=\{m\in\mathbb Z^3:m\cdot U=0\}`$. Use primitive $`m`$ up to sign to label rational lines. A line is split if all its intersection points are rational, including repeats. Put $`u(m)=1/\prod_i\mu_i!`$ for the multiplicities of a split line. Set
```math
\begin{split}
 D(M)={}&
 \sum_{U\in E(\mathbb Q)}\sum_{n\in\Lambda_U\setminus\{0\}}\Phi(n/M)
          -\sum_{\text{split }m}u(m)\sum_{j\ne0}\Phi(jm/M),\\
 G(L)={}&\int_0^\infty e^{-x}D(e^{L+x})\,dx .
 \end{split}
```
Here $`D(M)`$ differs from (6) of the prime note by the factorial weights. The more precise assertion is, for some $`\eta>0`$ in each stated range,
```math
\boxed{\displaystyle
          \frac{P}{V^3}\big(B(V,P)-B_0(V,P)\big)
               =G(\log(P/V))+O_{E,f,\delta}(V^{-\eta}).}           \tag{3}
```
Fixed denominators in the model and the higher prime powers leave no additional undetermined terms of logarithmic size.

The lattice of (8) in the prime note has both successive minima comparable to $`\sqrt{\|U\|}`$. In particular, by (1) and the estimates (9)–(11) there, at $`M\ge2`$
```math
D(M)=A_E(\log M)^r+O_{E,f}((\log M)^{r-1/2}).
```
Indeed the plane and line integrals of the radial test are zero, and the number of tangents or flexes of coefficient norm at most $`M`$ is $`O_E((1+\log M)^{r/2})`$. In changing their weights, the sums of nonzero multiples are bounded by Poisson summation using $`f^*(1)=0`$. The same estimates work for Schwartz tests by rapid decay. Thus (2) follows from (3).

Another consequence of (1) is the exact cancellation
```math
\int_0^\infty D(M)\,\frac{dM}{M^2}=0.        \tag{4}
```
For small $`M`$ the sums are rapidly decreasing. For $`\Re s>2`$ the integral with $`M^{-s}\,dM/M`$ instead is
```math
f^*(s)\left(
  \sum_U\sum_{0\ne n\in\Lambda_U}\|n\|^{-s}
                    -2\zeta(s)\sum_{\text{split }m}u(m)\|m\|^{-s}
                  \right).
```
The second sum over lines is holomorphic for $`\Re s>0`$. For the first, rescale each plane lattice by $`\|U\|^{-1/2}`$. These area-one lattices have bases in a common compact set up to orthogonal motions, by the minima bound. Their Epstein zeta functions have a simple pole at 2 and are bounded uniformly on compact subsets of $`\Re s>0`$ away from 2, by the usual Gaussian integral split at one with Poisson summation and uniformly bounded dual Gaussian tails. The factors $`\|U\|^{-s/2}`$ are locally absolutely summable on this half-plane. Therefore continuation to $`s=1`$ and the double zero of $`f^*`$ there prove (4). An ordinary zero alone could leave a nonzero term from $`\zeta(s)`$.

## 3. The archimedean term and the exact prime-power decomposition

We use
```math
\sum_{v:\,F(v)\ne0}\varphi(v/V)\log|F(v)|
   =V^3\left(3\log V+\int\varphi(x)\log|F(x)|\,dx\right)
                    +O_\epsilon(V^{5/3+\epsilon}).                \tag{5}
```
Here are details of the error. On dyadic shells of radius $`L\ge2`$ use smooth partitions scaled to a fixed annulus, keeping Schwartz decay in $`L/V`$. Away from the cone ordinary smooth Poisson summation suffices. Near the cone, in the charts of (10) of the divisor note write the logarithm as a smooth scaled term plus $`\log|(b-zg(a/z))/L|`$, for $`|z|\asymp L`$ and an analytic graph $`g`$. The integer coordinates are $`a,b,z`$, possibly permuted. All zeros of $`g''`$ on the chosen compact intervals are simple by degree three. The contribution of omitted zeros to any bounded scaled term of size $`O(\log L)`$ is $`O_E(L(1+\log L)^{1+r/2})`$ by the point count, even by summing $`O(L)`$ possible multiples for each primitive point. Away from zero the distance $`|b-zg(a/z)|`$ is $`\gg_E L^{-2}`$ on the integer grid, since the cubic is a nonzero integer. Thus truncate the log below distance $`c_E L^{-3}`$ and delete the grid zeros separately at logarithmic cost. The integral error from this truncation is $`O_E(L^{-1})`$.

Express the truncated log by integrating the intervals $`|b-zg(a/z)|\le h`$ in $`dh/h`$ from $`c_E L^{-3}`$ to $`O_E(L)`$, plus a smooth term. For each fixed $`z,h`$ the difference between the sum in $`b`$ and its integral, summed over integer $`a`$, is $`O_E(L^{2/3}\log L)`$ for a smooth scaled weight, with constants controlled by fixed derivative bounds. Indeed the one-dimensional summation formula gives endpoint sawtooth terms and an integral of the sawtooth against the $`b`$-derivative of the weight. For either endpoint, and at any intermediate shift, the sawtooth argument is $`zg(a/z)+\theta`$, $`\theta`$ constant in $`a`$. The discrepancy for this phase on every subinterval is $`O_E(L^{2/3}\log L)`$ uniformly in the shift. To recall the proof, discard $`O(L^{2/3})`$ terms at the zeros of $`g''`$. On intervals of length $`O(\tau L)`$ where $`|g''|\asymp\tau\ge L^{-1/3}`$ the second derivative bound at frequency $`j`$ is
```math
O_E(\tau L\sqrt{j\tau/L}+\sqrt{L/(j\tau)}).
```
Sum with weights $`1/j`$ up to $`L^{1/3}`$ in Erdős–Turán, then over dyadic $`\tau`$. This also bounds the sums of the centered sawtooth including either endpoint convention. Apply partial summation for the scaled weights, whose variations in $`a`$ are bounded. In the derivative integral the derivative and its variation are $`O(1/L)`$, over length $`O(L)`$. This proves the difference bound. After integration in $`b`$, the remaining scaled weight in $`a,z`$ is smooth by translating $`b`$ by the graph. Smooth summation therefore costs a rapid error. Summing over $`z`$, integrating over $`h`$, and summing shells proves (5).

Define, for $`q=p^k,\ k\ge1`$,
```math
C_q(n)=q^{-1}\sum_{\substack{X\bmod q\\F(X)=0\bmod q}}e(n\cdot X/q).
```
Poisson summation gives the exact discrepancy
```math
\sum_{v\in\mathbb Z^3}\varphi(v/V)\mathbf1_{q\mid F(v)}-V^3\gamma_q
       =\frac{V^3}{q^2}\sum_{n\ne0} C_q(n)\Phi(Vn/q).              \tag{6}
```
The zero frequency has been taken only once. On the rational cone the weighted sum of $`\varphi(v/V)`$ is $`O_{E,f}((1+\log V)^{r/2})`$, including the origin. In fact $`\int_\mathbb R\varphi(t\theta)\,dt=\int_{\theta^\perp}\Phi=2\pi f^*(2)=0`$, and summing over the multiples of each primitive point costs $`O(1)`$ for $`\|U\|\le V`$ and decreases rapidly in $`\|U\|/V`$ for larger points. Thus deleting the cone from the left hand prime-power count costs $`O(P(1+\log V)^{1+r/2})`$ after summation. The factor logarithm in the target statistic satisfies
```math
\log\frac{|F(v)|}{\gcd(|F(v)|,L_P)}
             =\log|F(v)|-\sum_{\substack{p^k\le P\\p^k\mid F(v)}}\log p
                                 \qquad(F(v)\ne0).
```
It remains to prove the transfer
```math
\sum_{q=p^k\le P}\frac{\log p}{q^2}\sum_{n\ne0}C_q(n)\Phi(Vn/q)
       =\int_0^P D(x/V)\frac{dx}{x^2}
                           +O(P^{-1}V^{-\eta}).                    \tag{7}
```
Indeed use (4) to replace that integral by the negative of its complementary tail. Substitution $`x=P e^t`$ and (5)–(6) then give (3), with a positive sign on $`G`$.

## 4. Proof of the transfer

We bound the errors in (7) after multiplying by $`V^3`$, so the target saving is relative to $`V^3/P`$. Work in dyadic blocks $`X\le q<2X`$, with any truncation at $`P`$. Put $`Y=X/V`$. In the estimates below powers of $`\log(2V)`$ are absorbed by $`V^\epsilon`$. A Schwartz weight or its first scaled derivative can be bounded by $`O_N((1+\|n\|/Y)^{-N})`$ with $`N`$ arbitrarily large. Consequently for $`Y\ge1`$ the weighted sum of $`\|n\|^\lambda`$, $`\lambda\ge0`$, over nonzero vectors is $`O(Y^{3+\lambda})`$. Over repeated line directions and all their nonzero multiples it is $`O(Y^{1+\lambda}(1+\log(2Y))^{r/2+1})`$ by the tangent count, or by summing over the multiples first. For $`Y<1`$ one may use arbitrary positive powers of $`Y`$.

**First powers.** For $`p\nmid n`$ at good primes we have $`C_p(n)=H_p(n)-1+a_p/p`$, with $`H_p(n)`$ the number of distinct rational roots modulo $`p`$ of the section. For $`p\mid n`$ the bound is $`O_E(p)`$. Uniformly for $`x`$ in a block,
```math
\sum_{X\le p\le x} C_p(n)\log p
   =(x-X)\big(H_{\mathbb Q}(n)-\mathbf1_{n\ {\rm split}}\big)
        +O_{E,\epsilon}\big((X^{1/2}+\|n\|)(2X\|n\|)^\epsilon\big).
                                                                    \tag{8}
```
For the sharp cutoff use the prime ideal theorem under Dedekind RH in degrees at most three, with error $`O(\sqrt X\log^2(2X|\Delta_K|))`$ for the log-weighted degree-one count. As in §2 of the prime note the logarithm of the field discriminant and the total log of the exceptional primes are $`O_E(\log(2+\|n\|))`$. The correct coefficient is the number of Galois orbits minus one, since the degree is three. The additional term for primes dividing every entry of $`n`$ is $`O(\|n\|\log(2+\|n\|))`$. The bad primes change the error by a bounded amount. Hasse suffices for the trace term. Partial summation in (8) gives the first integral in (7), so far with weight one for every split line. The error for $`Y\ge1`$ after multiplication by $`V^3`$ is
```math
\ll_\epsilon V^\epsilon
                 \frac{V^3}{X^2}(X^{1/2}Y^3+Y^4).
```

**Local bounds for higher powers.** Write $`n=g m`$, $`m`$ primitive, $`h=v_p(g)`$. At good primes with $`h=0`$ and $`k\ge2`$, the exact formula is
```math
C_{p^k}(n)=H_k(m)-H_{k-1}(m),              \tag{9}
```
where $`H_b(m)`$ counts projective roots of the binary cubic modulo $`p^b`$. Indeed this is $`p^k A_{k,0}`$ in (8) of the lines note. It vanishes if the restricted form has simple reduction. For all primes, including bad primes and those dividing the content, we have
```math
|C_{p^k}(n)|\ll_E (1+k)
     \begin{cases}
      \|n\|^3 & \text{distinct roots in characteristic zero},\\
      (p^k)^{2/3}\|n\|^{1/2}&\text{any line}.
     \end{cases}                                                   \tag{10}
```
For the first use $`H_b(m)\ll_E\|m\|^3`$. This follows from the closest-root argument in (6) of the finite note [`incidence-character-lines-finite.md`](incidence-character-lines-finite.md), using just the bound on the discriminant of the cubic in a saturated basis. In the notation of (8) of the lines note, $`p^k B_{k,h}\ll p^{2h}\|m\|^3`$ by the trivial number of projective lifts from level $`k-h`$, also for $`h\ge k`$ by counting the full projective plane. The shifted term $`p^{k-1}B_{k,h+1}`$ needs care at varying good primes. At good primes, when $`h+1<k`$, smooth lifting gives $`p^h H_{k-h-1}`$ exactly. For $`h+1\ge k`$ it is $`O(p^{k-1})`$. At bad primes the extra factor $`p`$ is bounded in terms of $`E`$. Each recursive step shifts $`k,h`$ to $`k-3,h-2`$ at cost $`p^3`$. Thus $`p^{2h}\|m\|^3`$ suffices, including the initial cases in the recurrence, and is at most $`\|n\|^3`$. For the second estimate use $`B_{k,h}\ll_E p^{-(k-h)/3}`$ when $`h<k`$, by (9)–(10) of the lines note. The primitive terms are bounded by $`O_E(p^{2k/3+h/3})`$ after multiplication by $`p^k`$, including $`h\ge k`$ by boundedness of the projective density. Each step of recursion gains at most $`p^{1/3}`$ relative to this bound, and there are at most $`h/2`$ steps. This gives the second line of (10).

For distinct roots, nonzero terms at $`k\ge2`$ can occur only above the primes of the content, the bad primes and those dividing the discriminant. Their total log is $`O_E(\log(2+\|n\|))`$. Hence the error from such terms at $`Y\ge1`$ costs $`O_\epsilon(V^\epsilon V^3Y^6/X^2)`$. For repeated roots remove the primes of the content, the bad primes and primes of collision of the distinct roots as in (8). Their contribution is
```math
\ll_\epsilon V^\epsilon
                         \frac{V^3}{X^2} X^{2/3}Y^{3/2}.
```

**The repeated-root terms.** Elsewhere each rational root of multiplicity $`a`$ contributes $`p^{k-\lceil k/a\rceil}`$ to $`H_k`$. For $`k=2`$, (9) gives $`p-1`$ for each tangent or flex. For $`k=3`$ it gives $`p^2-p`$ for a flex and zero for a tangent of contact two. The corresponding prime sums with weights $`\log p`$ up to $`x^{1/k}`$ have main terms $`x/k`$ with error $`O_\epsilon(x^{1-1/(2k)+\epsilon})`$, by the ordinary prime number theorem under RH and partial summation. Adding back missing primes in these model sums costs at most the bound already given for exceptional repeated terms, since their model weights are $`O(X^{2/3})`$. The adjustments to the coefficient minus one of a split line in (8) are therefore $`1/2`$ at contact two and $`1/2+1/3`$ at contact three. These give $`-1/2`$ and $`-1/6`$ as required by $`u(m)`$. This accounts for the lower-order multiplicity weights in (7).

For $`k\ge4`$ the absolute bound in the model is $`O(p^{\lfloor 2k/3\rfloor})`$, so the block sum over prime powers is $`O_\epsilon(X^{5/6+\epsilon})`$ per repeated frequency since $`(1+\lfloor2k/3\rfloor)/k\le5/6`$. Thus the repeated-root errors now cost
```math
\ll_\epsilon V^\epsilon
                     \frac{V^3}{X^2} X^{5/6}Y                        \tag{11}
```
for $`X\ge V`$. For smaller blocks use the arbitrary powers of $`Y`$ noted above. In total the estimates give an error bounded, after multiplication by $`V^3`$, by
```math
\ll_\epsilon V^\epsilon\left(
        P^{3/2}+P^2/V+P^4/V^3+V^{3/2}P^{1/6}+V^{11/6}\right).
```
The last power comes from $`X`$ of order $`V`$ in (11). This proves (7) for $`\delta<1/6`$. Every term except the last allows $`0<\delta<1/5`$.

## 5. Extending to $`\delta<1/5`$

The cost $`V^{11/6}`$ in (11) is associated with rational flexes, which include the point at infinity. At contact two the contributing higher powers are even, with coefficient $`p^j-p^{j-1}`$ for $`k=2j`$, giving error $`O_\epsilon(X^{3/4+\epsilon})`$ per direction including the square estimate. For contact three the terms with $`k\ge2`$ and $`3\nmid k`$ are zero at $`k\equiv1\bmod3`$ and $`p^{2j-1}-p^{2j-2}`$ at $`k=3j-1`$. Their contribution after the square main term costs $`O_\epsilon(X^{4/5+\epsilon})`$. Replacing the coefficient $`p^{2j}-p^{2j-1}`$ by $`p^{2j}`$ at $`k=3j`$ costs only $`O_\epsilon(X^{2/3+\epsilon})`$. Hence, apart from these last main weights, (11) improves to a total $`O_\epsilon(V^{9/5+\epsilon})`$. Exceptional primes have already been treated.

For a test with the longer range choose
```math
f^*(s)=(1-s)^2(1-s/2)(1-3s/4)
                \frac{\zeta(3s-3)}{\zeta(-3)} f_0^*(s)             \tag{12}
```
with $`f_0`$ as in §1. This indeed defines an allowed $`f`$. The pole at $`4/3`$ cancels, the only remaining pole is the simple one at zero with residue one and all fixed vertical strips have rapid decay away from these points. Inverse Mellin transformation therefore gives a smooth rapidly decreasing profile, equal to $`1+O_A(x^A)`$ at zero for all $`A>0`$, with the corresponding differentiable estimates. The Euclidean radial extension is smooth and Schwartz. The apparent zero at $`s=1`$ in (12) still has order at least two.

For a nonzero integral multiple $`n`$ of a flex line, put $`a=V\|n\|`$. Over all $`k=3j`$ the remaining model sum, before multiplication by $`V^3`$, is
```math
\sum_{l\le P^{1/3}}\frac{\Lambda(l)}{l^4} f(a/l^3)
```
with $`\Lambda`$ the von Mangoldt function. Its comparison integral is $`\int_0^{P^{1/3}} x^{-4} f(a/x^3)\,dx`$, exactly the $`1/3`$ main term used in (7). On extending both to infinity, that integral is zero by $`f^*(1)=0`$, and the sum is
```math
\frac1{2\pi i}\int_{\Re s=1/2}
            f^*(s)a^{-s}\frac{-\zeta'(4-3s)}{\zeta(4-3s)}\,ds
                                \ll a^{-5/4}.                     \tag{13}
```
Move to $`5/4`$. The pole at one is canceled by (1), and all the nontrivial zeta zeros are canceled by the factor $`\zeta(3s-3)`$ via the functional equation. More explicitly, writing $`\zeta(w)=\mathfrak c(w)\zeta(1-w)`$, the product of $`\zeta(1-w)`$ and $`-\zeta'(w)/\zeta(w)`$ equals $`\zeta'(1-w)-(\mathfrak c'/\mathfrak c)(w)\zeta(1-w)`$. This has polynomial growth on the shift at large imaginary part by the gamma bounds. No trivial zeros are crossed. Since there are only finitely many flex lines up to multiples, (13) costs $`O_E(V^{7/4})`$ after summing over those multiples and multiplying by $`V^3`$.

For the excess tail in (13), partial summation on $`L\le l\le2L,\ L\ge P^{1/3}`$, with any partial first block, gives error
```math
O_{\epsilon,N}(L^{-7/2+\epsilon}(1+a/L^3)^{-N})
```
against the integral by RH for the ordinary zeta function. Summing over multiples costs an additional $`O_E(L^3/V)`$. The result after summing blocks and multiplying by $`V^3`$ is $`O_\epsilon(V^2 P^{-1/6+\epsilon})`$. Both new bounds give a power saving relative to $`V^3/P`$ when $`\delta<1/5`$. This proves the extension without silently dropping a prime-power fluctuation.

## 6. The linear term in rank two

For the remainder suppose $`r=2`$. Put
```math
\begin{split}
     W(t)&=-\sum_{j\ne0} f(|j|e^{-t}),\\
     \kappa&=\int_{\mathbb R}
               \big(W(t)-\mathbf1_{t\ge0}\big)\,dt,\\
     \overline W(t)&=\int_0^\infty e^{-x}W(t+x)\,dx .
 \end{split}
```
The function $`W`$ tends to one at $`+\infty`$ and zero at $`-\infty`$, with rapid errors in $`e^{|t|}`$ by (1) and Poisson summation. Thus $`\overline W-\mathbf1_{t\ge0}`$ is integrable with all polynomial moments and integral $`\kappa+1`$. The $`1`$ comes from translating the step by a variable of mean one. Equivalently $`\kappa`$ is the constant coefficient in the Laurent expansion at zero of $`-2\zeta(s) f^*(s)`$, by bilateral transformation of $`W`$.

For an ordered pair of rational points $`P_1,P_2`$, let $`P_3=-P_1-P_2`$ and $`m`$ their primitive line, taking the tangent where appropriate. Define
```math
H_*=\tfrac12\sum_{i=1}^3 H(P_i),\qquad
                \mathcal E(P_1,P_2)=\log\|m\|-H_* .
```
We explain the bounded continuous extension of $`\mathcal E`$ to the square of the compact closure $`\mathcal K`$ of $`E(\mathbb Q)`$ in $`E(\mathbb R)\times\prod_{p\ {\rm bad}} E(\mathbb Q_p)`$. Let $`\overline{\mathcal E}`$ denote its Haar probability mean there.

First, for the primitive representative $`P`$ of a point, $`\log\|P\|-\tfrac32 H(P)`$ extends continuously to $`\mathcal K`$. Indeed for $`P=(a/b^2,c'/b^3)`$ in affine coordinates with the usual reduced denominator convention, its difference from $`\tfrac32 h_x(P)`$ in place of the canonical height is
```math
\frac12\log(1+x^2+y^2)-\frac32\log\max(1,|x|).
```
This extends with value zero at infinity. For the difference $`h_x-H`$ telescope duplication. The correction $`4h_x(P)-h_x(2P)`$ is a sum of continuous functions at the real and bad places, using the homogeneous duplication forms on local unit representatives. They have no common projective zero and the local term vanishes at good primes. The resulting series with weights $`4^{-j-1}`$ on $`2^jP`$ converges uniformly. This proves the assertion, including at torsion.

Next, in the plane $`m^\perp`$ the restriction of $`F`$ is exactly $`\pm\prod l_i`$, $`v\times P_i=l_i(v)m`$, by §5 of the prime note. In real orthonormal plane coordinates $`l_i`$ has norm $`\|P_i\|/\|m\|`$. The log of the ratio of the maximum of the absolute product of the **unit** linear forms on the unit circle to the maximum of $`|F|`$ on that circle is therefore
```math
3\log\|m\|-\sum_i\log\|P_i\|.
```
Both maxima are strictly positive and continuous in the real triple, including collisions, by continuity of the chord and tangent map. Dividing by three and adding a third of the three individual height corrections proves the required extension. This argument accounts for the integral normalization of each line.

Let $`\psi`$ be a smooth probability density supported in $`(1,2)`$, $`\psi_j=\int u^j\psi(u)\,du`$. Set $`V_u=\exp(Lu/\delta),\ P_u=V_u^{1+\delta}`$. Then
```math
\boxed{\begin{aligned}
 &\int\psi(u)\frac{P_u}{V_u^3}
                     \big(B(V_u,P_u)-B_0(V_u,P_u)\big)\,du\\
 &\quad=A_E\psi_2 L^2+
      \left[2 A_E(1+\kappa-\overline{\mathcal E})-4\sqrt{A_E}\right]
                        \psi_1 L+o_E(L).
 \end{aligned}}                                                    \tag{14}
```
Here $`\psi,f,\delta`$ are fixed. The measure in $`\overline{\mathcal E}`$ is Haar probability on the closure of the actual rational group.

For the first sum in $`D(e^t)`$, the plane Poisson estimate of the prime note with zero plane integral shows that each point $`U`$ with $`\tfrac12\log\|U\|\le t`$ contributes minus one, up to error rapidly decreasing in $`\exp(t)/\sqrt{\|U\|}`$. Beyond that threshold use the rapid direct bound. The number in any unit height shell is $`O_E((1+t)^{1/2})`$ by ordinary lattice counting, since $`\tfrac12\log\|U\|=\tfrac34 H(U)+O_E(1)`$. Consequently the first sum equals
```math
-\frac{4\pi d_E}{3\sqrt{R_E}}t+O_E((1+t)^{1/2})
                         =-4\sqrt{A_E}\,t+O_E((1+t)^{1/2}).
```
The exponential tail average in (3) preserves this linear term.

The remaining part of $`G(t)`$ is precisely
$`\frac16\sum_{P_1,P_2}\overline W(t-H_*-\mathcal E(P_1,P_2))`$, because of the factorial weights proved in §4. With $`\Lambda(v)=\int_v^\infty\psi(u)\,du`$, the integral at $`t=Lu`$ of each summand against $`\psi`$ equals
```math
\Lambda(H_*/L)+\frac{1+\kappa-\mathcal E(P_1,P_2)}{L}\psi(H_*/L)
                                      +O(L^{-2}).                  \tag{15}
```
This follows by subtracting the step at $`Lu=H_*`$, translating by the bounded $`\mathcal E`$, and using the first absolute moment of the difference. Only $`H_*\le3L`$ requires this error. The other terms have an exponentially decaying tail since $`\overline W(t)\ll e^t`$ for negative $`t`$. There are $`O_E(L^2)`$ relevant pairs.

For the first term of (15), Poisson summation on the four-dimensional pair lattice has rapid error since the normalized test is smooth and compactly supported. The volume below $`H_*=x`$, including torsion, divided by six and by the lattice covolume, is $`A_E x^2`$ by (10) of the prime note. For the second term the same leading volume applies with $`\mathcal E`$ replaced by its Haar mean. To justify this, approximate a continuous function on $`\mathcal K^2`$ uniformly by a finite sum of characters. The image of the rational pair group is dense. For any nontrivial character, summing over torsion kills it if the restriction is nontrivial there. Otherwise the dual lattice is shifted by a fixed nonintegral frequency and Poisson summation gives rapid decay relative to the volume. Uniform approximation now proves the claimed mean with an $`o(1)`$ relative-to-volume error. Thus the first term gives $`A_E L^2\psi_2`$, and the second gives $`2 A_E(1+\kappa-\overline{\mathcal E})L\psi_1+o(L)`$. This establishes (14).

Formula (3) retains any remaining fluctuations. No unaveraged linear coefficient or averaged constant is claimed here. In particular the coefficient involving the compact real and bad-place group is separate from the rational-point correction $`-4\sqrt{A_E}`$. Neither is an independent evaluation of the absolute elliptic leading term.

The companion [`incidence-character-high-factors-check.py`](../checks/incidence-character-high-factors-check.py) checks 16,492 exact least-common-multiple identities and 25 Fourier evaluations of the prime-power differences on $`Y^2=X(X-10)(X-17)`$, including a tangent and a flex at several depths at two and three. It checks the multiplicity arithmetic, the exponent inequalities at 297 higher powers and the threshold exponents at 199 rational samples. These are finite checks and do not certify the analytic hypotheses or an absolute leading formula.
