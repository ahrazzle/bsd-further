# An exact weighted recovery of the base leading coefficient from shifted twist values

Use the four-prime family $`\mathcal D(X)`$ of [`incidence-character-even.md`](incidence-character-even.md), with $`E:y^2=x(x-10)(x-17)`$. Keep the notation and the two polynomial estimates of [`incidence-character-even-moments.md`](incidence-character-even-moments.md) and [`incidence-character-even-inverse.md`](incidence-character-even-inverse.md). Call them the moments and inverse notes. Write
```math
T=\log X,\quad V=\log T,\quad L_D(z)=L(E_D,z),\quad
     C_E=L''(E,1)/2.
```
We assume RH for the twists in the family, the usual modular functional equations, the fixed-curve Rankin–Selberg input and the fixed-system prime tuple asymptotic of those notes. Neither the twist ranks nor any leading coefficient formula on the twists are needed for the shifted results. For (2) we also assume RH and analytic rank two for $`E`$.

For $`S=\{2,3,5,7,17\}`$, $`p\notin S`$, let $`a_p=p+1-\#E(\mathbb F_p)`$, $`m_p=-a_p/(p-3)`$ and $`\chi_D(p)=(D/p)`$. Let $`\nu`$ be the law of independent signs $`\xi(p)`$ of means $`m_p`$. For $`Y\ge2,\ \theta=(\log Y)^{-1/2}`$, use the nonnegative weight
```math
F_Y(\xi)=\prod_{\substack{p\le Y\\p\notin S}}
                  \left(1+p^{-\theta}\frac{\xi(p)-m_p}{1+m_p}\right).
                                                                    \tag{1}
```
Its expectation under $`\nu`$ is one. At $`p`$ the changed law is the mixture of $`\nu_p`$ and the point mass at $`+1`$ with respective probabilities $`1-p^{-\theta}`$ and $`p^{-\theta}`$. Indeed the factor at $`-1`$ is $`1-p^{-\theta}`$. The denominators are positive by Hasse.

## 1. Main result

Let $`s=s(X)>0`$ tend to zero with $`w=sT\to\infty`$, at any rate. Put
```math
b=k(3-k)/2,\qquad h=k(k+1)/2,\qquad d=k(k-1)/2 .
```
For every fixed real $`k`$, the uniform expectation on this family satisfies
```math
\boxed{\displaystyle
  \lim_{Y\to\infty}\lim_{X\to\infty}
     \frac{\mathbb E_X[F_Y(\chi_D)\,\mathbf1_{\mathcal H}
                             L_D(1+s)^k]}{s^b\,\theta^h}=C_E^k.}   \tag{2}
```
Here $`\mathcal H`$ is an event of probability tending to one, described below. **The indicator may be omitted** in any of the following cases.

* $`k\ge0`$.
* $`-c<k<0`$ for some absolute $`c>0`$ for this family.
* $`k<0`$ fixed and $`s\ge T^{-\epsilon_k}`$ for a sufficiently small fixed $`\epsilon_k>0`$.

In particular for $`k=-1`$, the iterated limit of
```math
s^2\,\mathbb E_X
              \left[\frac{F_Y(\chi_D)\,\mathbf1_{\mathcal H}}
                                      {L_D(1+s)}\right]             \tag{3}
```
is exactly $`1/C_E`$, with no $`\theta`$ factor. With the indicator omitted this gives the same lower bound for the iterated lower limit even at unrestricted $`w\to\infty`$. At $`k=1`$, $`\mathbb E_X[F_Y L_D(1+s)]/(s\theta)`$ recovers $`C_E`$. The limit in $`X`$ always takes the shift to zero **with $`Y`$ fixed**. The proof gives no uniformity for arbitrary growing sign tests.

For zeros $`1+i\gamma`$ of $`L_D`$, including central zeros with multiplicity, define
```math
\mathcal Z_D(v)=\sum_\gamma\frac{v}{v^2+\gamma^2},\qquad
       \mathcal H=\{\,\mathcal Z_D(v)\le 10T\quad(s\le v\le 1/4)\,\}.
                                                                    \tag{4}
```
This event controls the downward variation of the logarithm. The assertion about its probability alone would be insufficient for (2). The proof bounds its complement also with a normalized polynomial weight.

## 2. The fixed-test asymptotic and its Euler factors

Put
```math
\begin{split}
   \ell_p(v,\varepsilon)&=(1-\varepsilon a_p p^{-1-v}
                                          +p^{-1-2v})^{-1},\\
   M_{p,k}(v)&=\nu_p(\ell_p(v,\xi)^k),\\
   M_k(v)&=L_S(1+v)^k\prod_{p\notin S} M_{p,k}(v),
 \end{split}
```
where $`L_S`$ is the product of the base Euler factors in $`S`$. These factors are unchanged on the twists, since $`D`$ is a square at those primes by the progression of the even note. The last product converges absolutely for $`v>0`$. Write $`\nu_k`$ for the law with independent local probabilities proportional to $`\nu_p(\varepsilon)\ell_p(0,\varepsilon)^k`$. We will show, for each fixed bounded function $`F`$ of finitely many of the signs, that
```math
\mathbb E_X[F(\chi_D)\mathbf1_{\mathcal H} L_D(1+s)^k]
                      =M_k(s)\big(\nu_k(F)+o(1)\big),               \tag{5}
```
with the same options for removing the indicator. We first calculate the constant and then prove (5).

Let $`Z(z)=\zeta^S(z)`$, $`B(z)=B^S(z)`$ be the incomplete zeta and unitary symmetric-square products of §7 of the moments note. For $`p\notin S`$ denote their local factors by $`Z_p,B_p`$, with $`B_p`$ having unitary parameters $`\alpha_p^2/p,1,\beta_p^2/p`$ for the roots of $`t^2-a_pt+p`$. Define
```math
\begin{split}
       Q_{p,k}(v)&=
       [Z_p(1+v) B_p(1+v)]^{-k}Z_p(1+2v)^d B_p(1+2v)^h,\\
       Q_k(v)&=[Z(1+v)B(1+v)]^{-k}Z(1+2v)^d B(1+2v)^h .
 \end{split}
```
If $`x=p^{-v},\ \lambda=a_p/\sqrt p`$, the logarithms of $`M_{p,k}(v)`$ and $`Q_{p,k}(v)`$ both have expansion
```math
-k\lambda^2 x/p+(-k+h\lambda^2)x^2/p+O_k(p^{-3/2}).        \tag{6}
```
For $`M_{p,k}`$ use $`m_p=-a_p/(p-3)`$ in the linear term. For $`Q_{p,k}`$ use the parameter sum $`\lambda^2-1`$ of $`B_p`$. Thus
```math
H_k=\prod_{p\notin S} M_{p,k}(0)/Q_{p,k}(0)>0,\qquad
   M_k(s)\sim L_S(1)^k H_k Q_k(s),\qquad Q_k(s)\sim q_k s^b,         \tag{7}
```
where $`q_k=2^{-d}(\prod_{p\in S}(1-1/p))^{-b} B(1)^d>0`$, using $`B(1)>0`$.

For the weight (1) the tilted local expectation is
```math
U_{p,k}(x)=1-x+x\,\ell_p(0,+1)^k/M_{p,k}(0).
```
Write $`P_p(x)=1-a_p x/p+x^2/p`$. We have
```math
\log(U_{p,k}(x)P_p(x)^k)
      = k\lambda^2 x/p+(k-h\lambda^2)x^2/p+O_k(p^{-3/2}).
```
In fact $`\ell_p(0,+1)^k/M_{p,k}(0)=1+k a_p/p+k\lambda^2/p+O_k(p^{-3/2})`$, and the two linear $`a_p x/p`$ terms cancel. Consequently $`U_{p,k}(p^{-v})P_p(p^{-v})^k Q_{p,k}(v)`$ is $`1+O_k(p^{-3/2})`$ uniformly for $`v\ge0`$. At $`v=0`$ it is exactly $`Q_{p,k}(0)/M_{p,k}(0)`$.

Use $`v=\theta`$. The omitted $`Q`$ tails beyond $`Y`$ tend to one by absolute estimates since $`\theta\log Y\to\infty`$ here at rate $`\sqrt{\log Y}`$. The product of $`P_p(p^{-\theta})`$ through $`Y`$ outside $`S`$ is asymptotic to $`L_S(1)/(C_E\theta^2)`$ under the base hypotheses, by §5 of [`incidence-character-quartic.md`](incidence-character-quartic.md). Therefore
```math
\nu_k(F_Y)\sim H_k^{-1} Q_k(\theta)^{-1}
                                   (C_E\theta^2/L_S(1))^k .
```
This proves (2) from (5), since $`2k-b=h`$. Every absolutely convergent residual factor in (7) cancels.

## 3. Approximating the logarithm and its independent model

For $`1\ll L\le T/100,\ 0<v\le1/4,\ vL\ge4`$, let $`P_0(v),P_1(v)`$ denote the sums with cutoff $`e^L`$ in (5) of the moments note. Put
```math
A(L,v)=P_0(v)+P_1(v)/L=
     \sum_{2\le n\le e^L}\frac{\Lambda_{L_D}(n)}{n^{1+v}\log n}
                                    \left(1-\frac{\log^2 n}{L^2}\right).
```
All prime divisors of $`D`$ exceed $`e^L`$. Thus both sums are polynomials on the signs. With $`\ell_D=-L_D'/L_D`$, the smoothed Perron estimates from that note give
```math
\begin{split}
 \ell_D(1+v)&=4T+O(1)-\mathcal Z_D(v),\\
 |P_1(v)-\ell_D(1+v)|
     &\le \frac{1+e^{-vL}}{vL}\mathcal Z_D(v)+O(1/L),\\
 |\log L_D(1+v)-A(L,v)|
     &\ll \frac{\mathcal Z_D(v)}{vL^2}+O(1/L).
 \end{split}                                                       \tag{8}
```
The first line uses $`D\asymp X^4`$. For precision in the last line, integrate the triangular Perron formula for $`P_1`$ from $`v`$ to infinity. The derivative of $`\ell_D`$ contributes $`-\ell_D(1+v)/L`$ to $`P_0(v)`$. A nontrivial zero has integrated contribution of modulus at most $`e^{-vL}/(L^2(v^2+\gamma^2))`$, and the trivial zeros together contribute $`O(1/L)`$ by the same integral bound with distances at least $`1,2,\ldots`$. Apply the second line for the replacement by $`P_1(v)/L`$. In particular $`\mathcal Z_D(v)\ll T+|P_1(v)|`$.

We record two model estimates,
```math
\begin{split}
     |\nu(A(L,v))|&\ll V,\qquad |\nu(P_1(v))|\ll 1/v,\\
     \log \nu(e^{k A(L,v)})&=\log M_k(v)
                                    +O_k((vL)^{-2}+L^{-2}).        \tag{9}
 \end{split}
```
The centered versions of $`A,P_1/L`$ are linear combinations of $`\xi(p)-m_p`$, with coefficient bounds
```math
C p^{-1/2-v},\qquad C(\log p/L)p^{-1/2-v},
                                                                    \tag{10}
```
respectively. Indeed the absolute local coefficient of the $`j`$-th power in the logarithm is at most $`2p^{-j(1/2+v)}/j`$. The even powers are deterministic, and the odd powers have sign $`\xi(p)`$. This proves (10) and the bounds on the means by Chebyshev and $`|m_p|\ll p^{-1/2}`$. For the last estimate in (9), compare the local logs of the two expectations. The effect of changing the first power inside either exponential is bounded by
```math
O_k\left(p^{-1-v}\min(1,(\log p/L)^2)\right).
```
Indeed the expectation of the sign under any intervening tilt is $`O_k(p^{-1/2})`$, since its original mean and the odd exponent are of that order. For the remaining powers the same bound follows by absolute summation, since the multiplier error of power $`j`$ is at most $`j^2\min(1,(\log p/L)^2)`$. At the fixed primes in $`S`$ the cost is $`O_k(L^{-2})`$. Summing uses $`\sum_p(\log p)^2 p^{-1-v}\ll v^{-2}`$.

## 4. A polynomial with asymptotically exact mean

Set
```math
a=\max(w^{-1/4},V^{-1/2}),\quad
    \alpha_i=2^{i-1}V^{-2},\quad
    L_i=\alpha_i T,\quad v_i=\max(s,4/L_i).
```
End at the last $`J`$ with $`\alpha_J\le a`$. Write $`L_0=0,\ L=L_J`$. Then $`a\to0,\ v_J=s`$ eventually, and $`sL^2/T\to\infty`$. A block $`i`$ consists of $`p\notin S`$ with $`L_{i-1}<\log p\le L_i`$. For $`i\le j`$ let $`S_{i,j}`$ be the part of the centered $`A(L_j,v_j)`$ on block $`i`$. Let $`U_{i,j}`$ be the corresponding part of the centered $`P_1(v_j)`$ with cutoff $`L_j`$, **divided by $`L_i`$**. The squared sums of the coefficients of either are $`\ll V`$ on the first block and $`\ll1`$ on every other block, by (10) and the prime harmonic sum. Write $`D_1=V,\ D_i=1`$ for $`i>1`$ in these bounds.

Call a block bad if
```math
|S_{i,j}|>\alpha_i^{-3/4}\quad\text{or}\quad
              |U_{i,j}|>\alpha_i^{-3/4}
                    \qquad\text{for some }j\ge i.
```
If all blocks through $`j`$ are good, then by (9)
```math
|P_1(v_j)|\ll L_j+\sum_{i\le j}L_i\alpha_i^{-3/4}
                    \ll T\alpha_j^{1/4}=o(T).
```
Hence $`\mathcal Z_D(v_j)\ll T`$ by (8). On the event $`\mathcal G`$ that no block is bad,
```math
\log L_D(1+s)=A(L,s)+o(1)                 \tag{11}
```
uniformly, by $`sL^2/T\to\infty`$.

For a fixed $`k`$ put $`m_i'=\lceil C_k\alpha_i^{-3/4}\rceil`$ with $`C_k`$ sufficiently large, and define
```math
\begin{split}
       P_m(x)&=\left(\sum_{l=0}^m (x/2)^l/l!\right)^2,\\
       R_j&=\prod_{i\le j} P_{m_i'}(kS_{i,j}),\\
       W_j&=\nu\big(\exp(k(A(L_j,v_j)-\nu(A(L_j,v_j))))\big).
 \end{split}
```
On good blocks the ratio of the polynomial factor to the corresponding exponential is $`1+O(e^{-m_i'})`$. Under $`\nu`$, the expectation of the absolute difference on a block, relative to the corresponding exponential mean, is $`O_k(e^{-c_k m_i'})`$, by §3 of the inverse note. Here $`m_i'/D_i\to\infty`$ uniformly, and the errors sum to $`o(1)`$ since $`m_i'`$ grow geometrically in reverse order. Independence and telescoping give, uniformly in $`j`$,
```math
\nu\left(\left|R_j-
          \exp(k(A(L_j,v_j)-\nu(A(L_j,v_j))))\right|\right)=o(W_j).
                                                                    \tag{12}
```

We use both polynomial estimates. For the signed estimate (3) of the inverse note the centered coefficients of $`R_j/W_j`$ are bounded by $`C^{1+\omega(n)}/\sqrt n`$ for fixed $`C=C_k`$. This follows by its §3 proof applied to (10). In detail the absolute coefficient majorant at an unselected prime is $`1+k^2 c_p^2(1-m_p^2)/2+O_k(|c_p|^3)`$ for linear coefficient $`c_p`$. It agrees with the corresponding factor of $`W_j`$ up to the cubic error. A selected prime costs $`O_k(|c_p|)`$, and the cubics are summable. Multiplying by a fixed sign test $`F`$ preserves this class with a constant depending on the test, by reducing the finitely many overlapping variables in the centered basis. The log length is $`O_k(\sum m_i'L_i)+O_F(1)=O_k(T a^{1/4})+O_F(1)=o(T)`$.

Consequently
```math
\mathbb E_X[F R_J]=W_J(\nu_k(F)+o(1)).             \tag{13}
```
Indeed the signed estimate replaces the expectation by $`\nu(F R_J)`$ up to $`o(W_J)`$, and (12) reduces this to the tilted exponential mean. Each fixed-prime factor of $`A(L,s)`$ tends to $`\log\ell_p(0,\xi)`$, giving the asserted tilt on the support of $`F`$.

For nonnegative polynomial bounds use (3) of the moments note. All $`R_j`$ have coefficient norm at most $`\exp(o(T))`$, since a single centered linear sum from block $`i`$ has norm $`\le e^{C L_i}`$. Thus we can multiply by an additional power of degree $`2r`$ of a block $`i`$ sum, provided $`r L_i\le c_0 T`$ with sufficiently small absolute $`c_0`$. This also holds for a centered sum with cutoff $`L_i`$ in place of a single block, with the same coefficient bounds. A fixed power of a sum with an extra factor $`O(T)`$ per coefficient still fits the bounds when the cutoff is $`L=o(T)`$.

## 5. Exceptional events under the polynomial weight

We prove
```math
\mathbb E_X[R_J\,\mathbf1_{(\mathcal G\cap\mathcal H)^c}]
                                                       =o(W_J).    \tag{14}
```
For each witness $`B=S_{i,j}`$ or $`U_{i,j}`$ use the nonnegative polynomial
```math
R_J(\alpha_i^{3/4}B)^{2r_i},
        \qquad r_i=\lfloor c_0/\alpha_i\rfloor .
```
By the moments estimate its mean is bounded by a constant times its model mean plus $`O(X^{-1/2})`$. On block $`i`$, Cauchy–Schwarz, $`P_m(x)\le e^{|x|}`$ and the centered moment bounds of §4 of the moments note bound the expectation of the modified factor by
```math
\exp(C_k D_i)(C r_i D_i\alpha_i^{3/2})^{r_i}.
```
The original exponential mean on that block is at least one. The other blocks cost $`O_k(W_J)`$ in total by (12) and its block argument. For $`i\ge2`$ the displayed expression is bounded by
```math
\exp(-c_1 \alpha_i^{-1}\log(1/\alpha_i))               \tag{15}
```
with absolute $`c_1>0`$ for large $`X`$. For $`i=1`$ it is at most $`\exp(-c_2 V^2)`$ with absolute $`c_2>0`$, by reducing $`c_0`$ so $`C c_0<1/2`$. Each block has $`O(1+\log(1/\alpha_i))`$ possible witnesses. Summing the resulting geometric tails proves the part of (14) for $`\mathcal G^c`$. With $`k=0`$ it gives in particular
```math
\Pr_X(\text{block one bad})\ll \exp(-c_3 V^2)           \tag{16}
```
for some absolute $`c_3>0`$.

For $`\mathcal H`$, take a geometric grid $`v=s(4/3)^n\le1/4,\ n\ge0`$. Use cutoff $`L=L_J`$ throughout. If $`|P_1(v)|\le T`$ at all these points, the first two lines of (8) imply $`\mathcal Z_D(v)\le7T`$ there for large $`X`$. For $`v\le y\le4v/3`$, the zero sum can increase by at most a factor $`4/3`$, by each summand. Thus $`\mathcal H`$ holds. We have
```math
\nu\big(R_J\, |v P_1(v)|^2\big)\ll_k W_J.
```
To check this, bound the square by the two exponentials with exponents $`\pm v P_1(v)`$. Its mean before exponentiating is $`O(1)`$ by (9), and the linear coefficients $`d_p`$ of $`vP_1(v)`$ satisfy
```math
\sum_p(d_p^2+|d_p|/\sqrt p)\ll1
```
by (10) and Chebyshev. Under the tilt $`e^{k(A(L,s)-\nu A(L,s))}`$ each centered sign has mean $`O_k(p^{-1/2})`$ and range of length two. This proves the bound for that exponential in place of $`R_J`$. Replacing it by $`R_J`$ costs a bounded factor, by the proof of (12) with the extra exponent on each block. Explicitly the local tail on $`|k S_{i,J}|>m_i'/100`$ costs $`O_k(\exp(C_k D_i-c_k(m_i')^2/D_i))`$ after removing the deterministic mean, by Cauchy–Schwarz and the bounded coefficient squared sum of the extra exponent. The corresponding combined centered exponential mean is at least one on each block.

Use the nonnegative polynomial estimate and divide by $`(vT)^2`$. The total cost of the grid is $`O_k(W_J/(sT)^2)+o(1)`$, which proves (14) since $`W_J\ge1`$. In particular $`\Pr_X(\mathcal H)\to1`$ by $`k=0`$.

Combining (9) and (11)–(14) proves (5) restricted to $`\mathcal G\cap\mathcal H`$, or to $`\mathcal G`$ alone. Indeed the logarithmic error in (11) is uniformly $`o(1)`$, and
```math
e^{k\nu(A(L,s))} W_J=\nu(e^{kA(L,s)})\sim M_k(s).
```
All subsequent upper bounds may use $`\|F\|_\infty`$ since $`F`$ is fixed.

## 6. Stopping before a bad block

Suppose the first bad block is $`i\ge2`$, and take $`j=i-1`$. From (8) and the good blocks,
```math
\left|\log L_D(1+v_j)-A(L_j,v_j)\right|\ll 1/\alpha_j .
```
The logarithmic derivative of $`L_D(1+y)`$ is $`\mathcal Z_D(y)-4T+O(1)`$. Thus
```math
\log L_D(1+s)\le A(L_j,v_j)+O(1/\alpha_j).
```
The matching lower estimate holds on $`\mathcal H`$ since $`v_j-s\le4/L_j`$. Without $`\mathcal H`$, use
$`\mathcal Z_D(y)\le (v_j/y)\mathcal Z_D(v_j)`$ for $`s\le y\le v_j`$. This gives
```math
\log L_D(1+s)\ge A(L_j,v_j)-
                         C\alpha_j^{-1}(1+\log(v_j/s))             \tag{17}
```
with absolute $`C`$. When $`s\ge T^{-\epsilon_k}`$ for $`\epsilon_k<1/2`$, all $`v_j=s`$ eventually, so the logarithmic loss disappears.

We can therefore bound $`L_D(1+s)^k`$ by
```math
2e^{k\nu A(L_j,v_j)}
                 R_j\exp\left(\frac{C|k|}{\alpha_j}
                                  (1+\delta\log(v_j/s))\right)
```
with $`\delta=0`$ in the cases of no logarithmic loss, including every positive $`k`$. Take $`\delta=1`$ when using (17) for unrestricted negative $`k`$. The factor 2 is sufficient by the Taylor approximation on the good blocks. Multiply by $`(\alpha_i^{3/4}B)^{2r_i}`$ for a bad witness $`B`$. Its primes are independent of those of $`R_j`$ under $`\nu`$. The same nonnegative polynomial estimate and (15) give a bound, divided by $`M_k(s)`$, of
```math
\ll_k (v_j/s)^{|b|}
    \exp\left(\frac{C|k|}{\alpha_j}(1+\delta\log(v_j/s))
              -\frac{c_1}{\alpha_i}\log(1/\alpha_i)\right)+O(X^{-1/3}).
                                                                    \tag{18}
```
Here (7), (9) and (12) were used at $`v_j`$, with $`v_j L_j\ge4`$. All $`v_j\to0`$ uniformly and $`M_k(s)^{\pm1}\ll_k T^{O_k(1)}`$. The sieve error remains negligible since the extra factors are bounded by $`\exp(O_k(V^2\log V))`$.

As $`v_j/s\le 1+8/\alpha_i`$, the sum of (18) with the witness counts in §5 tends to zero for $`\delta=0`$. For $`\delta=1`$ the same holds for $`|k|`$ sufficiently small in terms of $`C,c_1`$. It remains to control the first bad block.

## 7. The first block and large values of the logarithm

On $`\mathcal H`$, integration of the logarithmic derivative and a fixed-scale estimate give a crude bound. We supply the stronger tail bound needed to combine with (16). For $`v\ge s,\ vL\ge4`$ as in (8), let $`B_0,B_1`$ be the centered $`A(L,v),P_1(v)/L`$, respectively. Take $`v=\max(s,4/L)`$. The same comparison as in §6 and $`\mathcal Z_D(v)\ll T+|P_1(v)|`$ show
```math
\begin{split}
       \log L_D(1+s)&\le |B_0|+C V+C(T/L+|B_1|),\\
      -\log L_D(1+s)&\le |B_0|+C V+C H(T/L+|B_1|).                \tag{19}
  \end{split}
```
In the second line $`H=1`$ on $`\mathcal H`$ and $`H=1+\log(v/s)`$ always works. For either centered sum the nonnegative polynomial estimate, (10) and the model moment bound give, for $`U\ge1,\ 1\le r\le c_0 T/L`$,
```math
\Pr_X(|B_l|\ge U)\ll (C r V/U^2)^r+X^{-1/2}.         \tag{20}
```

First use $`L=V`$. By absolute summation in (10), $`|B_l|\ll\sqrt T`$. For $`W=\log L_D(1+s)`$, or $`W=-\log L_D(1+s)`$ restricted to $`\mathcal H`$, we have $`W\le C_0 T/V`$. For $`W=-\log L_D(1+s)`$ without restriction we have $`W\le C_0 T`$, and if $`s\ge T^{-\epsilon}`$ we have $`W\le C_0(T/V+\epsilon T)`$, with absolute $`C_0`$.

Fix any constant $`\eta>0`$. For thresholds $`t\ge\eta V^2`$ up to the respective deterministic bounds take
```math
L=C_4 T h_t/t,\qquad
                 r=\lfloor c_0 T/L\rfloor,
```
where $`C_4`$ is a sufficiently large absolute constant. Use $`h_t=1`$ whenever the line of (19) for $`W`$ has no logarithmic loss. For the unrestricted negative logarithm use $`h_t=1+\log t`$, since $`sT\ge1`$ and $`4/(sL)\le t`$. In these ranges $`L\gg V`$ and $`L=o(T)`$, and $`r\asymp t/h_t`$. Then $`W\ge t`$ implies $`|B_l|\gg t/h_t`$ for some $`l`$. By (20)
```math
\Pr_X(W\ge t)\ll
                    (C_5 h_t V/t)^r+X^{-1/2}.                     \tag{21}
```
When restricted to $`\mathcal H`$ this is the probability of the intersection, without dividing by its probability. For $`X`$ sufficiently large in terms of $`\eta`$, the first term is at most $`\exp(-c_5 t\log t/h_t)`$, since $`V\le\eta^{-1/2}\sqrt t`$. These constants are absolute. Thus the tail is bounded by $`O(e^{-A t})`$ for any fixed $`A`$ in the cases $`h_t=1`$, or for some fixed positive $`A`$ in the general case. The $`X^{-1/2}`$ term here uses the respective deterministic upper endpoints.

For $`s\ge T^{-\epsilon}`$, $`0<\epsilon<1/4`$, we can get any prescribed $`A`$ for the unrestricted negative logarithm by taking $`\epsilon`$ sufficiently small in terms of $`A`$. Indeed for $`t\le T^{1-2\epsilon}`$ use $`h_t=1`$, since $`v=s`$. Above this threshold take $`h_t=1+\epsilon V`$. Then $`H\le h_t`$, $`\log t\ge V/2`$, and $`L\gg V`$ up to the improved deterministic endpoint $`C_0(T/V+\epsilon T)`$. Equation (21) again gives the result, since $`X^{-1/2}\le e^{-A t}`$ throughout for small enough $`\epsilon`$.

Choose $`A>|k|`$, restricting $`|k|`$ for the general negative case as necessary. Integration over $`t\ge\eta V^2`$ bounds the contribution to the exponential moment by $`O_k(e^{-(A-|k|)\eta V^2})`$. On the complementary range the first bad block costs $`O(e^{(|k|\eta-c_3)V^2})`$ by (16). Take $`\eta`$ small so this too is $`o(M_k(s))`$. This completes (5) and (2).

## 8. Removing the shift and the separation of reciprocal measures

Assume now that the twists have analytic rank two. Write $`C_D=L_D''(1)/2`$ and
```math
Z_D(s)=\sum_{\gamma>0}\log(1+s^2/\gamma^2).
```
The paired-zero product gives the pointwise identity
```math
\frac{s^2}{L_D(1+s)}
          =\frac1{C_D}\left(\frac{\sqrt{N_E}D}{2\pi}\right)^s
                             \Gamma(1+s)e^{-Z_D(s)}
          =\frac{e^{4sT-Z_D(s)+O(s)}}{C_D}.                        \tag{22}
```
Here $`N_E`$ is the base conductor, and the $`O(s)`$ is uniform in the family. Thus (3) is also an exact recovery from central coefficients with the additional positive factor $`e^{4sT-Z_D(s)}`$. Substituting one for that factor in a mean requires new information.

There is an obstruction to making the substitution by uniform approximation in mean. Let $`F\ge0`$ be any fixed finite test with $`\nu(F)>0`$. Put
```math
q_s(D)=F(\chi_D)\,\mathbf1_{\mathcal H_s}
                                      s^2/L_D(1+s),\qquad
           p_s=q_s/\mathbb E_X q_s
```
where $`\mathcal H_s`$ is (4) with lower endpoint $`s`$. Omit the indicator throughout if the shifts are at least $`T^{-\epsilon_{-1}}`$. For **any** two admissible shifts $`s,t\to0,\ \min(s,t)T\to\infty`$, we have the Hellinger affinity
```math
\boxed{\displaystyle
                 \mathbb E_X\sqrt{p_s p_t}
                        =\left(\frac{4st}{(s+t)^2}\right)^{1/8}
                                   +o(1).}                         \tag{23}
```
The expectation uses uniform measure. The densities $`p_s,p_t`$ are normalized relative to this measure.

Here are details of the mixed moment. Write $`M_{s,t}`$ for the analogue of $`M_{-1}(s)`$ in §2, replacing each reciprocal local factor by the geometric mean of those at $`s`$ and $`t`$, **before** taking the independent mean. Thus $`M_{s,t}\le\sqrt{M_{-1}(s)M_{-1}(t)}`$. We claim
```math
\mathbb E_X\sqrt{q_s q_t}
       =s t\, M_{s,t}\big(\nu_{-1}(F)+o(1)\big)+o(1).                \tag{24}
```
Use the same blocks for both shifts with $`w=\min(s,t)T`$ in §4. All the estimates for a single shift still hold, since the final cutoff satisfies $`sL^2/T,tL^2/T\to\infty`$. The contribution outside the two good-block events is $`o(1)`$ by Cauchy–Schwarz, (5), and §§6–7 for the corresponding single reciprocal. With the indicators imposed, each density already vanishes outside its own zero event. Without indicators the calculation below does not require either zero event.

On the retained set apply (11) to both logarithms and use the polynomial of §4 with centered exponent given by the negative half sum of their centered $`A`$'s. Its coefficients have the same bounds (10) with $`\min(s,t)`$ and the block thresholds hold by the triangle inequality. The bounds (12)–(14) apply to this polynomial, imposing both sets of good-block tests and, when needed, both zero grids. In (14) each witness is estimated separately, and the bound for the exponential tilt uses only coefficient bounds $`O(p^{-1/2})`$. The fixed-prime tilt tends to $`\nu_{-1}`$. The error in comparing the model exponential to $`M_{s,t}`$ is relative $`o(1)`$ by the same local argument as (9), with cost $`O((\min(s,t)L)^{-2}+L^{-2})`$ on the logarithm. These estimates prove (24), using $`st M_{s,t}\ll1`$ by (7). The final additive error accommodates ratios $`t/s`$ tending to zero or infinity.

To calculate the model ratio, take the logarithm prime by prime. The linear terms in the exponents cancel, and the quadratic term is minus one eighth of the local variance of their difference. Therefore
```math
\log\frac{M_{s,t}}{\sqrt{M_{-1}(s)M_{-1}(t)}}
      =-\frac18\sum_{p\notin S}
          \frac{a_p^2}{p^2}(p^{-s}-p^{-t})^2+o(1).
```
The cubic and higher remainders are $`O(p^{-3/2})`$ uniformly and the error vanishes at each fixed prime. The even powers of each local logarithm are deterministic, the odd terms beyond the first are $`O(p^{-3/2})`$, and using $`1-m_p^2`$ in the variance changes the displayed sum by $`o(1)`$ as well. Finally
```math
\sum_{p\notin S}\frac{a_p^2}{p^2}p^{-u}
                    =\log(1/u)+c_E+o(1)\qquad(u\downarrow0)
```
by taking the log of $`Z(1+u)B(1+u)`$ and removing the absolutely convergent higher powers. The three arguments $`2s,2t,s+t`$ give $`\log((s+t)^2/(4st))+o(1)`$ for the sum of squares. Equations (5) and (24) now prove (23).

For $`s/t\to0`$ the overlap $`\mathbb E_X\min(p_s,p_t)`$ tends to zero by (23), so the total variation distance tends to one. This holds even for unrestricted reciprocals, by choosing two distinct sufficiently small fixed positive powers of $`T^{-1}`$. Yet $`\mathbb E_X q_s`$ and $`\mathbb E_X q_t`$ have the very same positive limit by (5) and (7). No single sequence of densities can approximate all these $`p_s`$ in $`L^1`$, including the normalized density proportional to $`F(\chi_D)/C_D`$. The conclusion concerns approximation of the **weights**. Equality of their scalar expectations with the central expectation is still possible.

For these twists the arithmetic comparison of the moments note would replace $`C_D`$ by $`256\Omega_E^+ R_D\#\operatorname{Sha}(E_D)/\sqrt D`$. Neither (22) nor (23) justifies this replacement or identifies $`C_E`$ with the arithmetic leading expression on $`E`$. The remaining issues include the effect of the microscopic zeros in (22) and an independent evaluation of the relevant arithmetic mean.

The companion [`incidence-character-even-shift-check.py`](../checks/incidence-character-even-shift-check.py) checks the sign tilts, the local cancellation at zero shift, the coefficients through second order in the model and affinity identities, and the exponent cancellation for the leading constant.
