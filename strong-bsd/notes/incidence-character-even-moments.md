# Central second derivatives on the four-prime rank-two family

Let $`E:y^2=x(x-10)(x-17)`$ and use $`\mathcal D(X)`$ of [`incidence-character-even.md`](incidence-character-even.md). Its discriminants are products of four distinct positive primes comparable with $`X`$, coming from two integer parameters. Write
```math
T=\log X,\qquad V=\log T,\qquad
          L_D(s)=L(E_D,s),\qquad C_D=L_D''(1)/2 .
```
We obtain upper moments at the **actual central coefficient**. They hold after specifying arbitrary signs at the good primes through $`T/1000`$. A second result identifies exactly what control on near-central zeros would give the typical size $`T^{1/2+o(1)}`$ on this family.

Assume (2) of the even note for the family size, analytic rank two for its twists, and elliptic RH for them. For the rank one can combine §1 of that note with the pinned rank equality, treating both finiteness and rank equality as hypotheses. We use standard modularity, the functional equation, Hasse's bound and the fixed-curve Rankin–Selberg estimate in (6) below. The prime product specialization in §7 assumes elliptic RH and analytic rank two also on the base. There is no high-rank leading formula among the hypotheses.

## 1. The upper bound and two particular sign laws

Use uniform expectation $`\mathbb E_X`$ on $`\mathcal D(X)`$. For $`p\notin S=\{2,3,5,7,17\}`$ put $`a_p=p+1-\#E(\mathbb F_p)`$, $`\chi_D(p)=(D/p)`$, and
```math
m_p=-\frac{a_p}{p-3},\quad
     \nu_p(\varepsilon)=\frac{1+\varepsilon m_p}2,\qquad
     \ell_p(\varepsilon)=\frac p{p+1-\varepsilon a_p}
                   \qquad(\varepsilon=\pm1).
```
Let $`\nu`$ be the independent product, and $`\nu_k`$ the independent product with $`p`$-coordinate probabilities proportional to
$`\nu_p(\varepsilon)\ell_p(\varepsilon)^k`$.
For every fixed $`k>0`$ and every nonnegative function $`F`$ of the signs at $`p\le Y,\ p\notin S`$, $`2\le Y\le T/1000`$, we have
```math
\boxed{\displaystyle
       \mathbb E_X\!\left[F(\chi_D) (C_D^*)^k\right]
                   \ll_k T^{k(k+1)/2}\,\nu_k(F),\qquad
       C_D^*=\sup_{0\le s\le1/T} L_D(1+s)/s^2 .}                    \tag{1}
```
Use $`C_D`$ at $`s=0`$. The constant is independent of $`Y,F`$, with the underlying curve and family fixed. This bounds sums on the entire family with an inserted test. There is no assertion that the empirical probability of each moving sign pattern is bounded below by a fixed multiple of its model probability.

Put $`r_p=a_p/(p+1)`$. Under $`\nu_1`$ the sign mean is
```math
\frac{m_p+r_p}{1+m_pr_p}
                 =\frac{-4a_p}{(p-3)(p+1)-a_p^2}=O(p^{-3/2}).
```
The density relative to independent fair signs is therefore bounded above and below uniformly on all finite sign patterns. In particular
```math
\mathbb E_X[F C_D]\ll T\,\mathbb E_{\rm fair}F.    \tag{2}
```
At $`k=2`$ the mean is $`r_p+O(p^{-3/2})`$ by applying the same fractional linear map once more. Thus $`\mathbb E_X[F C_D^2]\ll T^3\nu^+(F)`$, where $`\nu^+`$ has independent means $`r_p`$, the signs of the derivative-weighted prime law in [`prime-spectrum.md`](prime-spectrum.md). Both comparisons use summable errors and the strict positivity of every local probability.

## 2. A sieve for short polynomials

For a pattern $`\epsilon=(\epsilon_p)_{p\le Y,\ p\notin S}`$ put
```math
\mathcal E_\epsilon(U)=
         \frac{\mathbb E_X[\mathbf1_{\chi_D|_{\le Y}=\epsilon}\, U]}
                         {\nu(\epsilon)} .
```
Take a polynomial $`U`$ in the sign variables above $`Y`$ that is nonnegative on all sign vectors, and reduce powers using $`\chi^2=1`$. Suppose each monomial uses a product of distinct primes at most $`X^{1/100}`$ and the sum of absolute coefficients is at most $`X^{1/100}`$. Then uniformly
```math
\mathcal E_\epsilon(U)
                               \ll \nu(U)+X^{-1/2}.                 \tag{3}
```
The same holds without a pattern. All tested primes are below the four prime forms for sufficiently large $`X`$.

Here are details to avoid requiring a uniform theorem on primes in linear forms. Use the progression and polygon of the even note, before requiring primality, and let $`F_0(u,v)=uv(9v-10u)(9v-17u)`$. For each $`p\notin S`$, the probability on uniform pairs modulo $`p`$ of $`p\mid F_0`$ is $`\rho(p)=(4p-3)/p^2`$. Off this event the sign $`(F_0/p)`$ has law $`\nu_p`$, by the count (8) in the quartic note. On this event assign an independent sign with law $`\nu_p`$. The resulting random sign has the same law independently of the divisibility bit, and it agrees with $`\chi_D(p)`$ on the desired prime tuples. Use independent assignments at each such prime and take their expectation when summing the polynomial.

Let $`z=X^{1/50}`$, with $`d\le z`$ squarefree and prime to $`M=57120`$. Use multiplicative $`\rho`$, $`h(p)=\rho(p)/(1-\rho(p))`$, and $`G=\sum_{d\le z}h(d)`$ with the same support. We have $`G\gg(\log z)^4`$. Indeed the product of $`1+h(p)`$ through $`z^{1/20}`$ outside $`S`$ has this order by Mertens' theorem. In the normalized product measure the expected log of the selected integer is $`\sum_{p\le z^{1/20}}\rho(p)\log p\le(\tfrac15+o(1))\log z`$, omitting $`S`$. The fraction retained at $`d\le z`$ is bounded below.

Define real coefficients by
```math
\sum_{d:\,r\mid d}\lambda_d\rho(d)=\mu(r)h(r)/G
```
on this support, using the Möbius function $`\mu`$. Inversion gives $`\lambda_1=1`$ and $`|\lambda_d|\le h(d)/\rho(d)\ll_\delta z^\delta`$ for any fixed $`\delta>0`$. Since $`1/\rho(g)=\sum_{r\mid g}1/h(r)`$ on squarefree integers,
```math
\sum_{d,e}\lambda_d\lambda_e\rho([d,e])
           =\sum_{r}\frac{1}{h(r)}
                     \left(\sum_{r\mid d}\lambda_d\rho(d)\right)^2
           =1/G.
```
The nonnegative square $`(\sum_{d\mid F_0}\lambda_d)^2`$ is one on the prime tuples. Multiply by $`U`$ and the pattern indicator, and upper bound by summing over all pairs.

The indicator is a product of factors $`(1+\epsilon_p\chi(p))/2`$ with coefficient norm one and modulus at most $`e^{2Y+O(1)}`$ by the prime number theorem. For a monomial and the divisibility $`[d,e]\mid F_0`$, the joint period outside $`M`$ is at most $`X^{1/100} e^{2Y+O(1)}z^2`$, hence below $`X^{1/16}`$ for large $`X`$. The polygon count for period $`b`$ differs from its area times the complete normalized average on the progression by $`O(Xb+b^2)`$ for weights bounded by one. This follows by counting boundary cells of a periodic tiling. The Chinese remainder theorem and the independent assignments give the total area term $`O(X^2\nu(\epsilon)\nu(U)/G)`$. The total error is $`O(X^{5/4})`$ even after summing the coefficients and both divisors. Divide by (2) of the even note and by $`\nu(\epsilon)\ge X^{-o(1)}`$, since all local probabilities are uniformly positive and there are $`O(T/\log T)`$ primes. This proves (3).

## 3. The local drift of the logarithm

Throughout, sums over individual good primes omit $`S`$. For $`2\le L\le T/10`$ define
```math
\begin{split}
 h_{L,b}(p)&=e^{-b\log p/L}(1-\log p/L)_+,\\
 S_{L,b}&=\sum_{p>Y}\frac{a_p}{p}h_{L,b}(p)(\chi_D(p)-m_p),\\
 N_\epsilon&=\sum_{p\le Y}\frac{a_p}{p}(\epsilon_p-m_p).
 \end{split}
```
On the pattern under consideration,
```math
\boxed{\displaystyle
       \log C_D^*\le N_\epsilon+\tfrac12\log L+
                         C_0 T/L+ S_{L,1}.}                         \tag{4}
```

We give the analytic estimates used for (4) and later for the near-zero test. Write $`v=b/L`$ with $`b=1`$ or $`4`$, $`\ell_D=-L_D'/L_D`$, and
```math
\begin{split}
 P_j(v)&=\sum_{2\le n\le e^L}
    \frac{\Lambda_{L_D}(n)}{n^{1+v}}(\log n)^{j-1}
                                    (1-\log n/L),\qquad j=0,1,\\
 \mathcal Z(v)&=\sum_{\gamma}\frac{v}{v^2+\gamma^2},
 \end{split}
```
where $`\Lambda_{L_D}`$ denotes the coefficients of $`\ell_D`$, and $`1+i\gamma`$ runs through all nontrivial zeros with multiplicities. The real completed logarithmic derivative gives
```math
\ell_D(1+v)=\log\!\left(\frac{\sqrt{N_E}D}{2\pi}\right)
              +(\Gamma'/\Gamma)(1+v)-\mathcal Z(v).
```
The triangular Perron formula, as in §6.1 of [`incidence-character-central.md`](incidence-character-central.md), gives
```math
\begin{split}
 |P_1(v)-\ell_D(1+v)|
    &\le \frac{1+e^{-b}}b\,\mathcal Z(v)+O(1/L),\\
 \left|\log L_D(1+v)-P_0(v)-\frac{\ell_D(1+v)}L\right|
    &\le\frac{e^{-b}}{bL}\mathcal Z(v)+O(1).
 \end{split}                                                       \tag{5}
```
For the sign in the second line, the double pole at zero in the inversion of $`\ell_D(1+v+z)e^{Lz}/(Lz^2)`$ gives $`\ell_D+\ell_D'/L`$. The shifted zero terms have denominators $`L(v-i\gamma)^2`$ and modulus in the numerator $`e^{-Lv}`$. The trivial zeros cost $`O(1/L)`$ here. The derivative is bounded by $`\mathcal Z(v)/v+O(1)`$ by the completed product. Integrating from $`v`$ to infinity replaces the derivative term by $`-\ell_D(1+v)/L`$, and bounds the zero terms by $`e^{-Lv}\mathcal Z(v)/(vL^2)`$. These are the usual paired-zero formulas, retaining the central zeros.

For $`b=1`$ the coefficient of $`\mathcal Z(v)/L`$ in the upper bound for $`\log L_D(1+v)`$ is at most $`-1+e^{-1}<0`$. The completed $`L`$-function divided by $`s^2`$ at $`1+s`$ is increasing for real $`s\ge0`$, by pairing the noncentral zeros under RH. Removing the completion up to $`v=1/L`$ costs $`O(T/L)`$ in the logarithm. Thus
$`\log C_D^*\le 2\log L+P_0(1/L)+O(T/L)`$.

Use the fixed-curve prime sums
```math
\sum_{p\le x}p^{-1}=\log\log x+O(1),\qquad
       \sum_{p\le x}\frac{a_p^2}{p^2}=\log\log x+O_E(1).             \tag{6}
```
For the second formula take the logarithm of the Rankin–Selberg series with its simple pole, at $`1+1/\log x`$, in the normalization $`\lambda(p)=a_p/\sqrt p`$. Higher powers are absolutely bounded by the divisor bound. Hasse and Chebyshev show that changing this smooth weight to a sharp cutoff costs $`O(1)`$ on both sides of $`x`$, by partial summation. The same estimates show that inserting $`h_{L,b}(p)`$ or its square through $`e^L`$ changes each sharp sum by $`O(1)`$ for $`b=1,4`$.

In $`P_0`$ the prime squares contribute
```math
\sum_{p\le e^{L/2}}\frac{a_p^2-2p}{2p^2}h_{L,b}(p^2)
                                  =-\tfrac12\log L+O(1).
```
All powers of higher order and primes in $`S`$ cost $`O(1)`$. No $`p_i`$ of the twist occurs in this range. The mean term of the first powers is
$`\sum_p (a_p/p)m_p h_{L,b}(p)=-\log L+O(1)`$.
Imposing the pattern through $`Y`$ then adds $`N_\epsilon+O(\sqrt Y/L)`$, using $`|1-h_{L,b}(p)|\ll(\log p)/L`$ even for $`p>e^L`$. Consequently
```math
P_0(b/L)=-\tfrac32\log L+N_\epsilon+S_{L,b}
                                      +O(1+\sqrt Y/L),              \tag{7}
```
which proves (4). Both the square term and the biased first powers matter.

## 4. Uniform polynomial bounds for the exponential

Under $`\nu`$, centered sums $`S=\sum b_p(\chi(p)-m_p)`$ satisfy
```math
\nu(e^{tS})\le\exp(Ct^2 B),\qquad
           \nu(S^{2r})\le(CrB)^r,\qquad B=\sum b_p^2 .
```
Indeed each centered variable has range of length two, so convexity of the exponential or two integrations of the tilted variance bound its log moment by $`O(t^2 b_p^2)`$. Optimize the resulting tail and integrate. We transfer even moments by (3) whenever the polynomials have short support. A sum using $`h_{L,b}`$ on any block has coefficient norm at most $`e^{C L}`$ and variables at primes at most $`e^L`$. A product of powers with degrees $`d_i`$ and log cutoffs $`L_i`$ therefore fits (3) whenever $`\sum_i d_i L_i\le cT`$ for sufficiently small absolute $`c`$, also for sums of absolute coefficients before reducing signs by $`\chi^2=1`$.

Set $`A_D=e^{-N_\epsilon}C_D^*`$ on the chosen pattern. We first show for any fixed $`k>0`$
```math
\mathcal E_\epsilon(A_D^{2k})
                                          \ll_k T^{O_k(1)}.         \tag{8}
```
With $`L=V`$, (4) gives $`\log A_D\ll T/V`$, bounding the sum absolutely by $`O(\sqrt T)`$. For $`K V\le W\ll T/V`$ take $`L=C_1 T/W`$ with $`C_1`$ a sufficiently large fixed multiple of $`1+C_0`$, and $`K`$ large. The event $`\log A_D>W`$ forces $`S_{L,1}>W/2`$. Here $`B\ll V`$. Taking $`r=\lfloor cT/(3L)\rfloor\asymp W`$ in the even moment and applying (3) to the nonnegative polynomial gives
```math
\mathcal E_\epsilon(\mathbf1_{\log A_D>W})
                      \ll (C_2 V/W)^r+X^{-1/2}.
```
With $`K`$ depending on $`k`$, the first term is at most $`e^{-(2k+1)W}`$. Integrating up to the deterministic upper bound proves (8).

For the sharper bound we will approximate exponentials on short blocks. Write
```math
P_m(x)=\left(\sum_{n=0}^m
                                     \frac{(x/2)^n}{n!}\right)^2 .
```
For $`|x|\le m/100`$, Taylor's formula gives $`P_m(x)=e^x(1+O(e^{-m}))`$ for large $`m`$. Everywhere $`P_m(x)\le e^{|x|}`$. For a centered model sum $`S`$ as above and $`m\ge C_k(1+B)`$ we therefore have
```math
\nu(P_m(kS))
                         \le(1+O_k(e^{-c_k m}))\nu(e^{kS}).          \tag{9}
```
In fact by Cauchy–Schwarz the expectation on $`|kS|>m/100`$ is at most $`O(\exp(C_k B-c_k' m^2/B))`$, with the zero variance case immediate. Use $`\nu(e^{kS})\ge1`$. For products of these polynomials the support and norm conditions of (3) hold if $`\sum m_i L_i\le c_k T`$ with sufficiently small $`c_k>0`$, by expanding and bounding coefficients absolutely as before.

## 5. Proof of the moment estimate

Use $`\alpha_i=2^{i-1}/V^2`$, ending at the largest $`J`$ with $`\alpha_J\le a`$, for a sufficiently small positive $`a`$ depending on $`k`$. Put $`L_i=\alpha_i T`$ and $`L_0=0`$. For $`i\le j`$ let $`S_{i,j}`$ be the part of $`S_{L_j,1}`$ on the block $`L_{i-1}<\log p\le L_i`$, still requiring $`p>Y`$. The coefficient squared sums are $`O(V)`$ on block one and $`O(1)`$ on every later block by (6). Call block $`i`$ bad if
```math
|S_{i,j}|>\alpha_i^{-3/4}
                                  \quad\text{for some }j\ge i.
```

We need a model estimate for the full exponential through any $`L_j`$. For real $`b_p=(a_p/p)h_{L_j,1}(p)`$, the local centered log moment is
$`k^2 b_p^2(1-m_p^2)/2+O_k(|b_p|^3)`$ by the bounded third derivative of the log moment under tilting. The cubic error and the terms with $`b_p^2m_p^2`$ are summable. Therefore
```math
\nu(e^{k S_{L_j,1}})
                         \ll_k (T/\log(2Y))^{k^2/2}.                \tag{10}
```
This uses (6), $`Y\le T/1000`$, and $`L_j\ge T/V^2`$.

For each block take $`m_i=\lceil C_k\alpha_i^{-3/4}\rceil`$ with $`C_k`$ large enough for (9) and the Taylor approximation on every good block. For the first block this is possible since $`m_1\asymp_k V^{3/2}`$. Moreover $`\sum m_i L_i\ll_k a^{1/4}T`$, and $`\sum e^{-c_k m_i}\ll_k1`$ by geometric growth in reverse order. Choose $`a`$ small enough to leave half the degree and norm budget in (3). If no block is bad, (4) at $`L_J`$ bounds $`A_D^k`$ by
```math
O_k(T^{k/2})\prod_{i\le J}P_{m_i}(kS_{i,J}).
```
The majorant is nonnegative on every sign vector. Extend it to the full pattern, use (3), then (9) independently on each block. Equation (10) bounds the contribution by
```math
O_k\big(T^{k/2}(T/\log(2Y))^{k^2/2}\big).
                                                                    \tag{11}
```

For the first bad block $`i\ge2`$ take (4) at $`L_{i-1}`$. Use $`P_{m_l}(kS_{l,i-1})`$ on $`l<i`$ and multiply by $`(\alpha_i^{3/4}S_{i,j})^{2r_i}`$ for a witnessing $`j\ge i`$, with $`r_i=\lfloor c_k'/\alpha_i\rfloor`$ for a sufficiently small $`c_k'>0`$. This latter polynomial is at least one on the event in question, and all its primes are at most $`e^{L_i}`$, even for $`j>i`$. We can fit the product in (3), reducing $`a`$ again if necessary. Relative to (11) the model bound now has the extra factor
```math
\exp(C_k'/\alpha_i)\,(C r_i\alpha_i^{3/2})^{r_i}
              \le \exp\!\left(-c_k''\frac{\log(1/\alpha_i)}{\alpha_i}\right).
```
This follows from the even moment on the new block and the deterministic $`T/L_{i-1}`$ cost in (4), for all sufficiently small $`a`$. The factors sum to $`O_k(1)`$ even with the $`J-i+1`$ choices of $`j`$. The errors $`X^{-1/2}`$ in (3) remain negligible after the factors $`\exp(O_k(V^2))`$.

For a bad first block, take $`r_1=\lfloor c_k'/\alpha_1\rfloor`$. The moment quotient is at most
$`(C r_1 V\alpha_1^{3/2})^{r_1}\le e^{-c_k'' V^2}`$
by choosing $`c_k'`$ small. Sum over $`j`$ and use (8) with Cauchy–Schwarz to discard this set at negligible cost compared with (11). This proves (11) for all of $`\mathcal E_\epsilon(A_D^k)`$.

Finally the model probability ratio has the uniform evaluation
```math
\frac{\nu_k(\epsilon)}{\nu(\epsilon)}
                     \asymp_k
                   e^{kN_\epsilon}(\log(2Y))^{-k^2/2}.               \tag{12}
```
Indeed $`\ell_p(\chi)^k`$ is proportional as a function of the sign to
$`\exp(k\chi\operatorname{arctanh} r_p)`$, with
$`\operatorname{arctanh}r_p=a_p/p+O(p^{-3/2})`$.
Use the centered log moment calculation of (10) at the first $`Y`$ primes and (6). Multiplying (11) by $`\nu(\epsilon)e^{kN_\epsilon}`$ gives (1) for each pattern. Nonnegative linear combinations give (1) as stated.

## 6. The shifted coefficient and the nearest zero

Set $`Y=2`$ so that no signs are prescribed. Define $`\gamma_D`$ to be the smallest positive zero ordinate of $`L_D`$, and put
```math
Z_D=\sum_{\gamma>0}\log(1+(T\gamma)^{-2}).
```
Here a zero of multiplicity $`m`$ occurs $`m`$ times. Take $`L=T/1000`$. We have
```math
\begin{split}
    \mathbb E_X\left|
         \log C_D+Z_D-\tfrac12\log T-S_{L,4}\right|^2&\ll1,\\
    \mathbb E_X\left(\sum_{\gamma>0}
                                     \frac1{1+(T\gamma)^2}\right)^2&\ll1.
 \end{split}                                                       \tag{13}
```

For details take $`v=4/L`$ in (5). The first inequality there and the completed logarithmic derivative imply
$`\mathcal Z(v)\ll T+|P_1(v)|`$, since $`(1+e^{-4})/4<1`$.
The primes in $`P_1(v)/L`$ have bounded mean and bounded coefficient squared sum by Hasse and
$`\sum_{p\le e^L}(\log p)/(Lp)\ll1`$. Higher powers contribute $`O(1)`$ absolutely. Apply (3) to the square of the centered prime term to obtain
$`\mathbb E_X(|P_1(v)|/L)^2\ll1`$. This gives the second bound in (13), since $`v\ge1/T`$, and makes the difference between $`\log L_D(1+v)`$ and $`P_0(v)`$ bounded in mean square by (5).

For real $`s>0`$ the paired product gives
```math
\log(L_D(1+s)/s^2)
   =\log C_D+\sum_{\gamma>0}\log(1+s^2/\gamma^2)
       -s\log(\sqrt{N_E}D/(2\pi))-\log\Gamma(1+s).
```
For $`s=v`$ or $`1/T`$ the completion terms are bounded. The two zero sums differ by $`O(v\mathcal Z(v))`$, since $`vT=4000`$ is fixed and each logarithmic difference is
$`O(v^2/(v^2+\gamma^2))`$. Now (7) and $`2\log(1/v)=2\log T+O(1)`$ give the first assertion of (13).

The centered polynomial $`S_{L,4}`$ has mean square $`O(V)`$ by (3) and (6). Thus for uniformly sampled twists,
```math
\log\big(T^2 L_D(1+1/T)\big)
                        =\tfrac12\log T+O_{\mathbb P}(\sqrt V),
```
where $`O_{\mathbb P}`$ means bounded in probability at the indicated scale. At the exact center we obtain the criterion
```math
\boxed{\displaystyle
 \frac{\log C_D}{\log T}\longrightarrow\frac12\
       \text{in probability}
       \quad\Longleftrightarrow\quad
       \Pr_X(\gamma_D\le T^{-1-\delta})\longrightarrow0
                           \ \text{for every fixed }\delta>0.}       \tag{14}
```
Indeed (13) reduces the left side to $`Z_D=o_{\mathbb P}(V)`$. A zero as on the right contributes at least $`2\delta V`$. Conversely the part of $`Z_D`$ from $`T\gamma\ge1`$ is bounded in probability by the second estimate in (13). The number with $`0<T\gamma<1`$ is also bounded in probability. The right side of (14) makes their maximum logarithmic contribution $`o_{\mathbb P}(V)`$, proving the implication. Neither RH nor exclusion of additional zeros *at* the center supplies this control on nearby positive ordinates in the proof.

## 7. The arithmetic normalization and the base coefficient

The old local component product of each twist is 16 since the twists split at the old places. The four new primes each contribute four, and the full real period is $`\Omega/\sqrt D`$, where $`\Omega=\Omega_E^+`$. Its torsion order is four. Assuming the arithmetic rank and torsion statements of the even note, set
```math
M_D=\frac{\sqrt D\,C_D}{256\,\Omega R_D}.
```
This would be the rational Tate–Shafarevich order under the additional strong formula on the twist. We can bound the real quotient independently. All twists here have $`R_D\gg T^2`$. Indeed a shortest free vector has squared length at least $`T-O(1)`$ by the elementary bound of that note, and a reduced basis gives the determinant bound. Its (11) improves the constant to $`4-o(1)`$ on a density-one subset. Consequently, with the same uniformity as (1),
```math
\mathbb E_X\!\left[F (M_D/\sqrt D)^k\right]
                                  \ll_k T^{k(k-3)/2}\nu_k(F).
```
For every fixed $`\delta>0`$, (13) and $`Z_D\ge0`$ give
```math
M_D\le \sqrt D\,T^{-3/2+\delta}
                   \quad\text{on a set of relative size }1-o(1).
```
These bounds do not use an upper bound for the arithmetic order.

For the test of the quartic note,
```math
G_Y(\xi)=\prod_{p\le Y,\ p\notin S}
        (1+p^{-1-2\theta}+(1-3/p)p^{-\theta}\xi(p)),\qquad
                      \theta=(\log Y)^{-1/2},
```
the model factor of (1) can be evaluated explicitly as $`Y\to\infty`$. Let $`C_E=L''(E,1)/2`$, $`L_S(1)=595/1152`$ and put
```math
b=\frac{k(3-k)}2,\qquad d=\frac{k(k-1)}2,\qquad
 F_p(x)=1-a_px/p+x^2/p,\qquad
 U_{p,k}(x)=1+x^2/p+(1-3/p)x\,\nu_{k,p}(\xi).
```
Here $`\nu_{k,p}(\xi)`$ is the mean of the sign. Let $`B_p(s)`$ be the unitary symmetric-square factor, with three parameters $`\alpha_p^2/p,1,\beta_p^2/p`$ for the roots $`\alpha_p,\beta_p`$ of $`x^2-a_px+p`$. Write $`B^S(s)=\prod_{p\notin S} B_p(s)`$ on its absolute convergence domain, with $`B^S(1)>0`$ by Rankin–Selberg. The product
```math
J_k=\prod_{p\notin S}U_{p,k}(1)F_p(1)^{k-1}
                              (1-1/p)^b B_p(1)^d
```
converges absolutely to a positive number. Under the base analytic assumptions stated at the start,
```math
\boxed{\displaystyle
       \nu_k(G_Y)\sim J_k
          \left(\frac{C_E}{L_S(1)}\right)^{k-1}
          \left(\frac{\prod_{p\in S}(1-1/p)}{2}\right)^b
           B^S(1)^{-d}\,
                       \theta^{k(k+1)/2-2}.}                        \tag{15}
```
This also holds for $`k=0`$, where the model law is $`\nu`$.

To verify (15), the local sign mean is
$`\tanh(\operatorname{arctanh}m_p+k\operatorname{arctanh}r_p) =(k-1)a_p/p+O_k(p^{-3/2})`$.
For $`x=p^{-\theta}`$ the log of $`U_{p,k}(x)F_p(x)^{k-1}`$ is
```math
b\,x^2/p-d\,(a_p^2/p-1)x^2/p+O_k(p^{-3/2})
```
uniformly for $`\theta\ge0`$. This proves the convergence assertion and identifies the two extracted products as $`\zeta^S(1+2\theta)^b B^S(1+2\theta)^{-d}`$, up to the absolutely convergent remainder. Their omitted tails beyond $`Y`$ tend to one since $`\theta\log Y=\sqrt{\log Y}`$. The factor $`\prod_{p\le Y,\ p\notin S} F_p(x)`$ is asymptotic to $`L_S(1)/(C_E\theta^2)`$ by the prime estimate in §5 of the quartic note. Substitution proves (15).

Thus the first moment of the central coefficient with weight $`G_Y`$ in (1) has an upper bound $`O(T/\theta)`$ for this test. The base coefficient cancels from its model factor. At $`k=2`$ it survives with exponent one in that factor. These statements about the model are exact asymptotics, whereas (1) is an upper bound. They do not identify the size of the base coefficient with a regulator. The lower estimate in (14) and any comparison with the actual orders remain open.

The companion [`incidence-character-even-moments-check.py`](../checks/incidence-character-even-moments-check.py) checks the local tilts for 57 primes, the independent completion on full residue pairs at five primes and the quadratic sieve identity on 44 supported divisors.
