# Ratios on the prescribed prime classes

Take $`A,S,\mathcal P_i,\delta,\phi`$ of [`incidence-character-transfer.md`](incidence-character-transfer.md). We use its conditional prime first moment and the simultaneous version in §6 of [`incidence-character-genus.md`](incidence-character-genus.md). In particular the assumptions include the Dedekind and elliptic Riemann hypotheses of the pinned papers, the stated elliptic rank and finiteness results, the low-rank leading formula for the arithmetic interpretation, and the two-descent computations there. We prove a passage from finite local tests to a full reciprocal elliptic $`L`$-function at a shift that may tend to zero with the conductor. This gives a single-prime ratio limit of one half, and a two-prime ratio with a pole even on the restricted family where every denominator curve has rank zero.

## 1. The two ratios

Set $`T=\log X`$ and $`L_m(v)=L(A_m,v)`$ for $`A_m=A^{(m)}`$. In one variable use the positive measure
```math
\int f\,d\nu_{1,X}=\frac1{\delta X}\sum_{q\in\mathcal P_i}
                                      (\log q)\phi(q/X) f(q).
```
For two variables take distinct nonzero labels $`i,j`$ and either the product of the two measures or the restricted pairs of (6)–(7) in the genus note. For restricted pairs the measure uses the same weights and denominator $`\delta\delta' X^2`$ with the conditional prime density $`\delta'`$ there. Denote both choices by $`\nu_{2,X}`$. Their total masses tend to one. Put
```math
m=q \text{ or }qr,\quad
  D_1(q)=\frac{L'_q(1)}{2T},\qquad
  D_2(q,r)=\frac{L'_q(1)L'_r(1)}{4T^2}.
```
Only the restricted pairs are used when we assert rank zero of $`A_{qr}`$. For $`p\notin S`$ put $`a_p=p+1-\#A(\mathbb F_p)`$ and $`\mu_p=a_p/(p+1)`$. Use
```math
\begin{split}
  L_H(v)&=\prod_{p\in S} L_p(A,v),\qquad
  L_H^\eta(v)=\prod_{p\in S} L_p(A_q,v),\\
  K_p(v)&=\frac{1+p^{-1-2v}}
               {(1+p^{-1-2v})^2-a_p^2p^{-2-2v}},\qquad
  K(v)=\prod_{p\notin S}K_p(v),\\
  C_0&=L_H^\eta(1)K(0),\qquad
  \kappa=\prod_{p\in S}(1-p^{-1}).
 \end{split}
```
The product $`K(0)>0`$ uses symmetric-square continuation. The factors at $`S`$ in $`L_H^\eta`$ are fixed since each $`q`$ twists nonsplitly at 17 and splitly at the other primes there. In particular $`L_H^\eta(1)=\eta L_H(1)`$. For the product $`qr`$ all these primes are split.

Let $`0<a<1/2`$ be fixed and take **any** real sequence
```math
(\log\log X)^{-a}\le s=s_X\le1/8,\qquad s_X\to0 .
```
Then
```math
\boxed{\begin{split}
   \int\frac{D_1}{L_q(1+s)}\,d\nu_{1,X}&\longrightarrow \frac12,\\
   s\int\frac{D_2}{L_{qr}(1+s)}\,d\nu_{2,X}
       &\longrightarrow
       \frac{\kappa C_0^2}{2L_H(1)}
                \prod_{p\notin S}(1-p^{-2})(1-\mu_p^3).
 \end{split}}                                                       \tag{1}
```
The second product is absolutely convergent and positive. The same limits hold with $`X\to\infty`$ at fixed $`s>0`$ followed by $`s\downarrow0`$.

There are precise limiting local laws after dividing each weighted measure by its mass. For the first measure the signs $`\chi_q(p)=(q/p)`$ are independent fair signs on every fixed finite set of primes outside $`S`$. For the second, take independent triples across primes. At each prime **three** signs are distributed as independent signs of common mean $`\mu_p`$ conditioned to have product $`-1`$. These three signs are
```math
\chi_q(p),\quad\chi_r(p),\quad-\chi_{qr}(p).    \tag{2}
```
Thus the limiting triple is invariant under all permutations, including when the product twist is forced to rank zero by the prescribed pairing tests.

## 2. The inputs on finite sign tests

Write $`\mathbb E_0`$ for expectation with independent signs $`\xi_p`$ of mean $`\mu_p`$ outside $`S`$, taking independent copies for each prime variable $`q,r`$. For $`d=1,2`$, the stated prime first-moment estimates give
```math
\int D_d\, g\,d\nu_{d,X}
              =C_0^d\mathbb E_0 g+O(T^{-\beta}),                    \tag{3}
```
where $`g=\chi_q(n_1)`$ or $`g=\chi_q(n_1)\chi_r(n_2)`$, the indices are at most $`\sqrt X`$ and supported outside $`S`$, and $`0<\beta<1-8/(3\pi)`$. We evaluate the same products in $`\mathbb E_0`$, so only parity of the prime exponents matters. For the restricted pairs apply the inner version at $`n_2`$ and then the outer one at $`n_1`$. The absolute outer weight is controlled by (3) at the empty index since $`D_1\ge0`$. This proves the same estimate with the two indices different. We also need the unweighted cancellation
```math
\int\chi_m(n)\,d\nu_{d,X}\ll X^{-1/2}T                  \tag{4}
```
for nonsquare $`n\le\sqrt X`$ prime to $`S`$. This is the smooth Chebotarev estimate in the same calculation. In the restricted case $`q>X`$ is outside the support of $`n`$, so the character field in the inner prime is disjoint from the moving field unramified outside $`S\cup\{q\}`$. Bounded degree and log discriminant $`O(T)`$ suffice. At square indices the integrand is one.

The finite test (3) alone gives no estimate when one sums over sufficiently many terms of a reciprocal Dirichlet series. We add two bounds. The first allows a fixed logarithmic power in the second moment of $`D_d`$. The second uses high even moments for a tail **without** that weight. Interpolation will cost only the reciprocal of the moment order in the exponent of the logarithmic loss.

## 3. The derivative weight

We claim the weak bound
```math
\|D_d\|_{L^2(\nu_{d,X})}\ll T^C              \tag{5}
```
for a fixed constant $`C`$. It suffices to treat one prime, since the restricted pair measure is bounded by a constant times the independent product. Here are details of the needed upper-tail argument.

Let $`Q_A=\sqrt{N_A}/(2\pi)`$ and
$`\Lambda_q(v)=(Q_A q)^v\Gamma(v)L_q(v)`$.
Under elliptic RH its Hadamard product at $`1+y`$ is a positive constant times
$`y\prod_{\gamma>0}(1+y^2/\gamma^2)`$ over positive ordinates with multiplicity. Indeed the order is one, the sign is odd, the central root is simple by the rank input, and the paired product has no residual exponential by the functional equation. The constant is positive by the Euler product on the far right. Consequently
```math
0<L'_q(1)\ll T L_q(1+1/T).
```
For $`e^2\le x\le X`$ put $`v_0=1+1/\log x`$. Then
```math
\begin{split}
 \log L_q(1+1/T)&\le P_q(x)+C_2(\log T+T/\log x),\\
 P_q(x)&=\sum_{p\le x,\ p\notin S}
           \frac{a_p\chi_q(p)}{p^{v_0}}\frac{\log(x/p)}{\log x}.
 \end{split}                                                        \tag{6}
```
First replace the argument on the left by $`v_0`$ at cost $`O(T/\log x)`$ by the increasing completed product. Write $`B(v)=-L'_q(v)/L_q(v)`$ with Dirichlet coefficients $`\Lambda_{L_q}(n)`$. Mellin inversion with $`x^w/(w^2\log x)`$ against $`B(v+w)`$, followed by integration from $`v_0`$ to infinity, gives
```math
\begin{split}
 \log L_q(v_0)
  &=\sum_{2\le n\le x}\frac{\Lambda_{L_q}(n)}{n^{v_0}}
        \frac{\log(x/n)}{\log x\log n}
       +\frac{B(v_0)}{\log x}\\
  &\quad+\frac1{\log x}\sum_{\rho}\int_{v_0}^{\infty}
                           \frac{x^{\rho-v}}{(v-\rho)^2}\,dv .
 \end{split}
```
The sum includes trivial zeros. For clarity, before integration the pole at zero contributes $`B(v)+B'(v)/\log x`$ and each zero contributes $`-x^{\rho-v}/((v-\rho)^2\log x)`$. For the contour shift, the real logarithmic derivative of the completed product on $`\Re v=3`$ gives $`O(\log(q(2+|t|)))`$ zeros of ordinate within one of $`t`$, by the absolutely convergent Euler derivative and Stirling's bound. Choose heights tending to infinity a distance $`\gg1/\log(q(2+|t|))`$ from the ordinates. Subtracting the completed logarithmic derivative at $`3+it`$ bounds $`B`$ on each fixed strip at those heights by $`O_{\rm strip}(\log^2(q(2+|t|)))`$, since distant terms have a squared denominator. This kills the horizontal integrals. On vertical lines with $`\Re(v+w)`$ a negative half-integer the functional equation and Stirling give $`O(\log(q(2+|v+w|)))`$, enough to send them to the left. The integrated zero sums are absolutely convergent by those counts.

For the nontrivial zeros set
$`F=\sum_\rho\Re (v_0-\rho)^{-1}\ge0`$.
The completed product gives $`B(v_0)=\log(Q_A q)+\Gamma'(v_0)/\Gamma(v_0)-F`$. The nontrivial zeros in the last term contribute in absolute value at most
```math
\frac{e^{-1}}{(\log x)^2}\sum_{\rho}\frac1{|v_0-\rho|^2}
                        =\frac{e^{-1} F}{\log x}.
```
The trivial zeros give $`O(1)`$. Prime powers of exponent at least two in the finite sum cost $`O(1+\sum_{p\le x}1/p)=O(\log T)`$ by the local bounds, proving (6).

Take $`C_1\log T\le V\le 2T`$, and choose $`x=\exp(B_0 T/V)`$ with a sufficiently large fixed $`B_0`$, then $`C_1`$ sufficiently large depending on it. This lies in the range of (6). The event $`\log L_q(1+1/T)\ge V`$ implies $`P_q(x)\ge V/2`$. No larger range of $`V`$ is needed since convexity from the functional equation gives $`L_q(1+1/T)\ll X`$. For $`k=\lfloor V/(100 B_0)\rfloor`$ we have $`x^{2k}\le X^{1/50}`$. Pairing prime indices whose product is square, and using (4) for the rest, gives
```math
\int |P_q(x)|^{2k}\,d\nu_{1,X}
          \ll (C_3 k\log T)^k + X^{-1/2}T(4\sqrt x)^{2k}.
```
Indeed the sum of squared coefficients is at most $`4\sum_{p\le x}p^{-1}`$ and there are at most $`(2k)^k`$ pairings. The last term is $`O(1)`$ since $`k\log x\le T/100`$ and $`k\le 2T/(100B_0)`$. Markov's inequality bounds the measure of the event by
```math
\ll \left(\frac{C_4\log T}{B_0 V}\right)^k
                   \ll e^{-4V}
```
on increasing $`C_1`$ if necessary. Integration in $`V`$, using the bounded total mass below $`C_1\log T`$, proves (5).

## 4. Replacing the reciprocal by a short sum

Write $`L_m^S`$ with the factors at $`S`$ removed. Its reciprocal has coefficients $`b(n)\chi_m(n)`$, where $`b`$ is multiplicative, supported off $`S`$, and
```math
b(p)=-a_p,\quad b(p^2)=p,\quad b(p^j)=0 \quad(j>2).
```
This is valid at primes dividing $`m`$ too, since the twisted curve there has additive reduction. In particular $`|b(n)|\le\sqrt n\,\tau(n)`$.

Keep $`(\log T)^{-a}\le s\le1/8`$ and take
```math
k=\lceil B_\ast/s\rceil,\quad \xi=1/(100k),\quad H=X^{\xi/2},
       \qquad N=T^{\beta/2},
```
where $`B_\ast`$ will be a sufficiently large fixed constant. We first have uniformly in the admitted $`m`$
```math
\frac1{L_m^S(1+s)}
        =\sum_{n\le X^\xi}\frac{b(n)\chi_m(n)}{n^{1+s}} e^{-n/H}
                           +O(\exp(-c\xi s T)).                      \tag{7}
```
To see the uniformity for shrinking $`s`$, take the analytic logarithm from the right. On $`\Re v\ge1+s/2`$ it satisfies
```math
|\log L_m(v)|\ll s^{-1}
                   (T+\log(2+|\Im v|))^{1-c_0 s}
```
for an absolute $`c_0>0`$, with $`A`$ fixed. Indeed take discs about $`3+it`$. The log exists by RH. On radius $`2-s/8`$ its real part is $`O(T+\log(2+|t|))`$ from above by convexity and $`m\le4X^2`$. Borel–Carathéodory bounds its modulus on radius $`2-s/4`$ at cost $`O(1/s)`$, with bounded central value by the Euler series. The log is bounded on radius $`1/2`$, so the three circles theorem gives the estimate on radius $`2-s/2`$. The interpolation weight on the inner circle is $`\gg s`$. Values to the right of the discs are already bounded. The factors at $`S`$ cost a bounded amount.

Mellin inversion of the exponential and a shift of the gamma integral from $`\Re w=1`$ to $`-s/2`$ cross only $`w=0`$. The new line costs at most
```math
\ll H^{-s/2}\exp\!\left(O(s^{-1}T^{1-c_0 s})\right)
                   \exp\!\left(O(s^{-1}\log(2/s))\right).
```
For the second exponential one can absorb $`O(s^{-1}\log(2+|\Im w|))`$ against half the gamma decay and allow $`O(1/s)`$ for the pole nearby. Both exponents are $`o(\xi s T)`$ since $`\xi\asymp s`$ and $`s\log T/\log(2/s)\to\infty`$. The tail beyond $`X^\xi=H^2`$ is exponentially smaller by the divisor bound. This proves (7).

Write $`R`$ for the sum in (7) over $`n>N`$. Then
```math
\begin{split}
   \int |R|^{2k}\,d\nu_{d,X}
      &\ll N^{-ks}\prod_{p\notin S}\cosh(4k p^{-1/2-s/2})
            +X^{-1/2}T(C_5 X^{\xi/2}T)^{2k}\\
      &\ll N^{-ks}\exp(C_6 k^2\log(2/s))+X^{-1/3}.                  \tag{8}
 \end{split}
```
Indeed all tested indices are at most $`X^{2k\xi}`$. For square products take absolute values and pull out $`n^{-s/2}\le N^{-s/2}`$ from every term. After extending to all indices, the local factor is bounded by the even part of $`(1+t)^{4k}`$ at $`t=p^{-1/2-s/2}`$ by $`|a_p|\le2\sqrt p`$. This is at most $`\cosh(4kt)`$. Now use $`\log\cosh u\le u^2/2`$ and $`\sum_p p^{-1-s}\le\log\zeta(1+s)`$. For nonsquare products (4) applies termwise and $`\sum_{n\le M}\tau(n)/\sqrt n\ll \sqrt M\log(2M)`$. The error bound uses $`k\log T=o(T)`$.

By (3), (5) and interpolation,
```math
\|D_d\|_{2k/(2k-1)}
         \le \|D_d\|_1^{1-1/k}\|D_d\|_2^{1/k}\ll T^{C/k}.
```
Thus $`\int D_d|R|\,d\nu_{d,X}`$ is bounded by
```math
\ll T^{C/k}\left(N^{-s/2}
                  \exp(C_7 k\log(2/s))+X^{-1/(6k)}\right)
                      \ll \exp(-c_1s\log T).
```
For the last step first choose $`B_\ast`$ with $`C/B_\ast<\beta/8`$, then use $`s^2\log T/\log(2/s)\to\infty`$, where $`a<1/2`$ is used. Removing the exponential cutoff at $`n\le N`$ costs $`O(N^{3/2}\log(2N)/H)`$. We have proved
```math
\int D_d\left|\frac1{L_m^S(1+s)}
               -\sum_{n\le N}\frac{b(n)\chi_m(n)}{n^{1+s}}\right|
               d\nu_{d,X}\ll \exp(-c_1s\log T).                      \tag{9}
```
The estimates also apply at any sufficiently small fixed positive shift.

## 5. Evaluation and local distribution

For short write
```math
\lambda=1/p,\qquad z=p^{-s},\qquad F_p(v)=1-\lambda a_p v+\lambda v^2.
```
Let $`\xi_{1,p},\ldots,\xi_{d,p}`$ be the independent signs of §2 and $`e_p=\prod_j\xi_{j,p}`$. For any fixed product of local tests $`g=\prod g_p`$, with all but finitely many $`g_p=1`$, (9) gives
```math
\int \frac{D_d\,g}{L_m(1+s)}\,d\nu_{d,X}
    = \frac{C_0^d}{L_{H,d}(1+s)}
            \prod_{p\notin S}\mathbb E_0[g_p F_p(z e_p)]
                   +O_g(\exp(-c_{\ast}s\log T)),                         \tag{10}
```
where $`L_{H,1}=L_H^\eta,\ L_{H,2}=L_H`$. Here tests on the left are evaluated on the actual prime signs. To justify this, expand $`g`$ in sign monomials. On the short polynomial in (9), (3) applies with the indices multiplied by at most a fixed factor. Its summed error is $`O_g(T^{-\beta}\sqrt N\log(2N))`$. In the resulting expectation extend the polynomial back to all indices. The cost is
$`O_g(N^{-s/2}\exp(O(\log(2/s))))`$, by the absolute series **after averaging** at shift $`s/2`$. Indeed at untested primes the local absolute sum is
```math
1+\lambda |a_p|\,|\mu_p|^d p^{-s/2}+\lambda p^{-s}
                     =1+O(p^{-1-s/2}).
```
These bounds prove (10).

We will use a growing version of (10). Put
```math
Y=\log T,\qquad \theta=(\log Y)^{-1/2}.
```
For $`s=\theta`$, permit tests supported at $`p\le Y`$ with each local sum of absolute monomial coefficients at most four. The total coefficient cost $`4^{\pi(Y)}=\exp(O(Y/\log Y))`$ is $`\exp(o(s\log T))`$ and all extra indices are at most $`\exp(O(Y))`$, still admissible in (3) after multiplication by $`N`$. For each monomial, the absolute series bound above requires at worst an extra $`\prod_{p\le Y}(1+O(p^{-1/2}))=\exp(O(\sqrt Y))`$, also $`\exp(o(s\log T))`$. Thus (10) holds uniformly for these tests with possibly smaller $`c_{\ast}>0`$.

For $`g=1`$ the local expectations in (10) are
```math
G_d=1+\lambda z^2-\lambda a_p z\mu_p^d.
```
Let $`Z(v)=\zeta^S(v)`$. For $`d=1`$ factor
```math
G_1=\frac{1-\lambda z}{1-\lambda z^2}\,K_p(s/2)^{-1} R_p(s).
```
The residual $`R_p=1+O(p^{-2})`$ uniformly for $`0\le z\le1`$, with $`R_p(0)=1`$. Indeed both $`G_1`$ and the displayed principal factor equal $`1+\lambda z^2-\lambda^2 a_p^2 z+O(p^{-2})`$, and at $`z=1`$ they equal $`K_p(0)^{-1}`$. By Hasse the factors are positive and bounded below. Therefore
```math
\prod_{p\notin S}G_1
        =\frac{Z(1+2s)}{Z(1+s) K(s/2)}\prod_{p\notin S}R_p(s)
                        \longrightarrow \frac{1}{2K(0)} .
```
For $`d=2`$ extract $`Z(1+2s)`$. The remaining local factors $`(1-\lambda z^2)G_2=1+O(p^{-3/2})`$ tend to $`(1-\lambda^2)(1-\mu_p^3)`$. Since $`Z(1+w)\sim\kappa/w`$, these evaluations prove (1).

For fixed tests, divide by the empty test in (10) and take $`s\to0`$. At each tested prime one obtains the bias $`F_p(e_p)=(1+\lambda)(1-\mu_p e_p)`$. With one sign this cancels the original bias $`1+\mu_p\xi_{1,p}`$ up to a constant. With two signs it supplies the third bias $`1+\mu_p(-\xi_{1,p}\xi_{2,p})`$ under the product constraint. This proves (2).

## 6. Extracting the rank-two coefficient from the two field signs

Here take the **restricted** pairs. Write $`F=K_{qr}=\mathbb Q(\sqrt{qr})`$. For a curve $`J`$ over $`F`$ use the arithmetic mass
```math
W(J/F)=R(J/F)\#\operatorname{Sha}(J/F)/\sqrt{qr}
```
with the regulator convention of the genus note. Take expectation $`\mathbb E_W`$ under the measure $`W(A_q/F)d\nu_{2,X}`$ divided by its own total mass. By (9) of that note and the rank-one formula,
```math
W(A_q/F)=16U(q)U(r),\qquad D_2=(V_A/(2T))^2 U(q)U(r),
        \qquad U(q)=R_q h_q^\circ/\sqrt q
```
where $`h_m^\circ`$ is the odd part of $`\#\operatorname{Sha}(A_m/\mathbb Q)`$, $`R_q`$ is the rational regulator and $`V_A=\Omega_A\prod c_p(A)`$. Thus this is exactly the normalized $`D_2`$ measure.

For $`s=\theta`$ of §5, let
```math
\begin{split}
       B_j&=\prod_{p\le Y,\ p\notin S}(1-p^{-s}e_{j,p}),\\
       (e_{1,p},e_{2,p},e_{3,p})
         &=\big(\chi_q(p),\,\chi_r(p),\,-\chi_{qr}(p)\big).
 \end{split}
```
All factors are positive. The third sign is defined prime by prime, without asserting that it comes from a single global quadratic character. Then for $`C_A=L''(A,1)/2`$,
```math
\boxed{\displaystyle
       s^4\,\mathbb E_W\!\left[\frac{B_1B_j}{L_{qr}(1+s)}\right]
          \ \longrightarrow\
           c_j\,\frac{L_H(1)^2 Z(2)^2}{\kappa^2 C_A^3},
                \qquad c_2=\frac{16}{3},\quad c_3=6 .}               \tag{11}
```
This also holds for independent pairs if $`W`$ is replaced by $`U(q)U(r)`$. The constants in (11) differ even though each **fixed** number of the local triples becomes exchangeable under (2). In particular exchangeability cannot be applied directly to these growing products.

To prove (11), fix $`p\notin S`$ and abbreviate $`z=p^{-s}`$, $`\mu=\mu_p`$. With independent signs $`\xi,\upsilon`$ of mean $`\mu`$, put $`e_1=\xi,e_2=\upsilon,e_3=-\xi\upsilon`$ and
```math
M_j=\mathbb E_0[(1-z e_1)(1-z e_j)F_p(z\xi\upsilon)].
```
The exact formulas are
```math
\begin{split}
 M_2&=(1+\lambda z^2)(1-z\mu)^2-\lambda a_p z(\mu-z)^2,\\
 M_3&=(1+\lambda z^2)(1-(z+z^2)\mu+z\mu^2)
                  -\lambda a_p z(\mu^2-(z+z^2)\mu+z).
 \end{split}
```
At $`z=1`$ either pair of tests forces **all three signs** to be negative. In both cases
```math
M_j=(1+\lambda)(1-\mu)^3
                                      =F_p(1)^3/(1+\lambda)^2.       \tag{12}
```

Use $`P_k=K_p(ks/2)/(1-\lambda z^k)`$, so $`P_k=1+\lambda^2 a_p^2 z^k+O(p^{-2})`$ uniformly. Take the two principal factors
```math
\begin{split}
 Q_2&=F_p(z)^2 F_p(z^3)(1-\lambda z^2)(1-\lambda z^6)(P_2/P_4)^2,\\
 Q_3&=F_p(z) F_p(z^2)^2 (1-\lambda z^4)^2 P_1P_2/(P_3P_4).
 \end{split}
```
Then $`M_j/Q_j=1+O(p^{-3/2})`$ uniformly in $`0\le z\le1`$. Indeed both $`M_2,Q_2`$ expand up to this error as
```math
1+\lambda z^2-\lambda a_p(2z+z^3)
                                          +3\lambda^2 a_p^2 z^2 ,
```
and both $`M_3,Q_3`$ as
```math
1+\lambda z^2-\lambda a_p(z+2z^2)
                              +\lambda^2 a_p^2(z+z^2+z^3).
```
The denominators are bounded below by Hasse. At $`z=1`$ both residual factors equal $`(1-\lambda^2)^{-2}`$ by (12).

The growing version of (10) uses $`M_j`$ through $`Y`$, then $`G_2`$. The tail of $`G_2`$ is $`1+o(1)`$ by absolute comparison with $`\sum_{n>Y}(n^{-1-2s}+n^{-3/2})=o(1)`$. The products of the $`Q_j`$ through $`Y`$ can be extended to infinity at relative cost $`o(1)`$. All terms $`O(p^{-1-s})`$ in the logs have negligible tails as $`s=(\log Y)^{-1/2}`$. For the linear prime terms from $`F_p(z^k)`$ use (11) of the transfer note,
$`\sum_{p\le t,\ p\notin S}a_p\log p\ll t\log^4(2t)`$ under elliptic RH. Partial summation bounds the tails at shifts $`ks`$, $`1\le k\le3`$, by $`O(e^{-\sqrt{\log Y}}(\log Y)^5)`$. It also identifies the products with $`L^S(A,1+ks)^{-1}`$, by convergence on the right of the central line from the absolutely convergent region.

Write $`Z_k=Z(1+ks), J_k=Z_k K(ks/2)`$ and $`L_k=L^S(A,1+ks)`$. Hence the local products in (10) for $`j=2,3`$, respectively, are asymptotic to
```math
\frac{Z(2)^2}{L_1^2 L_3 Z_2 Z_6}\left(\frac{J_2}{J_4}\right)^2 ,
          \qquad
          \frac{Z(2)^2}{L_1 L_2^2 Z_4^2}\frac{J_1 J_2}{J_3 J_4}.
```
Use $`L_k\sim C_A k^2 s^2/L_H(1)`$, $`Z_k\sim\kappa/(ks)`$ and $`J_k\sim\kappa K(0)/(ks)`$. Dividing (10) by (3) at the empty test leaves the factor $`1/L_H(1+s)`$. The two numerical multipliers are therefore $`(2\cdot6/9)(4/2)^2=16/3`$ and $`(4^2/2^4)(3\cdot4/2)=6`$, proving (11).

## 7. What is arithmetic in the comparison

There is a finite positive form of (11). In that limit replace $`1/L_{qr}(1+s)`$ by
```math
\frac{1}{L_H(1+s)}
    \prod_{p\le Y,\ p\notin S}\left(1-\frac{a_p\chi_{qr}(p)}{p^{1+s}}
                                                     +\frac1{p^{1+2s}}\right).
                                                                    \tag{13}
```
The limit is unchanged. Indeed the total absolute coefficient sum after multiplying by $`B_1 B_j`$ is at most $`4^{\pi(Y)}\exp(O(\sqrt Y))=T^{o(1)}`$. Reduce each sign exponent modulo two. Then (3) computes the product of the $`M_j`$ up to $`Y`$ with error $`O(T^{-\beta+o(1)})`$. This suffices by §6. Thus one may compute either limit with only the rank-one arithmetic masses, the prime signs and the finite reduction factors. The reciprocal estimate (9) also gives the actual shifted denominator in (11), a stronger assertion.

At an individual restricted pair the center is already arithmetic by the rank-zero formula,
```math
L_{qr}(1)=\frac{16V_A h_{qr}^\circ}{\sqrt{qr}},
       \qquad
     \frac{U(q)U(r)}{L_{qr}(1)}
          =\frac{R_A h_A}{16V_A}\,
                      \frac{W(A_q/F)}{W(A/F)}.                      \tag{14}
```
Indeed the two new prime component numbers are four, the fixed ones have no change, the torsion denominator is sixteen, and the two-primary order for $`A_{qr}`$ is sixteen by §2 of the genus note. The second identity follows from (9) there.

The order of limits matters. With $`X`$ fixed and sufficiently large, every summand of $`s D_2/L_{qr}(1+s)`$ on restricted pairs tends to zero at $`s=0`$, whereas the second limit of (1) is positive. Likewise $`D_1/L_q(1+s)\sim 1/(2Ts)`$ for each admitted $`q`$. So the comparison (14) does not by itself evaluate the right side of (11) in terms of $`R_A h_A`$. The rank-two leading coefficient formula $`C_A=V_A R_A h_A/16`$ still requires an independent comparison. No high-rank arithmetic normalization has been assumed in (1) or (11).

The companion script [`incidence-character-ratios-check.py`](../checks/incidence-character-ratios-check.py) checks the local expectations, the leading expansions and the constants in (1) and (11) by rational arithmetic.
