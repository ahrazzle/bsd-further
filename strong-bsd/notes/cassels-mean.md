# Real twist weights and finite Selmer conditions to the right of the center

Proof attempt. The arithmetic input is the proposed fixed-precision law of [`cassels-density.md`](cassels-density.md). For the analytic part I use the quadratic large-sieve consequence (2) of [`progression-average.md`](progression-average.md) and the usual modularity and symmetric-square inputs in [`prime-spectrum.md`](prime-spectrum.md). I have not independently verified the source inputs. This argument treats an iterated boundary limit. It does not show that the two limits commute.

## 1. Statement

Use the setup of the density note with $`c=1`$, and write $`\mathbb E_X`$ for the uniform average on $`\mathcal F_1(X)`$. Let $`\mathcal B`$ be a condition on the matrix at any **fixed** precision in that note, with limiting probability $`\pi_{\mathcal B}`$. It may also be an event specified by the successive spaces and pairings through a fixed number of steps, for example a specified terminating path for the two-primary group. Write $`\chi_d(n)=(d/n)`$ using the Kronecker symbol. Let $`g`$ be any bounded function of finitely many of the local signs $`\chi_d(p)`$, including zero at ramification.

Define independent random variables $`x_p`$ by
```math
x_p=1\quad(p\mid H),\qquad
 \Pr(x_p=0)=1-\beta_p,\quad \Pr(x_p=\pm1)=\beta_p/2
                     \quad(p\nmid H),
 \qquad
 \beta_p=\begin{cases}p/(p+1)&p\in\mathcal P,\\1&\text{otherwise}.\end{cases}
```
In the middle formula the probability is for each sign separately. Write $`x(n)=\prod_p x_p^{v_p(n)}`$ with $`0^0=1`$. For $`\Re s>1`$ set
```math
\mathcal A(s)=\sum_{n\ge1} a_n(A)x(n)n^{-s}.
```
Convergence here is in mean square, as shown below. The proposed limit is
```math
\lim_{X\to\infty}\mathbb E_X
        \mathbf1_{\mathcal B}g(\chi_d)L(A_d,s)
       =\pi_{\mathcal B}\,\mathbb E\big[g(x)\mathcal A(s)\big].     \tag{1}
```
The analogous limit holds for $`L(A_d,s)\overline{L(A_d,t)}`$ with the product of the model series for any $`\Re s,\Re t>1`$. The convergences are uniform on compact subsets there. Thus even the second moment at fixed points strictly right of the center is asymptotically unchanged by selecting a positive-probability Selmer condition.

## 2. Finite sign laws

The density note already gives (4) there for divisibility of any fixed collection of primes. Conditional on those statuses, the nonzero signs at the tested primes outside $`H`$ are uniform independently of one another and of $`\mathcal B`$. To see this, remove the fixed product of primes required to divide $`d`$ for counting purposes and use (3) of the density note with the modulus enlarged by every tested prime. Count the remaining unit residue classes for the quotient. The only discriminant restriction factors through $`H`$, so the new residues are uniform independently. Multiplication by the fixed removed product at an unramified tested prime merely permutes the unit residues.

For independence of $`\mathcal B`$, keep the original integer $`d`$ in the prime-pair orbit proof. Require every candidate prime to be 1 modulo this enlarged modulus. The limiting hit laws on the new primes still follow from the same counting argument just given, conditional on all the finite divisibility and sign data. Flipping any pair preserves these data. Thus the finite tree and cutoff argument applies in each such class, even if some tested primes divide $`d`$. This proves (1) and its product version for arbitrary fixed truncations of the series.

## 3. A uniform bound for short sums on the thin family

Put $`z=X^{1/12}`$ and let $`\mathcal Q`$ be the primes outside $`\mathcal P`$, including those dividing $`H`$. Every $`d`$ in our family avoids $`\mathcal Q`$. For coefficients $`b_n`$ supported on $`n\le 2z`$ we will use
```math
\mathbb E_X\left|\sum_{n\le2z} b_n \chi_d(n)\right|^2
 \ll \sum_{\substack{n,l\le2z\\nl\ {\rm square}}}|b_n b_l|
       +\frac{z^2(\log X)^{2/3}}{X}
                              \left(\sum_{n\le2z} n|b_n|\right)^2. \tag{2}
```
This avoids losing a factor $`(\log X)^{2/3}`$ in the first term when restricting to the thin family.

Here is the sieve proof. In this paragraph restrict all sieve indices to squarefree products of primes in $`\mathcal Q`$ at most $`z`$ in total size. Put
```math
G(z)=\sum_{r\le z}\frac1{\varphi(r)}
                        \gg (\log z)^{2/3}.
```
Indeed $`1/\varphi(r)\ge1/r`$ and the proof of (1),(2) of the density note for the complement prime set gives exponent $`2/3`$, by dividing the all-prime squarefree Euler product by the one there. Choose real weights $`\lambda_e`$ by
```math
\sum_{r\mid e,\ e\le z}\frac{\lambda_e}{e}
                      =\frac{\mu(r)}{G(z)\varphi(r)}
                             \qquad(r\le z),
```
where the sum is over $`e`$ for each fixed $`r`$. Inversion gives $`\lambda_1=1`$ and
```math
|\lambda_e|=\frac{e}{\varphi(e)G(z)}
              \sum_{\substack{l\le z/e\\(l,e)=1}}\frac1{\varphi(l)}
                  \le 1 .
```
For the inequality include all products of the indicated $`l`$ with divisors of $`e`$ in $`G(z)`$. Expanding the gcd in the lcm denominator as a divisor sum of $`\varphi`$ gives
```math
\sum_{e,f\le z}\frac{\lambda_e\lambda_f}{[e,f]}
            =\sum_{r\le z}\varphi(r)
                  \left(\sum_{r\mid e}\frac{\lambda_e}{e}\right)^2
            =\frac1{G(z)} .
```
Consequently $`W(d)=(\sum_{e\mid d}\lambda_e)^2`$ majorizes the family indicator among **all** integers $`1\le d\le X`$ and its total mass is $`X/G(z)+O(z^2)`$.

Expand the squared short sum with this nonnegative majorant, extending the signs to all positive numerators by the Kronecker convention. Square products $`nl`$ cost at most the total majorant mass per pair. If $`nl`$ is nonsquare, on multiples of any $`[e,f]`$ the sum of $`(d/(nl))`$ is zero or a constant times an incomplete sum of a nonprincipal periodic character of period at most $`8nl`$. Thus the bound per pair is $`O(z^2nl)`$ by complete periods. Divide by (3) of the density note to obtain (2).

## 4. Mean-square approximation

On a compact subset of $`\Re s>1`$ take $`\epsilon_0>0`$ with $`\Re s\ge1+\epsilon_0`$. For coefficients of the form $`b_n=a_n(A)n^{-s}`$ times any uniformly bounded cutoff, use $`|a_n|\le\sqrt n\,\tau(n)`$. The error term of (2) is $`O(X^{-1}z^{5+o(1)}(\log X)^{2/3})=o(1)`$. The first term is bounded by a convergent double sum with tail tending to zero. Indeed writing $`n=uv^2,l=uw^2`$ with $`u`$ squarefree and using the divisor bound with exponent $`\epsilon_0/2`$ gives the majorant
```math
\sum_{u,v,w\ge1}
                    u^{-1-\epsilon_0}(vw)^{-1-\epsilon_0}<\infty .
```
For the model expectation it suffices that $`nl`$ be square **off** the fixed support of $`H`$, since signs there are deterministic. Removing the factors on $`H`$ introduces only finitely many convergent geometric series. This proves mean-square convergence of the model.

To approximate the actual $`L`$-function take a smooth compactly supported cutoff $`W_0`$ equal to one near zero, supported on $`[0,2]`$. Its Mellin transform has one simple pole of residue one at zero and rapid vertical decay on fixed strips away from the pole, by integrating the derivative. Mellin inversion, initially to the right of absolute convergence, and a shift to $`\Re(s+v)=1+\rho`$, $`0<\rho<\min(\epsilon_0,1/4)`$, give
```math
\sum_{n\ge1}a_n(A)\chi_d(n)n^{-s}W_0(n/z)-L(A_d,s)
   =\frac1{2\pi i}\int_{\Re v=1+\rho-\Re s}
                    \widehat W_0(v) z^v L(A_d,s+v)\,dv .
```
Here $`d\equiv1\bmod8`$ is squarefree and prime to the conductor, so the twist series has these coefficients. The quadratic large-sieve estimate in [`progression-average.md`](progression-average.md) (2), with trivial auxiliary character and translated from unitary normalization, bounds the second moment over unrestricted squarefree indices up to $`X`$ at $`1+\rho+it`$ by $`O_{\rho,\eta}(X^{1+\eta}(1+|t|)^C)`$ for each $`\eta>0`$, keeping the fixed coprimality. The chosen positive discriminants are included in that bound. Minkowski therefore bounds the root mean square of the right side in our family by
```math
O\big(z^{\rho-\epsilon_0} X^{\eta/2}(\log X)^{1/3}\big)
                         =o(1)
```
for sufficiently small $`\eta`$. Together with (2) this yields uniform mean-square approximation by a fixed initial segment, taking $`X`$ to infinity and then the segment length to infinity. Section 2 and Cauchy–Schwarz now prove (1) and its product version.

## 5. An iterated real boundary value

For $`p\nmid H`$ let $`K_p(s)`$ be the even part of the local Euler series for $`A`$ at $`s`$ in the classical normalization. Put
```math
\mu_p(s)=\frac{a_p p^{-s}}{1+p^{1-2s}},\qquad
 D_p(s)=1-\beta_p+\beta_p K_p(s),\qquad
 R_p=\frac{D_p(1)}{\beta_p K_p(1)}.
```
Here $`K_p(1)`$ is $`K_p(0)`$ in the shifted coordinate of [`selmer-sign-trace.md`](selmer-sign-trace.md). The odd part of the local Euler series is $`K_p(s)\mu_p(s)`$. Thus for real $`s>1`$,
```math
M(s)=\mathbb E\mathcal A(s)
    =\prod_{p\mid H}L_p(A,s)\prod_{p\nmid H}K_p(s)
                      \prod_{p\nmid H}\frac{D_p(s)}{K_p(s)} ,
 \quad
 \frac{\mathbb E[x(l)\mathcal A(s)]}{M(s)}
     =\prod_{p\mid l}\frac{\beta_p K_p(s)\mu_p(s)}{D_p(s)}          \tag{3}
```
for squarefree $`l`$ prime to $`H`$. The model series and the finite-prime expectations can be multiplied by absolute convergence of the even subseries at $`s>1`$. The middle product of $`M(s)`$ has a finite positive boundary value at one by the symmetric-square identity used in the sign trace note. The last product converges uniformly down to one since $`K_p(s)=1+O(p^{-1})`$ and $`1-\beta_p\le1/p`$. The finitely many other factors are positive there. Hence $`M(1+)>0`$.

Assume $`\pi_{\mathcal B}>0`$. For a bounded test $`g`$ of the signs define
```math
\mathcal J_{\mathcal B}(g)=
       \lim_{s\downarrow1}\lim_{X\to\infty}
         \frac{\mathbb E_X\mathbf1_{\mathcal B}L(A_d,s)g(\chi_d)}
              {\mathbb E_X\mathbf1_{\mathcal B}L(A_d,s)} .
```
For every finite sign test these limits exist by (1) and its extension by linearity to functions of signs and their squares, using the local Euler calculation in (3). In particular
```math
\mathcal J_{\mathcal B}\left(
             \chi_d(l)\prod_{p\mid l}R_p\right)
                  =\prod_{p\mid l}\frac{a_p}{p+1}.                \tag{4}
```
For $`p\notin\mathcal P`$ outside $`H`$ the correction is 1. For $`p\in\mathcal P`$ it is $`1+1/(pK_p(1))`$, requiring only $`a_p^2`$. We do not assume nonnegativity of $`L(A_d,s)`$ for $`1<s<3/2`$. The extension to an infinite series in §6 is made first at fixed $`s>1`$.

## 6. The original leading term after selecting a path

Take $`r=\operatorname{ord}_{s=1}L(A,s)`$, $`Q_A=\sqrt{N_A}/(2\pi)`$. Use the test of [`prime-spectrum.md`](prime-spectrum.md) §4 with the correction in (4). Explicitly form multiplicative $`b_n(d)`$ from the original coefficients on $`H`$ and, elsewhere, by
```math
\sum_{j\ge0} b_{p^j}(d)y^j
  =\frac{1+(p+1)R_p\chi_d(p)y+py^2}
          {(1-\alpha_p^2y^2)(1-\alpha_p'^2y^2)}
```
where $`\alpha_p,\alpha'_p`$ are the roots of $`T^2-a_pT+p`$. Put
```math
W_r(y)=\frac1{r!}\int_y^\infty e^{-v}\log^r(v/y)\,dv,\qquad
  \mathcal F(d)=2\sum_{n\ge1}\frac{b_n(d)}n W_r(n/Q_A).
```
Then
```math
\boxed{\displaystyle
            \mathcal J_{\mathcal B}(\mathcal F)
                         =\frac{L^{(r)}(A,1)}{r!}.}                \tag{5}
```
Indeed (4) replaces $`(p+1)R_p\chi_d(p)`$ by $`a_p`$ simultaneously at the distinct primes occurring to odd exponents, by linearity and the squarefree product calculation. The numerator after that replacement cancels one quadratic factor in the denominator and leaves the original Euler series, giving $`a_n(A)`$ for every $`n`$. The completed Mellin identity in the prime spectrum note then gives (5).

For convergence, the $`b_n(d)`$ are uniformly bounded by a fixed power of $`n`$ by their local formulas, whereas $`W_r(n/Q_A)`$ decreases exponentially. At fixed $`s>1`$ the second moment from §1 justifies the infinite sum in the first limit. For the second limit, in the model the ratios of the local signed moments in (3) have absolute value at most one since a real Euler factor at each sign is positive for $`s\ge1`$. The normalized expectations of the individual $`b_n`$ are therefore bounded by the same type of polynomial majorant uniformly down to one. This justifies the remaining limit.

The condition $`\mathcal B`$ may specify any fixed terminating pattern of the two-primary group, or the intervening subspaces and pairings, of positive limiting probability. This supplies an iterated boundary interpretation on each of those subfamilies. For odd root number every central value in the family is zero, since the twists are positive and split at the bad primes. Thus the positive limit of the denominator **before normalization** as $`s\downarrow1`$ after $`X\to\infty`$ cannot be obtained by interchanging the limits in that case. For even root number a separate critical-point argument would be needed to put rank-zero arithmetic weights directly in (5). No comparison to the original regulator or Sha order has been proved.
