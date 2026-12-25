# Exact means of growing central Taylor coefficients on the four-prime family

Let $`E,\mathcal D(X),\chi_D,F_Y,\theta,C_E`$ and the analytic inputs be as in [`incidence-character-even-shift.md`](incidence-character-even-shift.md), called the shift note. Use RH for the twists and their even functional-equation sign. The sign follows from the positive root number of $`E`$ since $`D`$ is positive and a square at the conductor primes. We use no leading coefficient formula on the twists. An assumption of analytic rank two on the twists is needed only for the interpretation (4). As in the shift note, use RH and analytic rank two on the base for the specialization with $`Y\to\infty`$.

Write $`T=\log X,\ V=\log T,\ Q_D=\sqrt{N_E}D/(2\pi)`$, where $`N_E`$ is the base conductor. Define
```math
\begin{split}
    \Xi_D(z)&=Q_D^z\Gamma(1+z)L(E_D,1+z),\\
    B_{n,D}&=\frac{(2n-1)!}{2(4T)^{2n-1}}\,[z^{2n}]\Xi_D(z),\\
    H_D(z)&=e^{-4Tz}\Xi_D(z).
 \end{split}                                                       \tag{1}
```
Here $`[z^m]`$ denotes the Taylor coefficient at zero. In this note $`H_D`$ denotes an analytic function, separate from the height notation in the even note.

## 1. A limit at the center

Let $`n=n(X)`$ be any integer tending to infinity with $`n=o(T)`$. Put $`m=2n,\ s=m/(4T)`$. For every fixed real $`k>0`$, put $`d=k(k-1)/2,\ h=k(k+1)/2`$. Then
```math
\boxed{\displaystyle
       \lim_{Y\to\infty}\lim_{X\to\infty}
       \frac{s^d}{\theta^h}\mathbb E_X[F_Y(\chi_D) B_{n,D}^k]
                    =C_E^k .}                                     \tag{2}
```
In particular $`\mathbb E_X[F_Y B_{n,D}]/\theta`$ recovers $`C_E`$ using only derivatives at the center. There is no exceptional subfamily in this result.

We also prove the first correction when comparing the coefficients to values off the center. For every nonnegative fixed finite sign test $`F`$ with $`\nu(F)>0`$, in the notation of the shift note,
```math
\boxed{\displaystyle
       \frac{\mathbb E_X[F B_{n,D}^k]}
            {\mathbb E_X[F(H_D(s)/s)^k]}
                =1-\frac{k(k-1)(k-4)}{8m}+o_{k,F}(1/m).}          \tag{3}
```
Both means are over the actual prime tuples. This is a relative expansion between the two means. The shift theorem itself gives no rate for the difference from its limiting Euler product. In particular one must retain the bounded conductor correction and gamma factor in $`H_D`$ when using (3).

For a twist of rank two in the analytic sense, set $`C_D=L''(E_D,1)/2`$ and let $`1+i\gamma`$ be the nontrivial zeros with multiplicities. The paired product gives exactly
```math
B_{n,D}=\frac{(2n-1)!\, C_D}{2(4T)^{2n-1}}
               e_{n-1}\big((\gamma^{-2})_{\gamma>0}\big),          \tag{4}
```
where $`e_j`$ is the elementary symmetric function, $`e_0=1`$. Equations (2)–(4) keep a dependence on the zeros when $`n>1`$. Section 6 quantifies why the growing coefficients alone do not justify substituting $`n=1`$.

## 2. Logarithmic derivatives under a tilt

For the proof allow any $`s>0`$ with $`s\to0,\ w=sT\to\infty`$. Under the probability on the tuples proportional to $`F H_D(s)^k`$, denote expectation by $`\mathbb E_{k,s}`$. For fixed $`j\ge1`$, put
```math
A_j=s^j(\log H_D)^{(j)}(s).
```
We prove
```math
\mathbb E_{k,s}|A_j|^a\ll_{k,j,a,F}1
                 \qquad(0<a<\infty).                             \tag{5}
```
The factor $`H_D(s)/L(E_D,1+s)=1+O(s)`$ is uniform by $`D\asymp X^4`$. The normalizing expectation is therefore comparable to $`M_k(s)`$ by (5) of the shift note, since $`\nu_k(F)>0`$.

We give the tail details because the shifts can tend to zero arbitrarily slowly or lie arbitrarily close to the range $`w=O(1)`$. In the proof of the shift note use the following block parameters,
```math
\alpha_1=\min(V^{-2},w^{-1/2}),\qquad
       \alpha_i=2^{i-1}\alpha_1,\qquad
       \alpha_J\le w^{-1/4}<2\alpha_J .
```
Put $`L_i=\alpha_i T,\ v_i=\max(s,4/L_i),\ L=L_J`$. All notation for blocks, their bad witnesses and the nonnegative exponential polynomial $`R_J`$ is as in §§4–6 there.

Here are the required checks on these choices. The first block still has squared coefficient sum $`O(V)`$, with threshold at least $`V^{3/2}`$ and available moment order $`\gg V^2`$. In §5 there the first-block moment factor uses $`\alpha_1^{1/2} V\le1`$. All subsequent squared sums are bounded by the same absolute constant as before. We have $`J=O(V)`$, $`\sum_i\alpha_i^{1/4}=O(w^{-1/16})`$, $`L_1\gg\sqrt T`$ eventually and $`sL^2/T\gg\sqrt w`$. The support and norm estimates of the polynomial arguments still hold. The extra factors multiplying the sieve error in (18) there are at most $`\exp(O_k(\sqrt T\log T))`$, still absorbed by $`X^{-1/2}`$. For positive $`k`$ there is no logarithmic loss in stopping the upper estimate. Equations (16), (18) and §7 there therefore show
```math
\begin{split}
   \Pr_{k,s}(\text{first bad block is }1)&\ll e^{-c V^2},\\
   \Pr_{k,s}(\text{first bad block is }i)&\ll
       e^{-c\alpha_i^{-1}\log(1/\alpha_i)}+O(X^{-1/4}),
                                          \qquad i\ge2,            \tag{6}
 \end{split}
```
with $`c>0`$ allowed to depend on $`k,F`$. The witness counts are absorbed by reducing $`c`$. For the first estimate take the threshold constant $`\eta`$ in §7 there small enough relative to the absolute constant of (16), then use its exponential tail with rate $`>k`$.

Write $`\mathcal Z(v)=\sum_\gamma v/(v^2+\gamma^2)`$ and $`\ell_D=-L_D'/L_D`$ for $`L_D(z)=L(E_D,z)`$. On all tuples,
```math
|A_j|\ll_j 1+w+s\mathcal Z(s).
```
Indeed $`A_1=s\mathcal Z(s)-4sT`$. For $`j\ge2`$ differentiate the paired product and use $`|s-i\gamma|^{-j}\le s^{2-j}/(s^2+\gamma^2)`$. Also $`s\mathcal Z(s)\le v\mathcal Z(v)`$ for $`v\ge s`$. With $`v=1/4`$ and a sufficiently large fixed cutoff in (8) of the shift note this gives $`s\mathcal Z(s)\ll T`$. At first bad block $`i\ge2`$, use $`v=v_{i-1}`$, where the preceding good blocks give $`\mathcal Z(v)\ll T`$. This gives $`|A_j|\ll_j 1+w+\alpha_i^{-1}`$. Since $`\alpha_i^{-1}\ge w^{1/4}`$, the bounds (6) absorb any fixed powers of these estimates.

It remains to prove (5) when every block is good. With $`P_1(v)`$ at cutoff $`e^L`$ as in (8) of the shift note, the quantities
```math
T_l=s^{l+1}P_1^{(l)}(s),\quad l\ge0
```
have bounded moments of every fixed order on this event under $`\mathbb E_{k,s}`$. To see this, the centered linear coefficients at good primes are bounded by
```math
C_l p^{-1/2}(s\log p)^{l+1}p^{-s}.
```
Their squared sum, their absolute sum after multiplication by $`p^{-1/2}`$, and the absolute model mean of $`T_l`$ are all $`O_l(1)`$ by Chebyshev and the higher-power bounds from (10) of the shift note. On the good event the exponential weight divided by $`M_k(s)`$ is $`O_k(R_J/W_J)`$, with $`W_J`$ as in §4 there. Apply the nonnegative polynomial estimate to $`R_J T_l^{2r}`$, with fixed $`r`$. Its model expectation is $`O_{k,l,r}(W_J)`$ by bounding the power by a constant times $`e^{T_l}+e^{-T_l}`$ in the model and applying the block argument of §5 there for $`vP_1(v)`$. The three coefficient and mean bounds just given are exactly what that argument uses. The extra polynomial has log cost $`O_{l,r}(L+\log T)=o(T)`$, as required.

For clarity we include the needed derivative precision of the smoothed formula. Differentiating triangular Perron inversion at $`s`$ gives
```math
T_l=s^{l+1}\big(\ell_D^{(l)}(1+s)+\ell_D^{(l+1)}(1+s)/L\big)
           +O_l\big(e^{-sL}(sL)^{l-1}s\mathcal Z(s)+e^{-L/2}\big).
```
Indeed a nontrivial zero contributes the derivative of a term of the form
$`-e^{-L(s-i\gamma)}/(L(s-i\gamma)^2)`$. The sum is locally normally convergent at positive shifts, and $`sL\ge4`$. The trivial zeros have distance at least one. Subtract $`T_{l+1}/(sL)`$ to remove the first derivative error. Since
```math
s^{l+3}|\ell_D^{(l+2)}(1+s)|
                           \ll_l 1+s\mathcal Z(s)
```
by the paired product and the smooth gamma factor, the result is
```math
s^{l+1}\ell_D^{(l)}(1+s)=T_l-\frac{T_{l+1}}{sL}
              +O_l\left(\frac{1+s\mathcal Z(s)}{(sL)^2}+e^{-L/2}\right).
```
On the good event $`s\mathcal Z(s)\ll w`$ and $`sL\gg w^{3/4}`$. Combining with the moment bounds proves (5), since the contribution from the gamma factor and $`\log Q_D-4T`$ is bounded.

## 3. The first two derivative means

For $`0<r\le k`$ and fixed $`c>0`$, the two-shift version of the shift theorem gives
```math
G_X(c)=\mathbb E_{k,s}\left(\frac{H_D(cs)}{H_D(s)}\right)^r
       \ \longrightarrow\
       c^{r(3-k)/2}
       \left(\frac{4c}{(1+c)^2}\right)^{r(k-r)/2}.                 \tag{7}
```
Here is the verification. Replace $`H_D`$ by $`L_D`$ at the corresponding positive shifts with relative $`o(1)`$ error. For the mixed mean use the proof of (24) of the shift note, with combined exponent $`(k-r)A(L,s)+rA(L,cs)`$ in place of the two negative half powers. The two good-block events can be intersected by Hölder and the single-shift tail bounds, using the respective positive $`k`$-th powers. At $`r=k`$ only the second event is needed. The corresponding independent mean is bounded by the geometric interpolation of the two $`k`$-th moments by Hölder, so the same polynomial argument applies with constants depending on $`k`$. The tilt on the fixed signs again tends to $`\nu_k`$.

The log of the mixed model moment differs from the linear interpolation of the two log moments with weights $`1-r/k,r/k`$ by
```math
-\frac{r(k-r)}2\sum_{p\notin S}
          \frac{a_p^2}{p^2}(p^{-s}-p^{-cs})^2+o(1)
       =-\frac{r(k-r)}2\log\frac{(1+c)^2}{4c}+o(1).
```
This is the quadratic local calculation of §8 there, since the linear terms cancel and the errors are $`O_k(p^{-3/2})`$ tending to zero prime by prime. Also $`M_k(cs)/M_k(s)\to c^{k(3-k)/2}`$. This proves (7).

For $`1/2\le c\le2`$, the first three derivatives of $`G_X(c)`$ are bounded uniformly for large $`X`$. Differentiating a summand gives the original summand times a polynomial in $`c^{-1}`$ and the first three scaled derivatives at $`cs`$. Apply Hölder with powers $`k/(k-r)`$, $`k/r`$ to the factors at $`s,cs`$ respectively, using (5) on the second one, with just that estimate for $`r=k`$. The single shifted means at $`s,cs`$ have bounded ratio uniformly by the shift theorem, which applies along every such sequence. Thus the first two derivatives at one converge to the derivatives of (7), by ordinary finite differences with uniform third-derivative remainder. In particular
```math
\mathbb E_{k,s} A_1\to (3-k)/2,\qquad
 G_X''(1)=\mathbb E_{k,s}(r A_2+r^2 A_1^2).
```
Taking $`r=k,k/2`$ in the latter formula yields
```math
\begin{split}
       \mathbb E_{k,s} A_1^2&\to (3-k)^2/4+1/4,\\
       \mathbb E_{k,s} A_2&\to -3/2+k/4,\\
       \mathbb E_{k,s}(A_2+A_1^2)&\to (k-1)(k-4)/4.               \tag{8}
 \end{split}
```

## 4. Recovering one even Taylor coefficient

Now $`m=2n,\ s=m/(4T)`$. We prove for every fixed $`p\ge1`$
```math
\left\|\frac{B_{n,D}}{H_D(s)/s}
           -1+\frac{A_2+A_1^2}{2m}\right\|_{L^p(\mathbb E_{k,s})}
                                               \ll_{p,k,F} m^{-2}. \tag{9}
```
This is a local limit calculation using the zeros. Conditional on $`D`$, let
```math
J=r_D+2\sum_{\gamma>0}U_\gamma,\qquad
      \Pr(U_\gamma=1)=\frac{s^2}{s^2+\gamma^2},
```
where $`r_D`$ is the even analytic rank and the $`U_\gamma`$ are independent Bernoulli variables, one per occurrence of a zero. Their means sum to a finite number. By RH and the paired product, $`J`$ has probability generating function $`\Xi_D(sz)/\Xi_D(s)`$. Thus
```math
\frac{B_{n,D}}{H_D(s)/s}
                   =\frac{m!e^m}{2m^m}\Pr_D(J=m).                 \tag{10}
```
The factor two accommodates the even lattice. The cumulants $`\kappa_j`$ of $`J`$ are
```math
\kappa_j=m+K_j,\qquad
      K_j=\sum_{l=1}^j
           \left\{\begin{matrix}j\\ l\end{matrix}\right\} A_l ,
                                                                    \tag{11}
```
using Stirling numbers of the second kind. Indeed the cumulant generating function is $`\log\Xi_D(se^t)-\log\Xi_D(s)`$, with first contribution $`m(e^t-1)`$ from the exponential in (1). In particular $`K_1=A_1,\ K_2=A_1+A_2`$. Every fixed $`K_j`$ has bounded moments of all fixed orders by (5).

We detail the approximation to (10). Write $`K=1+\sum_{j=1}^5 |K_j|`$, and restrict first to $`K\le m^{1/20}`$. With $`\phi(t)=\mathbb E_D e^{it(J-m)}`$, independence gives
```math
|\phi(t)|\le\exp(-\kappa_2\sin^2 t/2).
```
This follows by squaring the modulus of each Bernoulli factor, which gives $`1-4p_\gamma(1-p_\gamma)\sin^2 t`$ for its parameter $`p_\gamma`$. Also the Taylor remainder of degree five of $`\log\phi(t)`$ is $`O(\kappa_2 |t|^6)`$ for $`|t|\le1/10`$. Indeed the second derivative of the log of each factor equals
```math
-4p_\gamma(1-p_\gamma)e^{2it}/(1-p_\gamma+p_\gamma e^{2it})^2.
```
Its next four derivatives are bounded by an absolute constant times $`p_\gamma(1-p_\gamma)`$ on this interval. These bounds sum even for infinitely many zeros.

Use $`t=x/\sqrt m`$, with $`|x|\le m^{1/20}`$. Equations (11) and the remainder bound give
```math
\begin{split}
     \Re\log\phi(t)
       &=-x^2/2+
          m^{-1}(-K_2x^2/2+x^4/24)
                     +O\big(m^{-2}K(x^4+x^6)\big),\\
     \Im\log\phi(t)
       &= m^{-1/2}(K_1x-x^3/6)
                     +O\big(m^{-3/2}K(|x|^3+|x|^5+|x|^6)\big).
 \end{split}
```
Take the exponential of the real part times the cosine of the imaginary part. The correction to the Gaussian is
```math
m^{-1}\left(-K_2x^2/2+x^4/24
                                  -(K_1x-x^3/6)^2/2\right)
```
with error $`O(m^{-2}K^4(1+|x|^{24}))`$ inside the Gaussian factor, by Taylor's inequality in these ranges. Outside this interval up to $`|t|=\pi/2`$ the modulus bound and $`\kappa_2\ge m/2`$ give exponentially small integrated tails in $`m^{1/10}`$. Integrate with $`dt/\pi`$ on $`[-\pi/2,\pi/2]`$, using the even lattice and the Gaussian moments $`1,3,15`$ at powers $`2,4,6`$. This gives
```math
\Pr_D(J=m)=\frac{2}{\sqrt{2\pi m}}\left(
        1-\frac{1}{12m}-\frac{A_2+A_1^2}{2m}
                     +O(K^4/m^2)\right).
```
The $`1/(12m)`$ from Stirling's formula in (10) cancels the first correction. On $`K>m^{1/20}`$ the ratio in (10) is $`O(\sqrt m)`$ by the probability bound one. By (5) the exceptional set has probability $`O_A(m^{-A})`$ for every fixed $`A`$ under $`\mathbb E_{k,s}`$. Hölder and (5) now prove (9) on all tuples.

For $`k>0`$, take the $`k`$-th power of the nonnegative ratio in (9). On the interval $`[1/2,3/2]`$ the Taylor error after the linear term is quadratic. Outside it, (9) in arbitrarily large fixed moments bounds the contribution of the power and its linear approximation by $`O_{k,F}(m^{-2})`$. Thus (8) gives (3). Finally $`H_D(s)/L_D(1+s)=1+O(s)`$ uniformly, and (2) follows from (2) of the shift note since $`k-k(3-k)/2=d`$.

## 5. Separation between orders

For every fixed $`k>0`$ use the normalized densities
```math
P_{n,k}=\frac{F B_{n,D}^k}{\mathbb E_X[F B_{n,D}^k]}.
```
For two integer sequences $`n,l\to\infty,\ n,l=o(T)`$,
```math
\mathbb E_X\sqrt{P_{n,k}P_{l,k}}
              =\left(\frac{4nl}{(n+l)^2}\right)^{k^2/8}+o(1).       \tag{12}
```
In fact (9) shows that each density differs in $`L^1`$ by $`o(1)`$ from its analogue with $`L_D(1+s)^k`$ in place of $`B_{n,D}^k`$, using the corresponding shift. The square roots differ by $`o(1)`$ in $`L^2`$, since $`(\sqrt a-\sqrt b)^2\le|a-b|`$. For these latter densities use the mixed calculation of (7) with $`r=k/2`$ and shifts $`s,t`$ in place of $`s,cs`$, normalizing by the geometric mean of the two single-shift means. The error relative to this normalization is $`o(1)`$ even if $`t/s`$ tends to zero or infinity. Indeed use common blocks based on $`\min(s,t)`$ as in §8 of the shift note. Hölder bounds each discarded event by a vanishing fraction of the geometric mean and the mixed model mean is at most that geometric mean in the model. The local variance calculation there applies without a restriction on the ratio. This yields (12).

For $`n/l\to0`$ the total variation distance tends to one, because the mass of the pointwise minimum is at most (12). Hence the large derivatives need not pick out the same twists at two different orders. This remains true at $`k=1`$, where their first means in the same normalization have the same limit.

## 6. What precision would determine a low coefficient?

The hypotheses of this example are limited to evenness, order one, paired imaginary zeros, positivity of the even coefficients from degree two onward, and large-order estimates. Consider the entire functions
```math
\Xi_\pm(z)=2Cz\left(\sinh(4Tz)\ \pm\ \sinh(4cTz)\right),
                          \qquad C>0,\quad 0<c<1.
```
Both have double zeros at zero and only imaginary zeros. Indeed the sum and difference factor into the product of a hyperbolic sine and a hyperbolic cosine at the two positive scales $`2(1\pm c)T`$, with the roles interchanged. Both have positive even coefficients above the constant. The normalizations of (1) give exactly
```math
\begin{split}
      B_n^\pm&=C(1\pm c^{2n-1}),\\
      \frac{e^{-4Ts}\Xi_\pm(s)}{s}
          &= C\left(1-e^{-8Ts}
                   \ \pm\ (e^{-4(1-c)Ts}-e^{-4(1+c)Ts})\right).
 \end{split}
```
Thus both high-order limits and both shifted limits are $`C`$, even with exponentially small errors. For any $`N\ge2`$, the observed sequence $`B_n=C`$ for all $`n\ge N`$ is within uniform absolute error $`C c^{2N-1}`$ of either sequence. Yet the two candidate values of $`B_1`$ differ by $`2Cc`$. Any estimator on these data has worst-case absolute error at least $`Cc`$ in this class. Equivalently with relative error budget $`0<\delta<1`$ measured against the scale $`C`$ on the tail, the lower bound on relative error at the first coefficient is $`\delta^{1/(2N-1)}`$. The ratio of the separation in $`B_1`$ to the largest separation for $`n\ge N`$ is $`c^{2-2N}`$.

These two functions also have an exact common initial range of exponents after removal of the factor $`Cz e^{4Tz}`$. For rational $`c`$ and $`X`$ an integer raised to a sufficiently divisible power, the displayed exponentials are Dirichlet monomials at integers. The first discrepancy is at $`X^{4(1-c)}`$. This is an example for the listed analytic properties. It does not impose an elliptic Euler product, modularity or the arithmetic of the family, and it does not rule out a determination from exact arithmetic coefficients.

In particular (2) gives access to the leading constant through central derivatives of growing order. At $`n=1`$, the normalized coefficient in (4) would be $`C_D/(8T)`$. Passing to this coefficient needs information outside the large-order estimate. A separate arithmetic comparison with $`\Omega_E^+\operatorname{Reg}(E/\mathbb Q)\#\operatorname{Sha}(E/\mathbb Q)`$ is still required on the base.

The companion [`incidence-character-even-jets-check.py`](../checks/incidence-character-even-jets-check.py) checks the cumulants and coefficient probabilities on finite paired products, verifies the polynomial in (3) and the Gaussian correction by exact arithmetic, and checks the two perturbation formulas at rational parameters.
