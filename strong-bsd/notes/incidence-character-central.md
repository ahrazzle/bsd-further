# A central polynomial and a moving shift on restricted prime pairs

This continues [`incidence-character-ratios.md`](incidence-character-ratios.md) with the same hypotheses. In particular the analytic assumptions include Dedekind ERH and elliptic RH as in the pinned papers, the prime first moment in [`incidence-character-transfer.md`](incidence-character-transfer.md) and the moving-field argument of [`incidence-character-genus.md`](incidence-character-genus.md). Rank equality, finiteness, the rational low-rank formula and the finite descents have the same roles as there. The result concerns both curves $`A=E,B`$ there with their specified prime sets. No rank-two leading formula is assumed.

There are two issues at the center. The product twist can be forced to rank zero by coupling the primes, even though the two single twists have rank one. This coupling permits a useful norm estimate. A separate issue is how far a polynomial representing a reciprocal can be justified. We evaluate the polynomial through a fixed power of the conductor **at** the center and the actual reciprocal at shifts down to a small fixed inverse power of the logarithm.

## 1. Limits

Use two distinct nonzero labels $`i,j`$ from the transfer note. Take the restricted pairs $`X<q,r<2X`$ with specified compatible bits in (6)–(7) of the genus note, including $`(q/r)=1`$. Write
```math
T=\log X,\quad Y=\log T,\quad \theta=(\log Y)^{-1/2},\quad m=qr,
      \quad L_m(v)=L(A^{(m)},v).
```
Take $`\mathbb E_W`$ as in §6 of the ratios note, expectation with respect to the normalized positive masses
```math
W(A_q/K_{qr})(\log q)(\log r)\phi(q/X)\phi(r/X).
```
We can also use independent pairs throughout by taking the product mass $`U(q)U(r)`$ in place of $`W`$. Thus the density in either case is proportional to
$`D_2=D_1(q)D_1(r)`$, $`D_1(q)=L'_q(1)/(2T)`$, relative to the corresponding $`\nu_{2,X}`$ of that note. Use $`S,\kappa,L_H,Z=\zeta^S,K,C_A=L''(A,1)/2`$ there, and define
```math
\begin{split}
    B_j&=\prod_{p\le Y,\ p\notin S}(1-p^{-\theta}e_{j,p}),\\
    (e_{1,p},e_{2,p},e_{3,p})&=(\chi_q(p),\chi_r(p),-\chi_m(p)),\\
    \mathcal C&=\frac{L_H(1)^2 Z(2)^2}{\kappa^2 C_A^3},\\
    c_2(d)&=\frac{4(3+d)^2}{(2+d)(1+d)^2},\qquad
    c_3(d)=\frac{6(3+d)}{(1+d)^2}.
 \end{split}
```
The subscript on $`B_j`$ below indexes the displayed signs, independently of the label of $`r`$.

**Shifted reciprocal.** There exists $`\epsilon>0`$ such that, for $`s\ge T^{-\epsilon}`$ and $`s/\theta\to d\in[0,\infty)`$,
```math
\boxed{\displaystyle
      s\theta^3\,\mathbb E_W\!\left[\frac{B_1 B_j}{L_m(1+s)}\right]
               \longrightarrow c_j(d)\mathcal C,\qquad j=2,3.}       \tag{1}
```
In particular the multipliers $`16/3,6`$ at $`d=1`$ merge at $`d=0`$ into the common value 18.

**Central polynomial.** Let $`b`$ be multiplicative, supported off $`S`$, with $`b(p)=-a_p,\ b(p^2)=p,\ b(p^k)=0`$ for $`k>2`$, where $`a_p=p+1-\#A(\mathbb F_p)`$. For any fixed $`0<\alpha<1/2`$ let
```math
P_\alpha(m,s)=\frac{1}{L_H(1+s)}
              \sum_{n\le X^\alpha}\frac{b(n)\chi_m(n)}{n^{1+s}},
         \qquad H_\alpha(s)=\frac{1-X^{-\alpha s}}{s}
```
with $`H_\alpha(0)=\alpha T`$. For **all** $`s\ge0`$ with $`s/\theta\to d\in[0,\infty)`$,
```math
\boxed{\displaystyle
        \frac{\theta^3}{H_\alpha(s)}
                  \mathbb E_W[B_1 B_j P_\alpha(m,s)]
                       \longrightarrow c_j(d)\mathcal C.}           \tag{2}
```
Consequently at $`sT\to w`$ finite, the expectation scaled by $`\theta^3/T`$ tends to
$`18\mathcal C(1-e^{-\alpha w})/w`$, with value $`18\alpha\mathcal C`$ at zero.

For comparison the empty test gives, with $`\mu_p=a_p/(p+1)`$,
```math
\frac{\mathbb E_W[P_\alpha(m,s)]}{H_\alpha(s)}
           \longrightarrow \frac{\kappa}{2L_H(1)}
                     \prod_{p\notin S}(1-p^{-2})(1-\mu_p^3).          \tag{3}
```
One may likewise replace $`P_\alpha`$ by $`1/L_m(1+s)`$ and $`H_\alpha`$ by $`1/s`$ in (3) in the range of (1).

## 2. Removing the coupling of the two primes

Let $`\nu_i,\nu_j`$ denote the single-prime measures in §1 of the ratios note on the prescribed labels. Let $`p_0=\delta'/\delta`$ be the conditional proportion in (7) of the genus note. For each admissible $`q`$ put
```math
C(q,r)=p_0^{-1}{\bf1}_{\rm restricted}(q,r)-1.
```
The operator $`Kf(q)=\int C(q,r)f(r)\,d\nu_j(r)`$ satisfies
```math
\|K\|_{2\to2}\ll X^{-1/4}T^{1/2}.             \tag{4}
```
We give the independence and uniformity details needed for this bound.

For two distinct row primes $`q,q'`$, use a common fixed Galois field containing the old governing fields, all square roots of the second coordinates used in (5) of the genus note, and the cyclotomic field of the fixed congruence conditions. The old field is unramified outside $`S`$. Pair it with the two sets of moving fields in (5) there, one for each row. Each set contains the square root of its row prime. Every primitive bit is obtained from a quadratic norm solution as there, and the fields of one row are unramified outside $`S`$ and that row prime.

Inertia at $`q`$ acts trivially on the fixed field and on the entire other row, and contains an element changing the sign of $`\sqrt q`$. There is an analogous element at $`q'`$. Conditional on any fixed old element admitted for $`r`$, the two extra quadratic bits are therefore uniform and independent. Given that both vanish, take the commutator of the first inertia element with a lift of an arbitrary old automorphism. This commutator acts trivially on the fixed field, on both extra square roots and on the other row. On the first row its translation in each primitive bit for a second coordinate $`y_2`$ is the old automorphism's quadratic bit at $`y_2`$, by the coboundary identity $`d\epsilon_y=\chi_q\cup\chi_{y_2}`$. Kummer theory gives all evaluations on the span of the second coordinates. The second inertia element works independently on its own row. These translations preserve the fixed old element. Thus the specified compatible primitive values on each row have precisely their single-row distribution, independently across the two rows. In particular the conditional average of $`C(q,r)C(q',r)`$ on the finite group is zero. The indicators are conjugacy-invariant because their primitive bits are only tested when both underlying quadratic bits vanish.

The degrees are bounded by a fixed constant. There are only two rows and a fixed number of basis coordinates per row, each primitive adding a field of degree at most eight over the rationals. The log discriminant is $`O_A(T)`$. Indeed the ramification support is $`S\cup\{q,q'\}`$, and for bounded degree the different exponents above $`S`$ are bounded, while $`q,q'`$ are tame for large $`X`$. The same bounds hold after adjoining $`\mathbb Q(\sqrt n)`$ for $`n\le X`$, with extra ramification at primes dividing $`n`$ contributing $`O_A(\log(2n))`$. At bounded degree the constant in the smooth Chebotarev estimate of §6 of the genus note is uniform, since the group sizes and the test magnitudes are bounded. More explicitly its cost before dividing by $`\delta X`$ is $`O_{A,\phi}(X^{1/2}(\log|\Delta|+\log(2X)))`$ for these fields. Removing ramified primes of the support contributes at most $`O_A(T)`$.

Thus the kernel of $`KK^*`$ is $`O(X^{-1/2}T)`$ off the diagonal and $`O(1)`$ on it. The mass of each atom is $`O(T/X)`$ and the total masses are bounded. Schur's estimate proves (4). In particular the difference between restricted and independent integrals of any product $`f(q)g(r)`$ is bounded by the right side of (4) times the two $`L^2`$ norms.

We shall also use
```math
\int\chi_q(n)\,d\nu_i(q)\ll X^{-1/2}T               \tag{5}
```
for nonsquare $`n\le X`$ supported outside $`S`$. The extra quadratic field ramifies outside $`S`$, hence is disjoint from the fixed field. The same estimate for $`\chi_m(n)`$ under either pair measure follows as in (4) of the ratios note, since $`q>X`$ is outside the prime support of $`n`$. For square $`n`$ the characters are one on the support.

## 3. Summing the errors over squarefree indices

We establish a quantitative comparison for every $`g=1,B_1B_2,B_1B_3`$. Write $`\mathbb E_0`$ for expectation under the independent biased signs of the ratios note, one copy per prime variable $`q,r`$, each of mean $`\mu_p`$. In that model the sign of $`m`$ is their product. Uniformly for any coefficients $`|w_t|\le1`$,
```math
\sum_{\substack{t\le X^\alpha\\t\ {\rm squarefree}}}
     w_t\,\frac{b(t)}{t}
        \left(\mathbb E_W[g\chi_m(t)]-\mathbb E_0[g\chi_m(t)]\right)
                              \ll T^{-c}                             \tag{6}
```
for some $`c>0`$ depending on $`\alpha,A`$. The point is the sum in absolute value, for which the uniform one-term error in (3) of the ratios note would be insufficient.

The sign expansion of $`g`$ has total absolute coefficient sum at most $`4^{\pi(Y)}=T^{o(1)}`$ and reduces to monomials $`\chi_q(u)\chi_r(v)`$ with $`u,v\le\exp(O(Y))`$. Write $`0<\beta<1-8/(3\pi)`$ as in the ratios note, so $`\int D_2\,d\nu_{2,X}=C_0^2+O(T^{-\beta})`$ with $`C_0>0`$. For $`t\le T^\beta`$ the same fixed-test bound gives (6) there with error
```math
\ll T^{-\beta+o(1)}
                      \sum_{t\le T^\beta}\tau(t)t^{-1/2}
                          \ll T^{-\beta/2+o(1)}.
```
For all $`t`$ the cost of replacing the restricted integrals by independent ones before normalization is
```math
\ll X^{-1/4}T^{O(1)} \sum_{t\le X^\alpha}\tau(t)t^{-1/2}=o(T^{-1})
```
by (4) on each monomial and the bound $`\|D_1\|_2\ll T^C`$ from (5) of the ratios note. The normalizing mass stays bounded below.

For the independent numerator after expanding $`g`$, the needed factors are of the form
```math
M_i(t;u)=\int D_1(q)\chi_q(u)\chi_q(t)\,d\nu_i(q).
```
The Gram matrix of the functions $`\chi_q(t)`$ at squarefree $`t\le X^\alpha`$ prime to $`S`$ has bounded norm. Its diagonal is bounded and its total off-diagonal magnitude per row is $`O(X^{\alpha-1/2}T)`$ by (5), since $`X^{2\alpha}<X`$. Hence
```math
\sum_{t\le X^\alpha}^{*}|M_i(t;u)|^2\ll T^{2C},           \tag{7}
```
where the star keeps these restrictions on $`t`$.

There is a stronger bound on shorter intervals. For every fixed $`K_0>0`$,
```math
\sum_{t\le T^{K_0}}^{*}|M_i(t;u)|^2\ll T^{o(1)}.          \tag{8}
```
To prove it by duality take real coefficients with $`\sum c_t^2=1`$ on those indices and $`f(q)=\sum c_t\chi_q(t)`$. Use any fixed integer $`k\ge1`$. By (5) the $`2k`$-th moment of $`f`$ under $`\nu_i`$ equals its moment on independent **fair** signs times the total mass, up to $`O(X^{-1/2}T^{1+kK_0})`$. Indeed the indices are at most $`T^{2kK_0}`$, and $`\sum|c_t|\le T^{K_0/2}`$. The fair-sign polynomial has degree $`D=O_{K_0}(\log T/\log\log T)`$, since a product of $`D`$ distinct primes is at least $`D!`$. Its $`2k`$-norm is at most $`(2k-1)^{D/2}`$. For a direct proof, split a polynomial as $`f_0+e f_1`$ in one sign. The squares of the norms satisfy
```math
\|f_0+e f_1\|_{2k}^2
                     \le \|f_0\|_{2k}^2+(2k-1)\|f_1\|_{2k}^2
```
by expansion, Hölder and $`\binom{2k}{2j}\le\binom{k}{j}(2k-1)^j`$. Induction gives the stated bound. Consequently $`\|f\|_{L^{2k}(\nu_i)}\ll T^{o(1)}`$ for each fixed $`k`$. Interpolating between the bounded first moment of $`D_1`$ and its second norm as above gives
```math
\left|\int D_1\chi_q(u) f(q)\,d\nu_i(q)\right|
                              \ll T^{C/k+o(1)} .
```
Taking $`k`$ arbitrarily large proves (8), uniformly in $`u`$.

Use Cauchy–Schwarz on the two sets of coefficients $`M_i(t;u),M_j(t;v)`$. For $`T^\beta<t\le T^{K_0}`$, (8) and $`|b(t)|/t\le t^{-1/2+o(1)}`$ give $`O(T^{-\beta/2+o(1)})`$. For $`t>T^{K_0}`$, (7) gives $`O(T^{2C-K_0/2+o(1)})`$. Take $`K_0>4C+4`$. This bounds the independent tail including the $`T^{o(1)}`$ monomial cost.

For the model there is the absolute estimate
```math
\sum_{t\ge1}^* \frac{|b(t)|}{t^{3/4}}
                       |\mathbb E_0[g\chi_m(t)]|\ll T^{o(1)}.         \tag{9}
```
Indeed, for each monomial the Euler bound at $`p\le Y`$ is $`1+2p^{-1/4}`$, and outside this range the sign expectation adds $`\mu_p^2`$, giving $`1+O(p^{-5/4})`$. The product through $`Y`$ costs $`\exp(O(Y^{3/4}))=T^{o(1)}`$. This disposes of the model tail and proves (6).

## 4. The square terms and the cutoff

Put $`z=p^{-s}`$, $`\lambda=1/p`$, $`F_p(v)=1-\lambda a_p v+\lambda v^2`$, and define
```math
\Phi_g(s)=\prod_{p\notin S}(1-\lambda z^2)
                        \mathbb E_0[g_p F_p(z\chi_m(p))],            \tag{10}
```
where $`g=\prod g_p`$. The untested local factors are $`1+O(p^{-3/2})`$ uniformly in $`s\ge0`$. Let
$`\rho(s)=2s Z(1+2s)/\kappa`$ with $`\rho(0)=1`$.
We claim, uniformly as $`s\downarrow0`$ including zero,
```math
\mathbb E_W[g P_\alpha(m,s)]
        =\frac{\kappa H_\alpha(s)\rho(s)}{2L_H(1+s)}
                              \Phi_g(s)+O(H_\alpha(s)T^{-c'}).       \tag{11}
```

Take $`N=X^\alpha`$ and write each index with nonzero coefficient as $`n=t u^2`$ with $`t,u`$ squarefree, coprime and supported off $`S`$. Then $`b(n)=b(t)u`$. For each $`t`$ the $`u`$-sum has magnitude
$`\ll 1+\min(T,1/s)\ll H_\alpha(s)`$ for the shifts here, with $`1/0`$ interpreted as infinity in a minimum. Thus (6) replaces the prime expectation by the model expectation at cost $`O(H_\alpha(s)T^{-c})`$.

Here are the details for a simultaneous limit, since subtracting separate residues with errors of size $`o(1/s)`$ would be insufficient at very small $`s`$. Write
```math
A_t(s)=\frac{\rho(s)t^{-s}}{Z(2+4s)}
                       \prod_{p\mid t}(1+p^{-1-2s})^{-1}.
```
For $`U=\sqrt{N/t}\ge1`$,
```math
\begin{split}
 t^{-s}\!\sum_{\substack{u\le U\\u\ {\rm squarefree}\\
                      (u,t\prod_{p\in S}p)=1}}\frac{1}{u^{1+2s}}
  &=\frac{\kappa}{2}H_\alpha(s) A_t(s)
      +\frac{\kappa N^{-s}}{2}\frac{A_t(s)-A_t(0)}{s}\\
  &\quad+O_A(2^{\omega(t)} U^{-1/2}).                                \tag{12}
 \end{split}
```
Indeed the unrestricted Dirichlet sum is
$`Z(1+2s)Z(2+4s)^{-1}\prod_{p\mid t}(1+p^{-1-2s})^{-1}`$.
The count of the allowed squarefree integers through $`u\le V`$ is $`\kappa A_t(0)V+O_A(2^{\omega(t)}\sqrt V)`$. To see this, expand the squarefree indicator by Möbius inversion on squares coprime to the fixed excluded primes and $`t`$, then count the remaining integers by inclusion-exclusion at those excluded primes. Partial summation on the omitted tail gives (12), using $`t^{-s}U^{-2s}=N^{-s}`$. The identity extends to zero by continuity.

The difference quotient is $`O(1+\log t)`$ by differentiation. By (9) its contribution after summation is $`O(N^{-s}T^{o(1)})`$, which is $`O(H_\alpha(s)T^{-1+o(1)})`$ by $`e^x-1\ge x`$. For $`t\le T^{K_0}`$ the error in (12) is exponentially small in $`T`$, and the remaining $`t`$ may be omitted in the original model and extended back in the main term at cost $`O(H_\alpha(s)T^{-K_0/4+o(1)})`$ by (9).

Finally the main $`t`$-sum equals $`\rho(s)\Phi_g(s)`$. At a prime the common factor $`1-\lambda^2 z^4`$ from $`Z(2+4s)^{-1}`$ multiplies
$`\mathbb E_0[g_p(1-\lambda a_p z\chi_m(p)/(1+\lambda z^2))]`$.
This is precisely the factor of (10). Equation (11) follows.

## 5. The two transition factors

For $`g=1`$, (10) and dominated convergence give $`\Phi_1(s)\to\prod_{p\notin S}(1-p^{-2})(1-\mu_p^3)`$, proving (3) by (11). Now take $`g=B_1B_j`$. Put $`x=p^{-\theta}`$, retaining $`z=p^{-s}`$, and abbreviate $`\mu=\mu_p`$. The expectations in (10) at the tested primes are respectively
```math
\begin{split}
 M_2&=(1+\lambda z^2)(1-x\mu)^2-\lambda a_p z(\mu-x)^2,\\
 M_3&=(1+\lambda z^2)(1-(x+x^2)\mu+x\mu^2)
                       -\lambda a_p z(\mu^2-(x+x^2)\mu+x).
 \end{split}
```
Use $`P(p^{-v})=K_p(v/2)/(1-\lambda p^{-v})`$, with $`K_p`$ from §1 of the ratios note. Principal factors for $`(1-\lambda z^2)M_j`$ are
```math
\begin{split}
 Q_2&=F_p(x)^2 F_p(x^2z)(1-\lambda x^2)^2(1-\lambda x^4 z^2)
                        \left(\frac{P(xz)}{P(x^3 z)}\right)^2,\\
 Q_3&=F_p(x)F_p(x^2)F_p(xz)(1-\lambda x^2)(1-\lambda x^4)
                (1-\lambda x^2 z^2)\frac{P(x)P(xz)}{P(x^3)P(x^3z)} .
 \end{split}
```
To check the errors, $`P(v)=1+\lambda^2 a_p^2 v+O(p^{-2})`$ on $`[0,1]`$. Up to $`O(p^{-3/2})`$, both the exact and principal factors for $`j=2,3`$ are respectively
```math
\begin{split}
       1-\lambda a_p(2x+x^2z)+\lambda^2 a_p^2(x^2+2xz),\\
       1-\lambda a_p(x+x^2+xz)+\lambda^2 a_p^2(x+xz+x^2z).
 \end{split}
```
The denominators are bounded below by Hasse. At $`x=z=1`$, both residual ratios are $`(1-\lambda^2)^{-2}`$, since the two tests force all three signs to be negative and $`M_j=F_p(1)^3/(1+\lambda)^2`$. The residual product thus tends to $`Z(2)^2`$. This computation is also checked by the companion script [`incidence-character-central-check.py`](../checks/incidence-character-central-check.py).

The untested tail in (10) is $`1+o(1)`$. Each principal product extends from $`p\le Y`$ to all primes outside $`S`$ at relative cost $`o(1)`$. This follows as in §6 of the ratios note, since every shift there is replaced by one at least $`\theta`$ and at most $`O(\theta)`$ here. In detail terms $`O(p^{-1-\theta})`$ have negligible tails even by integer comparison. The linear terms $`-a_p p^{-1-v}`$ for $`v\ge\theta`$ use $`\sum_{p\le y,\ p\notin S}a_p\log p\ll y\log^4(2y)`$ under elliptic RH and partial summation. Their tails are $`O(e^{-\sqrt{\log Y}}(\log Y)^5)`$.

For shifts $`v`$ write $`L[v]=L^S(A,1+v)`$, $`Z[v]=Z(1+v)`$, $`J[v]=Z[v]K(v/2)`$. The resulting products are asymptotic to
```math
\begin{split}
 \Phi_{B_1 B_2}(s)&\sim
    \frac{Z(2)^2}{L[\theta]^2L[2\theta+s] Z[2\theta]^2 Z[4\theta+2s]}
              \left(\frac{J[\theta+s]}{J[3\theta+s]}\right)^2,\\
 \Phi_{B_1 B_3}(s)&\sim
    \frac{Z(2)^2 J[\theta]J[\theta+s]}
         {L[\theta] L[2\theta]L[\theta+s] Z[2\theta]Z[4\theta]Z[2\theta+2s]
                                             J[3\theta]J[3\theta+s]} .
 \end{split}
```
Now $`L[v]\sim C_A v^2/L_H(1)`$, $`Z[v]\sim\kappa/v`$, and $`J[v]\sim\kappa K(0)/v`$. Substitution gives
```math
\theta^3\Phi_{B_1 B_j}(s)
                     \longrightarrow \frac{2 L_H(1)}{\kappa}
                                      c_j(d)\mathcal C .
```
Together with (11) this proves (2).

## 6. Controlling negative values of the logarithm

We need a negative moment only on a line a little to the right of the center. Put $`\nu=\nu_{2,X}`$ for either choice of pairs. For each fixed $`\delta_0>0`$ there exists $`\epsilon>0`$ such that
```math
\int |L_m(1+u+i\tau)|^{-2}\,d\nu
     \ll \exp(2\delta_0 uT),\qquad
   \tfrac12 T^{-\epsilon}\le u\le\tfrac14,\quad |\tau|\le T^2.        \tag{13}
```
Here $`\epsilon`$ can be very small. We give the argument since a pointwise estimate from RH at this shift would not justify the contour step below.

### 6.1. A deterministic bound

Take $`u\le v\le1/4,\ B\ge4,\ \ell=B/v,\ x=e^\ell`$. Let $`w=1+v+i\tau`$. For $`j=0,1`$ define
```math
S_j(m)=\sum_{\substack{p\le x\\p\notin S}}
              \frac{a_p\chi_m(p)}{p^w}(v\log p)^j
                                  \frac{\log(x/p)}{\ell}.
```
We claim
```math
\begin{split}
  -\log |L_m(1+u+i\tau)|
     \le |S_0|+C_1(B^{-1}+\log(v/u))(vT+|S_1|)
                                      +C_1\log T                     \tag{14}
 \end{split}
```
with $`C_1`$ independent of $`B,v,u`$ for the range in (13) and $`0<\epsilon<1/8`$. We may take $`X`$ sufficiently large for any fixed $`B`$.

Let $`D(w)=-L'_m(w)/L_m(w)`$, and write $`P_0,P_1`$ for the corresponding smoothed sums over **all** prime powers, with terms
$`\Lambda_{L_m}(n)n^{-w}\log(x/n)/\ell`$ divided by $`\log n`$ for $`P_0`$, unchanged for $`P_1`$. By RH all nontrivial zeros have the form $`1+i\gamma`$. Set
```math
F(v)=\sum_\gamma\frac{v}{v^2+(\tau-\gamma)^2}.
```
The completed product and its derivative, with $`Q_A=\sqrt{N_A}/(2\pi)`$, give
```math
\Re D(w)=\log(Q_A m)+\Re\frac{\Gamma'}{\Gamma}(w)-F(v),
          \qquad |D'(w)|\le O(1)+F(v)/v .
```
This uses the paired Hadamard product, including all central zeros with multiplicity. The contour shift in §3 of the ratios note applies here with imaginary part $`\tau`$ fixed during inversion. Before and after integration it gives
```math
\begin{split}
       |P_1-D(w)|&\le O(1/\ell)+
                               \frac{1+e^{-B}}{v\ell}F(v),\\
  |\log |L_m(w)|-\Re P_0|
        &\le\frac{|\Re D(w)|}{\ell}
                +\frac{e^{-B}F(v)}{v\ell^2}+O(1).
 \end{split}
```
Indeed $`\sum_\gamma |w-1-i\gamma|^{-2}=F(v)/v`$, while the trivial zeros have bounded squared reciprocal sum. As $`v\ell=B\ge4`$, the first inequality gives $`F(v)\ll T+|P_1|`$ for $`|\tau|\le T^2`$. The second thus bounds the logarithmic difference by $`O(1+(v/B)(T+|P_1|))`$.

To pass back from $`v`$ to $`u`$, integrate the real logarithmic derivative of the completed product. The real log derivative of the gamma and conductor factor is nonnegative in this range for large $`X`$. For $`u\le y\le v`$ each zero contributes at most $`v/y`$ times its value at $`v`$. Hence
```math
-\log |L_m(1+u+i\tau)|
       \le -\log |L_m(w)|+v F(v)\log(v/u).
```
Finally $`|P_0-S_0|\ll \log(2/v)`$ and $`|v P_1-S_1|\ll1`$. For prime squares use $`\sum_p p^{-1-2v}\ll\log(2/v)`$ and $`\sum_p v\log p\,p^{-1-2v}\ll1`$ by Chebyshev and partial summation. Higher powers converge absolutely at zero shift and $`S`$ is fixed. The additive factors at primes dividing $`m`$ have no coefficient. These bounds prove (14). The same derivation for arbitrary $`\tau`$ works with $`T+\log(2+|\tau|)`$ in place of $`T`$ in the conductor bound.

### 6.2. Upper tails for the reciprocal

For fixed $`v=1/4,B=4`$, the sums in (14) are bounded. Thus
```math
-\log |L_m(1+u+i\tau)|\le C_2 T h,\qquad
                         h=1+\epsilon\log T
```
when $`|\tau|\le T^2`$. For the other heights this also gives the bound $`O(h(T+\log(2+|\tau|)))`$.

Take a threshold $`\delta_0 uT\le V\le C_2 T h`$. Choose constants $`H_0\ge\max(4C_2,8C_1,1)`$ and $`B\ge\max(4,4C_1/\delta_0)`$, increased by fixed absolute factors as needed below. Use (14) with
```math
v=\max(u,V/(H_0 T h)),\qquad
                       k=\left\lfloor\frac{Tv}{100 B}\right\rfloor .
```
We have $`v\le1/4`$ and $`x^{2k}\le X^{1/50}`$. If $`v=u`$, the deterministic term $`C_1vT/B`$ is at most $`V/4`$. If $`v>u`$, then $`B^{-1}+\log(v/u)\le 2h`$ and the deterministic term is again at most $`V/4`$. Also $`C_1\log T\le V/4`$ for large $`X`$. Thus the event $`-\log |L_m(1+u+i\tau)|\ge V`$ implies $`|S_j|\gg V/h`$ for some $`j=0,1`$.

The coefficients of each $`S_j`$ have absolute sum $`O(\sqrt x)`$ and squared sum $`O(\log T)`$ since $`(v\log p)^j p^{-v}`$ is bounded, with the same bound after retaining $`p^{-v/2}`$. Pair the prime indices on square products, and use the pair version of (5) on nonsquare products. This gives
```math
\int |S_j|^{2k}\,d\nu\ll
            (C_3 k\log T)^k + X^{-1/2}T(C_3\sqrt x)^{2k}
                          \ll (C_4 k\log T)^k.
```
The constants on the coefficients are independent of $`B`$, and the last inequality uses $`k\log x\le T/100,\ k\le T/(400B)`$ with $`B`$ sufficiently large. Markov's inequality now gives for the event a bound
```math
\ll \left(\frac{C_5 k h^2\log T}{V^2}\right)^k
                \le T^{-k/2}
                \le \exp\!\left(-\frac{V\log T}{400 B H_0 h}\right).
```
Indeed $`V\ge (\delta_0/2) T^{1-\epsilon}`$, $`k\le T`$, $`\epsilon<1/8`$, and $`k\ge Tv/(200B)`$ for large $`X`$. Fix $`0<\epsilon<1/(10000 B H_0)`$. Since $`h\le2\epsilon\log T`$ eventually, the last bound is at most $`e^{-10V}`$. Integration in $`V`$ proves (13).

## 7. Shifting the contour and the remaining gap

Fix $`0<\alpha'<\alpha<1/2`$, take $`H=X^{\alpha'}`$, $`s\ge T^{-\epsilon}`$, and put $`u=s/2`$. Choose $`\delta_0<\alpha'/2`$ in (13). For $`g=1`$ or either product of tests, Mellin inversion gives
```math
\mathbb E_W\!\left[\frac{g}{L_m(1+s)}\right]
    =\frac1{L_H(1+s)}
          \mathbb E_W\!\left[g\sum_{n\le X^\alpha}
                        \frac{b(n)\chi_m(n)}{n^{1+s}}e^{-n/H}\right]
          +O(\exp(-c_6 sT)).                                       \tag{15}
```
To verify this, integrate $`\Gamma(w)H^w/L_m^S(1+s+w)`$ initially at $`\Re w=1`$, with $`L_m^S`$ omitting the fixed factors. Move to $`\Re w=-u`$, crossing only the gamma pole at zero by RH. The large-height estimate after (14) applies throughout the strip up to displacement $`1/4`$, and for larger displacements one has polynomial growth for the reciprocal from RH and Borel–Carathéodory on fixed discs as in §4 of the ratios note. Hence gamma decay justifies the shift and makes $`|\Im w|>T^2`$ negligible. The fixed factors have bounded modulus there on $`\Re(1+s+w)\ge1`$. On $`|\Im w|\le T^2`$ apply Cauchy–Schwarz with $`\|D_2 g\|_2\ll T^{O(1)}`$ and (13). The line costs
```math
\ll T^{O(1)} H^{-u}\exp(\delta_0 uT)
                         \int_{\mathbb R}|\Gamma(-u+i\tau)|\,d\tau
                  \ll \exp(-c_6 sT)
```
since the gamma integral is $`O(\log(2/u))`$. The series beyond $`X^\alpha`$ is exponentially smaller by the divisor bound. This proves (15).

In (15) the smoothing may be removed **in expectation** at cost $`O(H_\alpha(s)T^{-c_7})`$. For either polynomial use (6) as in §4 to replace the weighted means by the model values. In the model restrict to $`t\le T^{K_0}`$ by (9). At $`n=tu^2\le H^{1/2}`$ the smoothing error factor is at most $`H^{-1/2}`$. For larger $`n`$ one can take out $`n^{-s/2}\le H^{-s/4}`$ and bound the remaining square sum by $`O(1+1/s)`$. Equation (9) absorbs the squarefree factors at cost $`T^{o(1)}`$. Here $`sT\ge T^{1-\epsilon}`$, so the result follows. Since $`H_\alpha(s)\sim 1/s`$ in this range, (2) and (3) imply (1) and the empty-test assertion.

The findings separate the polynomial from the centered reciprocal. For example, the $`T^{-1}\theta^3`$-scaled means at $`s=0`$ in (2) vary strictly with the cutoff exponent $`\alpha`$, so they cannot all approximate the same central mean with negligible error on that scale. In (14) of the ratios note the **individual** centered reciprocal on every restricted pair has an arithmetic expression in the two field masses. The proof here does not determine its average at $`s=0`$, and does not determine $`C_A`$ in terms of $`R_A\#\operatorname{Sha}(A/\mathbb Q)`$. An additional comparison is required for the higher-rank leading formula.
