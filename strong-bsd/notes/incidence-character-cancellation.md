# A centered rank-zero numerator against a reciprocal approaching the center

Here the twisting family consists of positive squarefree integers in a fixed split progression. There is no prime-pair restriction. The numerator is the value **at** the center and vanishes on twists of positive rank. This has two consequences. It permits a positive polynomial approximation down to every shift $`s\to0`$ with $`s\log X\to\infty`$, and the resulting mass tends to one. The additional local test below measures a change on a second scale.

The assumptions are the uniform first-moment estimate of [`progression.md`](progression.md) with its stated inputs, and elliptic RH for the base curve and all its rational quadratic twists as in [`incidence-character-law.md`](incidence-character-law.md). We use the symmetric-square interpretation of the diagonal products in those notes. Goldfeld density is used only in the separate endpoint statement. Rank equality, finiteness and the low-rank leading formula are used for the arithmetic interpretation. As before, claims from the pinned papers are treated as hypotheses.

## 1. The law and its arithmetic meaning

Let $`A/\mathbb Q`$ have even root number and analytic rank $`r`$. The two rank-two curves of [`incidence-character-transfer.md`](incidence-character-transfer.md) are examples under the stated inputs. Take $`H`$ a fixed multiple of $`8N_A`$ and $`S`$ its prime support. Use probability $`\nu_X`$ proportional to $`\phi(m/X)`$ on squarefree $`m\equiv1\bmod H`$, with $`\phi\ge0`$ smooth, supported in $`(1,2)`$ and of integral one. Write
```math
T=\log X,\quad L_m(v)=L(A^{(m)},v),\quad
          R_m(s)=\frac{L_m(1)}{L_m(1+s)},\qquad s>0 .
```
All twists have even sign. For any $`s=s_X`$ with
```math
s\to0,\qquad w=sT\to\infty
```
we obtain
```math
\boxed{\displaystyle\int R_m(s)\,d\nu_X\to1.}   \tag{1}
```
The signs at each fixed set of primes outside $`S`$ under these weights converge to the usual independent squarefree law, with probability $`1/(p+1)`$ of zero and $`p/(2(p+1))`$ of either sign.

The following growing tests are also allowed. For any $`Y\to\infty`$ with $`Y\le\log T`$, put
```math
\theta=(\log Y)^{-1/2},\qquad
       g_X(m)=\prod_{p\le Y,\ p\notin S}
                    (1-p^{-\theta}\chi_m(p)),\qquad \chi_m(p)=(m/p).
```
Then
```math
\boxed{\displaystyle
       \int g_X(m) R_m(s)\,d\nu_X
                  \sim \frac{2\theta}{2\theta+s}
                                  \left(\frac{\theta+s}{\theta}\right)^r .} \tag{2}
```
In rank two this is $`2(\theta+s)^2/(\theta(2\theta+s))`$, including when $`s/\theta`$ tends to zero or infinity. There is no specified lower rate of divergence of $`w`$.

For the arithmetic form put $`V_A=\Omega_A\prod c_p(A)`$ and $`b(m)=\prod_{p\mid m}\#A[2](\mathbb F_p)`$. Under the arithmetic inputs the numerator equals
```math
L_m(1)={\bf1}_{\operatorname{rank} A^{(m)}(\mathbb Q)=0}
              \frac{V_A\, b(m)\,\#\operatorname{Sha}(A^{(m)}/\mathbb Q)}
                         {\sqrt m\ \#A^{(m)}(\mathbb Q)_{\rm tors}^2}.
                                                                    \tag{3}
```
Use the right side only on rank-zero twists and zero otherwise. Indeed the new primes have the indicated component numbers by the good odd prime twist calculation, all primes in $`S`$ split locally, and the real period scales by $`1/\sqrt m`$. See [`incidence-twisted-volume.md`](incidence-twisted-volume.md). Thus each unshifted weight comes from a rational rank-zero mass. The shifted denominator is analytic.

## 2. Transfer of finite polynomials

For $`p\notin S`$, use $`\lambda=1/p,\ a_p=p+1-\#A(\mathbb F_p)`$ and
```math
F_p(t)=1-\lambda a_p t+\lambda t^2,\qquad
 K_p(v)=\frac{1+p^{-1-2v}}{(1+p^{-1-2v})^2-a_p^2p^{-2-2v}} .
```
Write $`\mathbb E_0`$ for expectation with independent signs $`\xi_p`$ distributed by the squarefree law in §1. Include the zero symbol, so that $`\xi(n)=\prod_{p^j\parallel n}\xi_p^j`$ vanishes on a ramified index. Tilt each local law by $`F_p(\xi_p)^{-1}`$ and normalize to define $`\mathbb E_\mu`$. Put
```math
\begin{split}
   M_p(v)&=\frac{\lambda+K_p(v)}{1+\lambda},\qquad
            M(v)=\prod_{p\notin S} M_p(v),\\
   L_H(v)&=\prod_{p\in S}L_p(A,v),\qquad C_*=2 L_H(1)M(0).
 \end{split}
```
In particular $`M_p(0)=\mathbb E_0[F_p(\xi_p)^{-1}]`$. The value $`M(0)>0`$ uses the same symmetric-square factorization as $`K(0)`$, since $`M_p(v)/K_p(v)=1+O(p^{-2})`$ for $`v\ge0`$. Uniformly for $`n\le X^{1/50}`$ supported outside $`S`$,
```math
\begin{split}
 \int\chi_m(n)\,d\nu_X&=\mathbb E_0 \xi(n)+O(X^{-1/10}),\\
 \int L_m(1)\chi_m(n)\,d\nu_X&=C_*\,\mathbb E_\mu \xi(n)+O(X^{-1/10}).
 \end{split}                                                        \tag{4}
```

For the first line use Möbius inversion on squares and count the unit classes modulo $`H\operatorname{rad}(n)`$. The error before normalization is $`O_A(n\sqrt X)`$, allowing constants to depend on $`H,\phi`$. The normalizing sum is asymptotic to $`X/(H\zeta^S(2))`$, with error $`O_A(\sqrt X)`$. For the second line use (1) of the progression note with that enlarged modulus, even sign and divisibility parameter one. There are at most $`n`$ unit classes. After normalization their total error is $`O_A(X^{-1/6+\varepsilon} n^{4/3})`$, giving (4) with sufficiently small $`\varepsilon`$. The diagonal factor at a prime outside the modulus is
$`(1-\lambda)(\lambda+K_p(0))=(1-\lambda^2)M_p(0)`$
in that formula. Moving it into the modulus and selecting one of the two nonzero signs contributes $`(1-\lambda)/(2F_p(\pm1))`$ instead. Dividing gives the tilted sign probabilities. This proves (4) also for even positive exponents of ramified indices, which still require a nonzero sign.

For $`s>0`$ let $`\mathbb E_s`$ be the product law obtained by tilting $`\mathbb E_\mu`$ by $`F_p(p^{-s}\xi_p)`$ at each prime. Define
```math
\mathcal M(s)=
         \frac{C_*}{L_H(1+s)}
                 \prod_{p\notin S}\mathbb E_\mu F_p(p^{-s}\xi_p).
                                                                    \tag{5}
```
The last product converges absolutely for $`s>0`$. The main estimate to prove for $`g=1,g_X`$ is
```math
\int g R_m(s)\,d\nu_X\sim \mathcal M(s)\,\mathbb E_s g.       \tag{6}
```
The same estimate will hold for any fixed nonzero nonnegative local test. In (6) and below we use the same letter for the test on actual and model signs.

## 3. Evaluation of the product model

For $`p\notin S`$ abbreviate $`z=p^{-s}`$, $`\mu_p=a_p/(p+1)`$ and $`G=1+\lambda z^2-\lambda a_p z\mu_p`$. Then
```math
\mathbb E_\mu F_p(z\xi_p)=\frac{\lambda+K_p(0)G}{\lambda+K_p(0)}.
```
This is the product of $`(1-\lambda z)/(1-\lambda z^2)`$, $`M_p(s/2)^{-1}`$, and a residual $`1+O(p^{-2})`$ which equals one at $`s=0`$. Indeed both the original factor and the first two factors combined equal $`1+\lambda z^2-\lambda^2 a_p^2 z+O(p^{-2})`$, and at $`s=0`$ both equal $`M_p(0)^{-1}`$. All denominators are bounded below by Hasse. Write $`Z(v)=\zeta^S(v)`$ and $`\kappa=\prod_{p\in S}(1-p^{-1})`$. Then
```math
\mathcal M(s)\sim
          \frac{2L_H(1)M(0)}{L_H(1+s)}
          \frac{Z(1+2s)}{Z(1+s)M(s/2)}\longrightarrow1 .
```
At each fixed prime the bias tends to $`F_p(\xi_p)`$, precisely canceling the first tilt. This gives the fixed local assertion from (6).

For the growing test put $`x=p^{-\theta}`$. Its local mean under $`\mathbb E_s`$ is
```math
h_p=1-x\,\frac{K_p(0)\mu_p(1-z)(1-\lambda z)}
                         {\lambda+K_p(0)G}.
```
Use $`P(p^{-v})=K_p(v/2)/(1-\lambda p^{-v})`$. Then uniformly for $`x,z\in[0,1]`$,
```math
h_p=\frac{F_p(x)}{F_p(xz)}
          \frac{1-\lambda x^2}{1-\lambda x^2z^2}
           \frac{P(x^2z)}{P(x^2 z^2)} (1+O(p^{-3/2})).
```
Both sides before the residual expand to $`1-\lambda a_p x(1-z)+O(p^{-3/2})`$, using $`P(v)=1+\lambda^2 a_p^2 v+O(p^{-2})`$. The residual equals one at $`z=1`$. All products here have positive factors. By elliptic RH, $`\sum_{p\le t,\ p\notin S}a_p\log p\ll t\log^4(2t)`$ as in (11) of the transfer note. Hence products of these principal factors can be extended beyond $`Y`$ at relative cost $`o(1)`$. For the linear terms this is partial summation at shifts at least $`\theta`$, costing $`O(e^{-\sqrt{\log Y}}(\log Y)^5)`$. The other terms are absolutely bounded by $`O(p^{-1-\theta})`$ in the tails.

Write $`L[v]=L^S(A,1+v)`$ and $`J[v]=Z(1+v)K(v/2)`$. We conclude
```math
\mathbb E_s g_X\sim
         \frac{L[\theta+s]}{L[\theta]}
         \frac{Z(1+2\theta+2s)}{Z(1+2\theta)}
         \frac{J[2\theta+s]}{J[2\theta+2s]}
             \sim \frac{2\theta}{2\theta+s}
                               \left(\frac{\theta+s}{\theta}\right)^r.
```
Here the leading coefficients in the two base $`L`$-factors cancel. This verifies the model value in (2). In particular the right side of (6) is bounded above and below by fixed powers of $`1+w`$ along the general limit. Indeed $`s/\theta=w/(T\theta)\le w`$ eventually. For $`r\ge2`$ it is bounded below by a positive constant.

## 4. A positive polynomial measure

Take fixed $`0<a<b<1/1000`$. Let $`V`$ be a random variable supported on $`[a,b]`$, the midpoint plus independent uniforms on $`[-d_n,d_n]`$ summed over $`n\ge1`$, where $`d_n=c/n^2`$ and $`\sum d_n=(b-a)/2`$. Put $`J_0(z)=\mathbb E e^{TzV}`$. For real $`v,t`$,
```math
|J_0(v+it)|\ll
          \exp\big(T\max(av,bv)-c_0\sqrt{T|t|}\big)                  \tag{7}
```
for some fixed $`c_0>0`$. Each factor of the transform of a centered uniform is at most $`e^{d_n T|v|}\min(1,1/(d_n T|t|))`$ by integration and its explicit hyperbolic sine formula. For the first $`\gg\sqrt{T|t|}`$ factors the minimum is at most $`1/2`$ when $`T|t|`$ is large. This proves (7).

Let $`b_{1/2}(n)`$ be the coefficients of $`L^S(A,v)^{-1/2}`$ on the Euler branch. They are supported outside $`S`$ and $`|b_{1/2}(n)|\le\sqrt n\,\tau(n)`$ by expanding both square-root factors at each good prime. Define the real polynomial
```math
P_m=\sum_{n\le X^b} b_{1/2}(n)\chi_m(n)n^{-1-s}
                               \Pr(V>\log n/T).
```
Here $`L^S_m`$ has $`S`$ omitted and has trivial local factor at $`p\mid m`$. Mellin inversion gives
```math
P_m=L_m^S(1+s)^{-1/2}
       +\frac1{2\pi i}\int_{\Re z=-s/2}
           \frac{J_0(z)}{z}L_m^S(1+s+z)^{-1/2}\,dz .                \tag{8}
```
Indeed start at $`\Re z=1`$, where the coefficients are absolutely summable. Inversion of $`J_0(z)/z`$ gives the indicated tail probability by the continuity and transform decay of $`V`$. The shift crosses only the pole at zero by RH. Bound (7) suffices for this shift since for each fixed $`m,s`$ the reciprocal on the strip has at most polynomial growth, by the analytic logarithm bound on fixed discs to the right of the central line. The constants in this last contour justification need not be uniform.

Write $`P`$ for the same polynomial in the model signs. For a finite prime bound $`Z_0\ge X^b`$ put
```math
D(v)=\prod_{\substack{p\le Z_0\\p\notin S}} F_p(p^{-v}\xi_p).
```
There is an exact finite-prime version of (8) with $`D(s+z)^{1/2}`$ replacing the reciprocal square root and $`D(s)^{1/2}`$ as the residue. The polynomial is unchanged since the omitted primes cannot enter it. Let $`\mathbb E_{s,g}`$ be expectation under the law $`\mathbb E_s`$ tilted by $`g`$ and normalized. We claim uniformly in $`Z_0`$ that
```math
\big\|P/D(s)^{1/2}-1\big\|_{L^4(\mathbb E_{s,g})}
                                                       \ll e^{-c_1 w}. \tag{9}
```

Here are the estimates for the line integral. For $`u=s/2`$, the log difference of a local factor at $`u+it`$ and $`s`$ has linear term
```math
-\lambda a_p \xi_p(p^{-u-it}-p^{-s})
```
and remainder $`O(p^{-1-s}\min(1,(s+|t|)\log p))`$, by the two logarithmic local root series. On the primes up to $`Y`$ the total absolute log difference is
```math
\ll \sum_{p\le Y}p^{-1/2}\min(1,(s+|t|)\log p)
       \ll \sqrt{Y\log(2Y)/T}\,\sqrt{w+T|t|}.                       \tag{10}
```
The first coefficient on the right tends to zero. Fixed local tests are handled by including their primes here. At the other primes $`\mathbb E_s\xi_p=O(p^{-1/2})`$. Independence and Taylor expansion of the local exponential then give
```math
\log \mathbb E_{s,g}\left|\frac{D(u+it)}{D(s)}\right|^2
       \ll o(1)\sqrt{w+T|t|}
                 + \sum_p p^{-1-u}\min(1,(s+|t|)\log p)
       \ll o(1)\sqrt{w+T|t|}+O(1+\log(2+|t|/s)).
```
For the last sum split the prime logarithms at $`1/(s+|t|)`$ and $`1/s`$, using Chebyshev's bound and partial summation. The portion below the first cut and the exponentially decaying part above the second cost $`O(1)`$, and the intervening harmonic sum gives the logarithm. All these bounds are uniform in the finite product length. Thus the $`L^4`$ norm of the square-root ratio costs at most
$`\exp(o(1)\sqrt{w+T|t|})(2+|t|/s)^{O(1)}`$.
Minkowski's inequality and (7) on the new line prove (9), since $`w\to\infty`$ and the integral of $`e^{-c\sqrt{T|t|}}/|u+it|`$ is $`O(1/w)`$.

In particular, for nonnegative $`Q`$ depending on the signs through $`X^b`$ or any other finite cutoff, enlarge $`Z_0`$ past that cutoff and use
```math
\frac{C_*}{L_H(1+s)}\mathbb E_\mu[g P^2 Q]
       =\frac{C_*}{L_H(1+s)}\mathbb E_\mu[gD(s)]
                        \mathbb E_{s,g}\!\left[\frac{P^2}{D(s)}Q\right].
```
For fixed local tests involving several signs this only uses independence outside the tested set. Sending $`Z_0\to\infty`$ and using (9) and Cauchy–Schwarz yields
```math
\begin{split}
    \frac{C_*}{L_H(1+s)}\mathbb E_\mu[gP^2]
         &=M_g(1+O(e^{-c_1w})),\\
    \frac{C_*}{L_H(1+s)}\mathbb E_\mu[gP^2 Q]
         &\ll M_g \left(\mathbb E_{s,g}Q^2\right)^{1/2},
         \qquad M_g=\mathcal M(s)\mathbb E_s g .
 \end{split}                                                        \tag{11}
```
The positive square is important when the approximation is restricted to a high-probability set of twists.

## 5. The set on which the reciprocal is well approximated

Define two finite positive measures
```math
d\pi_0=g\,d\nu_X,\qquad
         d\pi_1=\frac{g L_m(1) P_m^2}{L_H(1+s)}\,d\nu_X .
```
RH implies $`L_m(1)\ge0`$ by positivity to the right of the center. By (4) and (11),
```math
\pi_0(1)=\mathbb E_0 g+O(X^{-c_2}),\qquad
          \pi_1(1)=M_g(1+O(e^{-c_1 w}))+O(X^{-c_2}).                \tag{12}
```
Here $`g_X`$ has absolute coefficient sum at most $`2^{\pi(Y)}=X^{o(1)}`$ on indices at most $`\exp(O(Y))=X^{o(1)}`$. Any fixed local test also has such an expansion, since functions on $`\{0,1,-1\}`$ are polynomials of degree at most two. The polynomial $`P`$ has absolute coefficient sum $`O(X^{b/2}T)`$. These costs justify (4) on both products. In particular $`\mathbb E_0 g_X=1`$.

### 5.1. A logarithmic bound with the small primes canceled

Fix $`0<\delta<1/4`$ to be chosen small. Put $`v=\delta s,\ u=s/2,\ \ell=4/v,\ x=e^\ell`$. For $`p\le x`$ outside $`S`$ use $`h_p=1-\log p/\ell`$. Define three sums, with $`t=sy`$,
```math
\begin{split}
   U_0(y)&=\sum_{p\le x,\ p\notin S}
            \frac{a_p\chi_m(p) h_p}{p}
                      (p^{-v}-p^{-u-it}),\\
   U_1&=\sum_{p\le x,\ p\notin S}
              \frac{a_p\chi_m(p)h_p}{p}\,v(\log p)p^{-v},\\
   U_2(y)&=\sum_{p\le x,\ p\notin S}
              \frac{a_p\chi_m(p)h_p}{p}\,v(\log p)p^{-u-it}.
 \end{split}
```
For a rank-zero numerator the bound needed is
```math
\log\frac{L_m(1)}{|L_m^S(1+u+it)|}
 \le C\delta w+C v\log(2+|t|)
            +C_\delta (1+\log(2+|y|))
                  +C\left(|U_0(y)|+|U_1|+|U_2(y)|\right),           \tag{13}
```
with $`C`$ independent of $`\delta`$. For zero numerator the ratio vanishes.

For clarity, the increasing completed product on the real axis gives
$`\log L_m(1)\le\log L_m(1+v)+v(T+O_A(1))`$.
For either $`z=v`$ or $`z=u+it`$, put $`D_z=-L'_m(1+z)/L_m(1+z)`$, and
```math
P_j(z)=\sum_{2\le n\le x}
           \frac{\Lambda_{L_m}(n)}{n^{1+z}}
           (\log n)^{j-1}\frac{\log(x/n)}{\ell},\qquad j=0,1 .
```
Here $`\Lambda_{L_m}`$ denotes the coefficients of the negative logarithmic derivative. The inversion in §3 of [`incidence-character-ratios.md`](incidence-character-ratios.md), as in §6.1 of [`incidence-character-central.md`](incidence-character-central.md), gives
```math
\left|\log|L_m(1+z)|-\Re P_0(z)\right|
         \ll 1+\ell^{-1}\left(T+\log(2+|\Im z|)+|P_1(z)|\right).
                                                                    \tag{14}
```
Indeed set $`F=\sum_\gamma\Re(z-i\gamma)^{-1}`$ over the ordinates of all nontrivial zeros, including the center. From the completed logarithmic derivative
$`\Re D_z=\log(\sqrt{N_A}m/(2\pi))+\Re(\Gamma'/\Gamma)(1+z)-F`$.
Before integration the difference $`P_1(z)-D_z`$ is at most
$`O(1/\ell)+(1+e^{-\ell\Re z})F/(\ell\Re z)`$ in absolute value, by the squared denominators of the derivative and the zero sum. Since $`\ell\Re z\ge4`$, this bounds $`F`$ by $`O(T+\log(2+|\Im z|)+|P_1(z)|)`$. In the integrated formula the sum over zeros costs $`O(1+F/(\ell^2\Re z))`$ and the derivative term is $`\Re D_z/\ell`$. This proves (14) without any lower bound on $`s\log T`$.

Prime powers beyond the first in $`vP_1(z)`$ cost $`O(1)`$ by $`\sum_p v(\log p)p^{-1-2v}\ll1`$. In the **difference** $`P_0(v)-P_0(u+it)`$, the square terms cost
```math
\ll\sum_p p^{-1-2v}\min(1,(s+|t|)\log p)
                   \ll_\delta 1+\log(2+|y|).
```
Higher powers and the finitely many primes of $`S`$ cost $`O_A(1)`$. This proves (13).

The primes $`p\le Y`$ in all three $`U`$'s can be removed at a deterministic cost $`o(1)(w+\sqrt{T|t|})`$, uniformly on the line. For $`U_0`$ use (10), and for the others use $`O(s\sqrt Y\log(2Y))=o(w)`$. For fixed tests increase the cutoff to include their primes. Denote the remaining sums by $`U_j^*(y)`$, allowing a constant function for $`j=1`$.

### 5.2. Controlling all heights under both measures

For a small fixed $`\eta>0`$, let $`E_X`$ be the event that some $`j`$ and some real $`y`$ satisfy
```math
|U_j^*(y)|>\eta(w+\sqrt{w|y|}).
```
We claim
```math
\pi_0(E_X)+\pi_1(E_X)
                 \ll (1+M_g)e^{-c_3 w\log w}+X^{-c_4}.              \tag{15}
```
A bound at single heights with an extra factor $`T^C`$ would be inadequate for slowly growing $`w`$.

Take $`k=\lfloor\rho w\rfloor`$, with a sufficiently small fixed $`\rho>0`$ depending on $`\delta`$. For $`U=U_j^*(y)`$ or $`dU_j^*/dy`$, both $`|U|^{2k}`$ and $`gP^2|U|^{2k}`$ are admissible in (4) for large $`X`$. Indeed
```math
x^{2k}\le X^{8\rho/\delta},
```
and it suffices to take $`8\rho/\delta<1/200`$. The coefficient sum for $`U`$ is $`O_\delta(\sqrt x)`$, since each $`s\log p`$ is bounded on this support. Including the square $`P^2`$ and $`g`$ costs at most $`X^{b+o(1)}(C_\delta\sqrt x)^{2k}`$ in coefficient norm. Since $`k=O(w)=o(T)`$, the resulting error in (4) is $`O(X^{-c_4})`$ uniformly in $`y`$.

In the two product laws $`\mathbb E_0,\mathbb E_s`$, the remaining signs are independent of $`g`$ and have means $`O(p^{-1/2})`$. If $`U=\sum c_p\xi_p`$, then
```math
\sum |c_p|p^{-1/2}+\sum |c_p|^2\ll_\delta \log(2+|y|).
```
For the difference $`U_0^*`$ this follows by the same split as in (10)–(13). With at least one factor $`s\log p`$, exponential decay $`p^{-v}`$ and partial summation give $`O_\delta(1)`$. The $`4k`$-norm of $`U`$ is therefore at most
```math
C_\delta\left(\log(2+|y|)+\sqrt{k\log(2+|y|)}\right)=B(y).
```
For instance subtract the mean, split real and imaginary parts, use the exponential moment bound $`\exp(C t^2\sum|c_p|^2)`$ for the centered sum of independent bounded signs and integrate the resulting Gaussian tail. By (4) and the second line of (11) with $`Q=|U|^{2k}`$, it follows that
```math
\int |U|^{2k}\,(d\pi_0+d\pi_1)
               \ll (1+M_g) B(y)^{2k}+O(X^{-c_4}).
```

On a unit interval the supremum of a differentiable function to power $`2k`$ is bounded by $`2^{2k}`$ times the integral there of $`|U|^{2k}+|U'|^{2k}`$. Apply this on $`[n,n+1]`$ and its negative for $`n\ge0`$. The sum of the resulting Markov estimates is bounded using
```math
\sum_{n\ge0}
        \left(\frac{C_{\delta,\eta}
          (\log(3+n)+\sqrt{k\log(3+n)})}
                {w+\sqrt{wn}}\right)^{2k}
                                     \ll \exp(-c_3w\log w).
```
For $`n\le w`$ the expression inside the power is $`O(\sqrt{\log w/w})`$. For $`n>w`$ it is $`O(\log(3+n)/\sqrt n)\le n^{-1/4}`$ eventually. The transferred errors with the same denominator are summable with cost $`O(X^{-c_4})`$ after decreasing $`c_4`$ if necessary. This proves (15).

## 6. Passing to the true ratio

First fix $`\delta`$ and then $`\eta`$ sufficiently small in terms of $`a,c_0`$ of (7). Uniformly in $`y`$,
```math
1+\log(2+|y|)=o(w+\sqrt{w|y|})
```
because $`w\to\infty`$. Also $`v\log(2+|t|)=o(w+\sqrt{T|t|})`$. Thus outside $`E_X`$, (13) gives
```math
\log\frac{L_m(1)}{|L_m^S(1+u+it)|}
                   \le \tfrac12 a w+c_0\sqrt{T|t|}.
```
By (7) and (8), after taking the square root and integrating,
```math
\left|\sqrt{R_m(s)}-
       \sqrt{L_m(1)/L_H(1+s)}\,P_m\right|\ll e^{-c_5w}.
```
Indeed $`\Re z=-s/2`$ gives $`e^{-aw/2}`$ in (7) and $`T|t|=w|y|`$. The estimate is immediate for zero numerator.

On the exceptional set the completed Hadamard product gives the deterministic bound
```math
0\le R_m(s)\le
                \left(\frac{\sqrt{N_A}m}{2\pi}\right)^s
                      \Gamma(1+s)\ll_A e^w .
```
By (15) the squared difference integrated against $`\pi_0`$ there is at most $`O(e^w\pi_0(E_X)+\pi_1(E_X))`$, negligible even compared to any fixed negative power of $`w`$. Here $`w=o(T)`$ and $`M_g`$ grows at most polynomially in $`1+w`$. On the complement the preceding pointwise bound suffices since $`\pi_0(1)=O(1)`$. By (12) and the lower bound for $`M_g`$ in §3, the two $`L^2(\pi_0)`$ norms are asymptotic to $`\sqrt{M_g}`$. This proves (6), hence (1)–(2). In fact the same argument and Cauchy–Schwarz give
```math
\int g\,\left|R_m(s)-\frac{L_m(1) P_m^2}{L_H(1+s)}\right|d\nu_X
                                                      \ll e^{-c_6 w}. \tag{16}
```
There is no factor lost from $`\log T`$ or from the total coefficient norm of $`g`$ in this last bound.

## 7. Endpoint and scope

For $`X`$ fixed, the limit $`R_m(0+)`$ is exactly the indicator of analytic rank zero. The Goldfeld density input of the law note gives $`\nu_X\{\operatorname{rank}_{\rm an}>0\}=o(1)`$, since all these signs are even and the progression has positive density. Thus the mean at $`s=0+`$ tends to one. With a fixed nonnegative local test it tends to the squarefree expectation. The growing test has the same endpoint value one whenever
```math
2^{\pi(Y)}\,\nu_X\{\operatorname{rank}_{\rm an}>0\}\to0 .
```
Indeed $`0\le g_X\le2^{\pi(Y)}`$, and its unweighted expectation tends to one by (4). One can always let $`Y\to\infty`$ sufficiently slowly for this statement. Plain density zero alone gives no specified rate here. At shifts of (2) with $`s/\theta\to0`$ the limit one holds for **every** permitted $`Y`$. This agrees with that endpoint, although the argument for (16) requires $`sT\to\infty`$ and does not include $`sT`$ tending to a finite positive constant.

The law uses arithmetic rank-zero masses throughout the numerator of (16). The small shifts give a ratio of base $`L`$-values in §3 whose limiting behavior detects the order of vanishing. Their common leading coefficient cancels. In particular the normalization one in (1) does not compute the higher-rank regulator or the Tate–Shafarevich group of $`A`$. Nor does it permit replacing the prime-pair derivative weights of the central note by the unshifted numerator here.

The companion script [`incidence-character-cancellation-check.py`](../checks/incidence-character-cancellation-check.py) checks the local tilted distributions and residual expansions, and the finite-polynomial change of measure in (11), by rational arithmetic.
