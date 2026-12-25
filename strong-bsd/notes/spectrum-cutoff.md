# A uniform prime cutoff for the positive angular eigenfunctions

Use the rank-two assumptions of [the cone calculation](circle.md), its density $`f`$ of mean $`\mu`$, and the long angular sum $`\mathcal A_n`$ of [the angular calculation](circle-real.md), §4, with real test one. Use its prescribed polynomial, including all noncentral denominator zeros with multiplicities. Write
```math
A=2\Omega_E c/C_E,\qquad I=-\pi d/(2\sqrt R),\qquad t_0=2\mu .
```
The finite tests will be products of the mean-one eigenfunctions of [the interval calculation](spectrum-interval.md). They can detect rational square fibers at the actual heights of the short sums, with a prime cutoff below the typical long denominator. Their long angular mass has a different transition. In particular positive mixtures of these products cannot both remove the nonsplit fibers and preserve a nonzero long mass in the range below.

## 1. The two limits

Use parameters
```math
X=e^{\gamma n},\quad s=\lambda/n,\qquad
 0<\gamma_0\le\gamma\le\gamma_1<\infty,\qquad
                  0\le\lambda\le C\log n                          \tag{1}
```
for any fixed choices of these bounds. Put $`g_{p,0}=1`$ and
```math
F_{n,\lambda,\gamma}=\prod_{p\le X}g_{p,s},\qquad
 M_{s,X}=\prod_{p\le X}\frac{1-p^{-1-s}}{1-p^{-1+s}},\qquad
          F^\circ_{n,\lambda,\gamma}=F_{n,\lambda,\gamma}/M_{s,X}.
```
All three quantities are nonnegative. The use of the letter $`M`$ with subscripts here is distinct from $`M(z)=\int e^{zu}f(u)du`$. For $`t>0`$ define
```math
B(\lambda,\gamma,t)=
 \sum_{j\ge0}\frac{(-1)^j}{j!}
 \int_{\substack{x_i\ge\gamma\\\sum x_i\le t}}
       \left(2-e^{-\lambda(t-\sum x_i)}\right)
                  \prod_{i=1}^j(1-e^{-2\lambda x_i})\frac{dx_i}{x_i}.
```
This finite sum has $`j=0`$ term $`2-e^{-\lambda t}`$. The uniform long estimate is
```math
\boxed{\displaystyle
     \mathcal A_n(F_{n,\lambda,\gamma})
             = A e^{t_0\lambda}\big(B(\lambda,\gamma,t_0)+o(1)\big).} \tag{2}
```
For fixed $`\lambda,\gamma`$, let $`T_{\lambda,\gamma}`$ be the sum of the points of a Poisson process on $`(0,\gamma]`$ of finite intensity
```math
(e^{\lambda x}-e^{-\lambda x})\,\frac{dx}{x}.
```
Then
```math
\mathcal A_n(F^\circ_{n,\lambda,\gamma})\longrightarrow
                               A\Pr(T_{\lambda,\gamma}\le t_0).
                                                                    \tag{3}
```
When $`\lambda\to\infty`$ in (1), $`B(\lambda,\gamma,t_0)=2\rho(t_0/\gamma)+o(1)`$, where $`\rho`$ is the Dickman function, while the left side of (3) tends to zero.

For the rational directions use the actual primitive quartic $`\Delta(v)`$ of the abscissa pencil, with $`v\in\mathbb P^1(\mathbb Q)`$ in coprime integer coordinates. For fixed $`0<\xi<\gamma`$ choose any $`a`$ with $`0<a<(\gamma-\xi)/4`$. Uniformly for $`0<|\Delta(v)|\le e^{\xi n}`$ we have
```math
F^\circ_{n,\lambda,\gamma}(v)=
 \begin{cases}
  1+o(1),&\Delta(v)\ \text{a square},\\
  O(\exp(-c_0 e^{a\lambda})),&\Delta(v)\ \text{not a square}
                                                    \quad(\lambda\ge1)
 \end{cases}                                                        \tag{4}
```
for some $`c_0>0`$. In particular one may take $`\mu<\xi<\gamma<2\mu`$ and $`\lambda=C\log n`$ for $`C>1/a`$. Then (4) detects the rational points in the short average with negligible total error, whereas (3) tends to zero in this varying regime. No hypothesis on prime sums for the elliptic curve or zeros of the quadratic characters is needed.

## 2. The local factor in the long sum

At a good odd prime use the index $`k`$ and character $`\chi`$ of the local quadratic order. Let $`q=1/p,\ z=p^{-s},\ z'=p^{s-1},\ R_p=z'/z`$. For $`0\le s\le\delta`$, with $`\delta\le1/32`$, set
```math
b_{p,s}=p^{-1+s}-p^{-1-s}.
```
The interval calculation, (9), gives
```math
\begin{aligned}
  g_{p,s}&=1+\chi b_{p,s}+O(p^{-3/2+2\delta}) &&(k=0),\\
  \|g_{p,s}-1\|_\infty&\ll p^{-1+2s}\min(1,s\log p).
 \end{aligned}                                                       \tag{5}
```
Indeed its coefficient $`\tau`$ is
$`\beta R_p(1+O(p^{-1/2}))`$, where
$`\beta=(1-z^2)/(1-(z')^2)\ll\min(1,s\log p)`$.
The term at $`k=0`$ before normalization has increment
$`\chi\tau z/(1-\chi z')=\chi b_{p,s}+O(p^{-3/2+2\delta})`$.
The other directions have probability $`O(p^{-2})`$, and the geometric sum of powers of $`R_p`$ is bounded. The mean correction in the first line is $`O(p^{-3/2+2\delta})`$ by Hasse. Finitely many small primes can be absorbed into the bounds. At each fixed exceptional prime, $`\|g_{p,s}-1\|_\infty=O_p(s)`$. In fact $`K_s`$ in §1 of the interval calculation consists of its constant term $`(1-\beta R_p)P_0W_s`$ and an operator of supremum norm $`O_p(s)`$. On the special balls the conditional averages of $`W_s`$ are $`O_p(R_p^{-j/2})`$ at depth $`j`$, uniformly near zero by summing over valuations. Use $`\nu_p(s)\to\nu_p(0)>0`$, apply the decomposition to the eigenfunction and take its mean to obtain the bound.

Use a different variable $`w`$ for the long Dirichlet series. Write $`G_p`$ for the measure numerator of §3 of the angular calculation and
```math
L_p^*(w)=(1-p^{-1-2w})L_p(E,1+w)^{-1},\qquad
 J_{p,s}(w)=\frac{1-p^{-1-s-w}}{1-p^{-1+s-w}}.
```
For $`\Re w\ge-\delta`$, uniformly at good odd primes,
```math
\frac{\int g_{p,s}\,dG_p(p^{-w})}{L_p^*(w)J_{p,s}(w)}
                                  =1+O(p^{-3/2+5\delta}).         \tag{6}
```
Indeed the difference of the numerator from $`G_p^{\rm sc}(p^{-w})`$ has zero constant coefficient by normalization. At degree one the density of $`G_p`$ is $`(1-p^{-2})\chi\mathbf1_{k=0}`$. Its integral against $`g_{p,s}-1`$ is $`b_{p,s}+O(p^{-3/2+2\delta})`$ by (5), since at most four projective classes are branch classes. Higher degrees cost
$`O(p^{-1+2\delta}\sum_{j\ge2}p^{j\delta-(j-1)/2})`$
by the angular total variation estimates. Use
$`J_{p,s}(w)=1+b_{p,s}p^{-w}+O(p^{-2+4\delta})`$
and the explicit scalar numerator in the angular calculation. All local denominators are uniformly separated from zero.

Let $`H_{s,X}(w)`$ be the product of these ratios over $`p\le X`$, including the fixed exceptional ratios, with $`G_p^{\rm sc}/L_p^*`$ at primes above $`X`$. It is uniformly bounded and holomorphic on a neighborhood of the bounded contour used below, by (6) and the exceptional-prime total variation bounds. In particular
```math
H_{s,X}(0)=c+o(1)                               \tag{7}
```
uniformly in (1) by convergence at each fixed prime and the summable majorant. The long Dirichlet series for $`F_{n,\lambda,\gamma}`$ is
```math
D_0(w) H_{s,X}(w)\prod_{p\le X}J_{p,s}(w),\qquad
 D_0(w)=\frac{\zeta(2w)}{\zeta(1+2w)L(E,1+w)} .
```
Every coefficient of the last product is nonnegative. More precisely it is $`a_s(m)`$ if $`m`$ has no prime divisor above $`X`$, zero otherwise, where
```math
a_s(m)=m^{-1+s}\prod_{p\mid m}(1-p^{-2s}).
```
Include $`m=1`$. In particular the sum of these coefficients is $`M_{s,X}`$.

## 3. A moving cutoff in logarithmic length

The real Poisson error in the long sum is exponentially small since $`\|F_{n,\lambda,\gamma}\|_{L^1(\eta)}=1`$. This uses the conditional-average estimate of [the order coefficient calculation](circle-density.md), §5. Thus the long sum, up to that error, is
```math
\sum_{m:\ P^+(m)\le X} a_s(m) K_n(\log m),
\quad K_n(u)=-\frac{2\Omega_E}{2\pi i}
   \int_{\Re w=9/16} P(w)M(w)^{2n}D_0(w)H_{s,X}(w)e^{-uw}\,dw.      \tag{8}
```
Use $`P^+(1)=1`$. Absolute convergence on the original line justifies this expansion for each $`n`$. The kernel vanishes for $`u>2(32+1/32)n`$ by Dirichlet expansion and support of $`\Psi_{2n}`$.

As in §5 of the angular calculation, uniformly for $`u\ge0`$,
```math
K_n(u)=A_{s,X}\Pr(T_{2n}>u)+O(n^{-1/2}),\qquad
       A_{s,X}=\frac{2\Omega_E H_{s,X}(0)}{C_E},
```
where $`T_{2n}`$ is a sum of $`2n`$ independent variables of density $`f`$. Move just the bounded segment to $`\Re w=1/n`$. The pole at zero gives the survival integral, and the regular part is uniformly bounded by the local estimates and the prescribed polynomial. The integral of $`|M(w)|^{2n}`$ on this segment is $`O(n^{-1/2})`$. For $`u\ge t_0 n+n^{2/3}`$ there is the stronger bound $`K_n(u)=O(e^{-c_1 n^{1/3}})`$ by moving the bounded segment to $`c_2 n^{-1/3}`$ with $`c_2>0`$ small. Indeed on this line use $`|M(w)|\le M(\Re w)`$ and $`\log M(t)=\mu t+O(t^2)`$. The original tails and horizontal sides are exponentially small as before.

Write
```math
S_{s,X}(U)=\sum_{\substack{\log m\le U\\ P^+(m)\le X}}a_s(m),
 \qquad S_s(U)=\sum_{\log m\le U}a_s(m).
```
For $`0\le U\le C_1 n`$,
```math
S_s(U)\ll_{C_1} (1+\lambda)e^{sU}
```
by the Dirichlet series $`\zeta(1+w-s)/\zeta(1+w+s)`$ at $`w=s+1/n`$. In (8) discard $`u>t_0 n+n^{2/3}`$ at exponentially small cost in $`n^{1/3}`$, using support, this bound and $`\lambda=O(\log n)`$. The total $`O(n^{-1/2})`$ error on the remaining range is $`o(e^{\lambda t_0})`$. By positivity of the coefficients and concentration of $`T_{2n}`$, the remaining survival sum lies between
```math
(1-O(e^{-c_3 n^{1/3}})) S_{s,X}(t_0 n-n^{2/3})
                         \quad\text{and}\quad S_{s,X}(t_0 n+n^{2/3}).
                                                                    \tag{9}
```
Here the survival sum denotes the sum with the probability as weight, before multiplication by $`A_{s,X}`$.

## 4. Evaluation of the restricted positive sum

First, uniformly on $`0\le U\le C_1 n`$,
```math
e^{-sU}S_s(U)=2-e^{-sU}+o(1).                    \tag{10}
```
At $`s=0`$ this is exact. For $`s>0,\ U\ge n^{2/3}`$, put $`j=\lfloor n^{1/3}\rfloor`$ and let $`V_j`$ have density $`\Phi_j`$. By positivity we may bound $`S_s(U)`$ from below and above by $`\mathbb E S_s(u+V_j)`$ at $`u=U-(32+1/32)j`$ and $`u=U`$. The inverse integral for each expectation on $`\Re w=s+1/n`$ has integrand
```math
e^{uw}M(w)^j\frac{\zeta(1+w-s)}
                                  {w\,\zeta(1+w+s)} .
```
Move the bounded segment $`|\Im w|\le13/16`$ to a small fixed negative real part. Choose the shift to avoid all zeta zeros in this compact neighborhood of the line $`\Re(1+w+s)=1`$, using nonvanishing there. The original tails and horizontal edges are exponentially small in $`j`$ up to polynomial factors in $`n`$, since $`e^{u(s+1/n)}\ll n^{O(1)}`$, the original zeta quotient is $`O(n^2)`$, and the bound on $`M`$ from the cone calculation applies. The left edge is exponentially small as well. The two residues give
```math
\frac{e^{su}M(s)^j}{s\zeta(1+2s)}
                     +\frac{\zeta(1-s)}{\zeta(1+s)}.
```
Since $`sj=o(1)`$, both bounds give (10). For smaller $`U`$ use monotonicity between zero and $`n^{2/3}`$.

Remove the primes above $`X`$ by multiplying the full series by
$`\prod_{p>X}J_{p,s}(w)^{-1}`$.
The coefficient at $`p^k,\ k\ge1`$, in each inverse is
$`-b_{p,s}p^{-(k-1)(1+s)}`$. In the formula for $`e^{-sU}S_{s,X}(U)`$, after extracting the weight $`p^{-ks}`$, it becomes
```math
-\frac{1-p^{-2s}}{p}\ p^{-(k-1)(1+2s)} .
```
The remaining unrestricted sum is of the form (10). For $`U=nt,\ 0<t\le C_1`$, only a bounded number of excluded primes can occur, since every such prime exceeds $`e^{\gamma_0 n}`$. Their absolute first-power weights have bounded sum by Mertens' theorem. Higher powers and repeated primes upon passing to ordered tuples cost $`O(e^{-\gamma_0 n})`$ by the sum of $`p^{-2}`$. Hence (10) gives
```math
\begin{split}
 e^{-sU}S_{s,X}(U)
  ={}&\sum_{j\ge0}\frac{(-1)^j}{j!}
  \sum_{\substack{p_i>X\\\sum \log p_i\le U}}
        (2-e^{-s(U-\sum\log p_i)})
                          \prod_{i=1}^j\frac{1-p_i^{-2s}}{p_i}
    +o(1)\\
  ={}& B(\lambda,\gamma,t)+o(1).                                  \tag{11}
 \end{split}
```
For the last line the measures $`\sum p^{-1}\delta_{\log p/n}`$ on $`[\gamma_0,C_1]`$ have distribution functions differing from those of $`dx/x`$ by $`o(1)`$, with common starting point. In each variable the bounded integrand including its cutoff has uniformly bounded variation, by monotonicity of its individual factors. Successive partial summation therefore gives the stated uniform error. The two shifts $`t=t_0\pm n^{-1/3}`$ in (9) change $`B`$ by $`O((1+\lambda)n^{-1/3})`$, by bounding the new boundary slabs and differentiating only the exponential in the interior. They also change $`e^{\lambda t}`$ by a relative $`o(1)`$. Combining (7)–(11) proves (2).

For bounded $`\lambda`$ one can see the probability interpretation directly. Regard $`a_s(m)/M_{s,X}`$ on $`P^+(m)\le X`$ as a probability distribution. The logarithm of its Laplace transform at argument $`v\ge0`$ for $`\log m/n`$ is
```math
\sum_{p\le X}\log\frac{J_{p,s}(v/n)}{J_{p,s}(0)}
         \longrightarrow
        \int_0^\gamma (e^{-v x}-1)(e^{\lambda x}-e^{-\lambda x})\frac{dx}{x}.
```
Indeed the higher prime powers vanish by dominated convergence and the first powers give a Mertens sum. The segment near zero is harmless since the difference of the exponentials is $`O_\lambda(x)`$, and $`\sum_{p\le T}\log p/p\ll\log(2T)`$. Similarly
$`\log M_{s,X}\to\int_0^\gamma(e^{\lambda x}-e^{-\lambda x})dx/x`$.
This proves the convergence in distribution for fixed parameters to $`T_{\lambda,\gamma}`$. There is no atom at $`t_0>0`$, giving (3).

For $`\lambda\to\infty`$, dominated convergence in the bounded integrals of $`B`$ gives $`2\rho(t/\gamma)`$ for $`t>0`$, uniformly on compact positive ranges of $`t,\gamma`$. Here
```math
\rho(u)=\sum_{j\ge0}\frac{(-1)^j}{j!}
          \int_{x_i\ge1,\,\sum x_i\le u}\prod_{i=1}^j\frac{dx_i}{x_i}.
```
Indeed this is one for $`0\le u\le1`$. Scaling the variables by $`u`$ and differentiating at the lower boundaries gives $`u\rho'(u)=-\rho(u-1)`$ for $`u>1`$. The resulting relation $`u\rho(u)=\int_{u-1}^u\rho(v)dv`$ proves strict positivity by the first-zero argument. On the other hand
```math
\log M_{s,X}\gg_{\gamma_0}e^{\lambda\gamma_0/2}
                           \quad(\lambda\ge1)
```
by the primes in $`[e^{\gamma_0 n/2},e^{\gamma_0 n}]`$ and the first powers of the logarithms. This proves the vanishing of the normalized analytic mass in the growing regime.

## 5. Uniform separation on rational slopes

The comparison of local factors in (5) gives, for $`0<|\Delta(v)|\le e^{\xi n}`$,
```math
\log F^\circ_{n,\lambda,\gamma}(v)
  =-\sum_{\substack{p\le X,\ p\in\mathcal P\\ p\nmid\Delta(v)}}
       (1-\chi_D(p))\frac{p^s-p^{-s}}p+o(1),                       \tag{12}
```
where $`\mathcal P`$ is the set of good odd primes and $`\Delta(v)=D f_0^2`$ with $`D`$ fundamental or one. Indeed off the displayed exceptional primes the errors after taking logarithms are summable uniformly by (5), and tend to zero at each fixed prime. At primes dividing $`\Delta(v)`$ both logarithms cost
$`O(s\log p\,p^{-1+2s})`$ for large $`p`$. Sum over all $`p\le n`$ and then over the remaining factors of $`\Delta(v)`$ to get $`O(s\log(2n))=o(1)`$, using $`\sum_{p\mid\Delta(v)}\log p\le \xi n`$. Each fixed exceptional factor tends uniformly to one. This proves (12), including the first line of (4).

For the second line one needs large primes with negative character values. Here is an unconditional bound with a cutoff just above the conductor. For any nonprincipal primitive real quadratic character $`\chi`$ of conductor $`d_0`$ and $`L=\log X\ge1`$,
```math
\sum_{p\le X}(1-\chi(p))\frac{\log p}p
                      \left(1-\frac{\log p}L\right)
                  \ \ge\ \frac{L-\log d_0}{2}-O(1).              \tag{13}
```
To prove this first take $`1<\sigma\le2`$. The logarithmic derivative of the completed $`L`$-function has nonnegative real part at $`\sigma+it`$. In fact its entire function of order one is even about $`1/2`$ by the real quadratic functional equation. Pair its Hadamard factors at $`\rho,1-\rho`$, retaining the possible central zero. The exponential linear term vanishes by evenness, and each logarithmic derivative term has nonnegative real part since the zeros have real part at most one. Thus, by the gamma factor,
```math
\Re\frac{-L'}{L}(\sigma+it,\chi)
             \le\tfrac12\log d_0+O(\log(2+|t|)).
```
Integrate against the nonnegative probability density
$`(1-\cos Lt)/(\pi L t^2)`$. Its transform in the convention $`e^{itu}`$ is $`(1-|u|/L)_+`$ and its logarithmic moment is bounded uniformly for $`L\ge1`$. Expand the absolutely convergent logarithmic derivative and then let $`\sigma\downarrow1`$ in the resulting finite sum. Prime powers beyond the first cost $`O(1)`$. Subtract from the corresponding unweighted prime sum $`L/2+O(1)`$, which follows by partial summation from $`\sum_{p\le u}\log p/p=\log u+O(1)`$. This proves (13).

For $`D\ne1`$ we have $`\log|D|\le\xi n`$. The primes below $`e^{a n}`$ cost at most $`2an+O(1)`$ on the left of (13). Primes above this lower bound dividing $`\Delta(v)`$ cost $`O(n e^{-an})`$. Since $`2a<(\gamma-\xi)/2`$, it follows that
```math
\sum_{\substack{e^{a n}<p\le X,\ p\in\mathcal P\\p\nmid\Delta(v)}}
                            \frac{1-\chi_D(p)}{p}\gg_{\gamma,\xi,a}1 .
```
The factor $`p^s-p^{-s}`$ there is $`\gg_a e^{a\lambda}`$ for $`\lambda\ge1`$. This proves (4).

For the actual short sum use the unshifted weight $`W_t(v)`$ of §6 of the order coefficient calculation. Choose
```math
\mu<\xi'<\xi<\gamma,\qquad
             0<a<(\gamma-\xi)/4,\qquad \lambda=C\log n,\quad C>1/a .
```
Then
```math
\int_{t\le\xi' n}\Phi_n(t)
          \sum_{\Delta(v)>0}W_t(v)F^\circ_{n,\lambda,\gamma}(v)\,dt
                                     = I+o(1).                     \tag{14}
```
Indeed on this support the fourth power of the naive slope height is $`O(e^t)`$, so $`\Delta\le e^{\xi n}`$ for large $`n`$. All nonsquare terms together are negligible by (4) even with the crude bound $`O(e^{\xi'n/2})`$ for the number of slopes. On square values the averaged absolute radial mass is bounded by the lattice estimate of §2 of the first calculation applied with the absolute ray kernel, which is integrable with rapid tails. Thus the uniform multiplicative error $`o(1)`$ remains $`o(1)`$. The finitely many missing branch points have negligible total radial weight, and the rational point terms above the cutoff have exponentially small average by the bounded-variable exponential moment estimate. This proves (14) by (8) of the cone calculation, without any change in the short heights.

## 6. Positive mixtures

There is a uniform obstruction to a common positive normalization. Within (1) take any finite positive measures $`\sigma_n`$ on the parameter pairs and form
```math
T_n=\int F^\circ_{n,\lambda,\gamma}\,d\sigma_n .
```
This includes arbitrary nonnegative scalar multiples of the unnormalized products by absorbing $`M_{s,X}`$. If $`T_n`$ stays bounded at a single fixed nonbranch rational split slope, and tends to zero at a single fixed nonsquare slope with nonzero discriminant, then
```math
\mathcal A_n(T_n)\longrightarrow0 .    \tag{15}
```
Indeed at the split slope all normalized values tend to one uniformly by (12), so the measures have bounded mass. At the nonsquare slope the values are bounded below away from zero for $`\lambda`$ in each fixed bounded interval. In (12) use $`p^s-p^{-s}\ll_{\gamma_1,L}(\log p)/n`$ for $`\lambda\le L`$ and Mertens' bound. Hence the mass of every bounded $`\lambda`$-interval tends to zero. By (2) and the lower bound on $`M_{s,X}`$, the normalized analytic sums are uniformly bounded and tend uniformly to zero on the remaining tail as $`L\to\infty`$. Finite-$`n`$ integration against the angular measures is legitimate since only finitely many prime sets occur and the local products are bounded at each $`n`$. This proves (15).

The two fixed slopes exist on every rank-two curve. There are infinitely many rational points and only finitely many branch points. For a nonsquare with positive real discriminant one may prescribe a nonsplit direction modulo a sufficiently large good prime using Hasse and then choose a rational lift in an open real split interval.

Thus preserving the split values and suppressing the nonsplit ones cannot preserve the long mass by a positive mixture of these full products in (1). This argument does not exclude weights with signs or a restriction coupling the local choices by their total denominator. The absolute comparison $`8I^2/\pi^2=\#\mathrm{Ш}(E) A`$ remains open.
