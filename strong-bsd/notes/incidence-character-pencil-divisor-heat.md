# A common divisor for the analytic coefficient and the Selmer multiplicity

Use the rank-two setup, including the full logarithmic abscissa height, of [`incidence-character-pencil-divisor-index.md`](incidence-character-pencil-divisor-index.md). For $`t\to\infty`$ put
```math
h=t(\log t)^2,\qquad z=1/t,\qquad
                        T=\delta\log t,\qquad 0<\delta<1.
```
Use one Jordan divisor $`D`$ of $`B_h`$ with parameter $`z`$. The weights and their sum are
```math
w(P)=\mathbf1_{H(P)\le h}\,e^{-g_*(P)/t}\mathbf1_{B(P)\mid D},
                  \qquad X_t=\sum_P w(P).
```
In particular $`w(O)=1`$. With $`b`$ the analytic rank, take the analytic statistic of [`incidence-character-pencil-divisor-law.md`](incidence-character-pencil-divisor-law.md),
```math
W=T^b\sum_{n\mid D}\gamma(n)\psi\big((\log n)/T\big),
              \qquad \psi(x)=(-x)^b/b!\ \text{near }0,
```
where $`\psi`$ is smooth with compact support in $`(-1,1)`$. Use $`K_0,g_b`$ from (2), (7) there, so $`K_0g_b=C_E/(\Omega_E c)`$. We prove two facts about sharing this random divisor.

* Even conditioning on any tuple of rational points surviving, uniformly in the tuple, the leading mean of $`W`$ is unchanged. A quantitative bound also holds for its conditional variance.
* The matrix of the differences of the sampled Kummer classes has a unit eigenvalue of multiplicity $`\#\mathcal X[m]`$ simultaneously for every $`m`$ with probability tending to one. Here $`\mathcal X`$ is the Tate–Shafarevich group. On the explicit curve with integral generators the multiplicity is exact for every sample at large enough $`t`$. A single trace estimates it in a growing range of $`m`$.

The resulting comparison in §4 isolates the scalar still needed for the leading-term formula.

## 1. Conditioning on any set of divisibilities

For every $`L\mid B_h`$, let $`\mathcal D_L=\{D:L\mid D\}`$. Then
```math
\boxed{\begin{aligned}
   \left|\mathbb E[W\mid\mathcal D_L]-\mathbb E W\right|
                              &\ll_{E,\psi,\delta} t^{-1+\delta/2},\\
   \operatorname{Var}(W\mid\mathcal D_L)
                              &\ll_{E,\psi,\delta} (\log t)/t .
 \end{aligned}}                                                       \tag{1}
```
Here conditioning means restricting to the event $`D`$ is divisible by $`L`$, of probability $`L^{-1/t}`$. The bounds are independent of the probability of the event.

Indeed $`W`$ only uses squarefree divisors supported on $`p\le e^T`$ outside $`S`$. Among these primes the conditioning forces $`p\mid D`$ for $`p\mid L`$ and leaves the other presence indicators independent with probabilities $`p^{-z}`$. Thus the Mellin integral (11) of the divisor law for the first moment acquires the multiplier
```math
R_L(s)=\prod_{\substack{p\mid L,\ p\le e^T\\ p\notin S}}
                       \frac{1+\gamma_p p^{-s}}
                            {1+\gamma_p p^{-s-z}} .
```
For the mixed second moment, multiply by $`R_L(s)R_L(w)`$ and omit these primes from the product $`\mathcal P(s,w;z)`$ of (10) there. A forced indicator has zero covariance. On the shifted lines $`\Re s,\Re w\ge1/T`$,
```math
|R_L(s)-1|\ll_E z\sum_{p\le e^T}\frac{\log p}{\sqrt p}
                         \ll_E z e^{T/2}
```
by Hasse, the bound $`|\gamma_p|<1/4`$ and Chebyshev. The covariance product with any primes omitted is $`1+O_E(zT)`$ by its absolute estimate. Finally, writing $`\varphi(x)=e^x\psi(x)`$, the divisor-law proof gives
```math
\int_{\mathbb R}
       T^b |G(z+(1-iv)/T)\widehat\varphi(v)|\,dv\ll_{E,\psi}1 ,
```
by its Taylor estimate near zero and rapid decay outside. The same contour shifts are valid with the bounded additional factors. This proves (1).

For example, let $`U=\sum_{L\mid B_h} c_L\mathbf1_{L\mid D}`$ with arbitrary deterministic $`c_L\ge0`$ and $`\mathbb E U>0`$. Then
```math
\begin{aligned}
       \frac{\mathbb E[WU]}{\mathbb E U}
                   &=\mathbb E W+O(t^{-1+\delta/2}),\\
       \frac{\mathbb E[(W-\mathbb E W)^2U]}{\mathbb E U}
                   &\ll(\log t)/t .
 \end{aligned}                                                       \tag{2}
```
The proof is just a positive weighted mean of (1). This includes any deterministic nonnegative sum of products of the weights $`w(P)`$, with any restrictions on the tuples, since the event for a product is divisibility by a single least common multiple. In particular selecting a rare coset or making the tuple length grow does not affect the leading analytic mean. The positivity restriction matters for this uniform assertion.

## 2. An integer multiplicity for all levels at once

For $`m\ge1`$ write $`S_m=\operatorname{Sel}_m(E/\mathbb Q)`$ and let $`\kappa_m:E(\mathbb Q)\to S_m`$ be the Kummer map. Put $`K_m=\operatorname{im}\kappa_m`$, $`k_m=|K_m|=m^2 d_m`$ with $`d_m=|E(\mathbb Q)[m]|`$, and $`x_m=|\mathcal X[m]|`$. The Selmer exact sequence gives $`|S_m|=k_m x_m`$. No finiteness of $`\mathcal X`$ is assumed.

Push forward the sampled weights to $`K_m`$ and make a stochastic matrix on $`S_m`$,
```math
\begin{aligned}
  X_a&=\sum_{\kappa_m(P)=a}w(P),\qquad \nu(a)=X_a/X_t,\\
  M_m(u,v)&=\sum_{a\in S_m}\nu(a)\nu(a+v-u)
        =X_t^{-2}\sum_{\kappa_m(Q-P)=v-u}w(P)w(Q).
 \end{aligned}                                                       \tag{3}
```
Extend $`\nu`$ by zero off $`K_m`$. Every character $`\chi`$ of $`S_m`$ has eigenvalue $`|\sum_a\nu(a)\chi(a)|^2`$. This is one exactly when $`\chi`$ is trivial on the subgroup generated by the support of $`\nu`$, since zero belongs to that support. If the surviving rational points generate $`E(\mathbb Q)`$, the subgroup is $`K_m`$ for every $`m`$, so
```math
\boxed{\displaystyle
        \dim\ker(1-M_m)=x_m,\qquad
        \lim_{j\to\infty}M_m^j(u,v)
                   =\frac{\mathbf1_{v-u\in K_m}}{k_m}.}              \tag{4}
```
The limit is for each finite $`m`$ and each such sample. There is no assertion of a uniform spectral gap.

Take any fixed generating set $`P_1,\ldots,P_s`$ including torsion generators and let $`B_{\rm gen}`$ be the least common multiple of their $`B(P_i)`$. For $`h`$ above their heights the probability that all survive is $`B_{\rm gen}^{-1/t}=1-O_E(1/t)`$ for this fixed choice. This single event works for every $`m`$. For the curve
```math
y^2=x(x-10)(x-17)
```
one can take $`(1,12),(8,12),(0,0),(10,0)`$, using the rank, saturation and torsion calculation in §§4–5 of [`cassels-full-analytic.md`](cassels-full-analytic.md) and the two-descent there referenced. These are integral points of the minimal equation, so $`B_{\rm gen}=1`$. Thus for this curve and sufficiently large $`t`$, (4) holds deterministically on every divisor outcome.

## 3. Trace without iteration

Even without taking powers, there is the estimate, uniformly for $`m^2\le t`$,
```math
0\le \mathbb E\left[\frac{\operatorname{tr}M_m}{x_m}-1\right]
          \ll_E \frac{m^2\log t}{t}+e^{-c_E t/m^2}
                           \qquad(c_E>0).                            \tag{5}
```
In fact the relative excess is
```math
\frac{\operatorname{tr}M_m}{x_m}-1
                    =\frac{k_m}{X_t^2}
                               \sum_{a\in K_m}(X_a-X_t/k_m)^2 ,
```
and is always bounded by $`k_m`$. Since the individual weight covariances are nonnegative by (7) of the divisor-index note,
```math
\sum_{a\in K_m}\operatorname{Var}(X_a)
                     \le\operatorname{Var}(X_t)\ll_E t\log t.
```
Also $`\mathbb E X_a`$ is the truncated Gaussian mass on one coset of $`mE(\mathbb Q)`$. For all these cosets
```math
\mathbb E X_a=\frac{\theta_t}{k_m}
                     \left(1+O_E(e^{-c_E t/m^2})\right)+O_{E,N}(t^{-N}).
```
Indeed the coset has $`d_E/d_m`$ torsion choices above each free vector in its class modulo $`m\Gamma`$. Poisson summation on $`m\Gamma`$ gives the identical zero-frequency mass for each free class and an absolute bound for the relative remaining terms by $`\sum_{\ell\in\Gamma^\vee\setminus\{0\}}\exp(-2\pi^2 t\|\ell\|^2/m^2)`$ in the dual height norm. For $`t/m^2\ge1`$ this is $`O_E(e^{-c_E t/m^2})`$. The Gaussian tail beyond $`h`$ is bounded by the total omitted mass.

On $`X_t\ge\theta_t/2`$ use the last bounds and the inequality
$`\sum_a(X_a-X_t/k_m)^2\le\sum_a(X_a-\theta_t/k_m)^2`$.
On the complement the probability is $`O_E((\log t)/t)`$ by the variance bound and the small first-moment error. As $`k_m\le d_E m^2`$, this proves (5). In particular the relative trace tends to one in $`L^1`$ if $`m^2\log t=o(t)`$. The projection in (4) is exact on the stated event and does not need this growth restriction.

## 4. The actual comparison

Let $`\mathcal R_{m,t}(D)`$ denote the sampled average over all $`m`$-Selmer classes, evaluated by the two rational arguments of §5 of [`incidence-character-pencil-energy.md`](incidence-character-pencil-energy.md). Explicitly
```math
\mathcal R_{m,t}(D)=
       \frac{d_m}{|S_m|}\sum_{\xi\in S_m}
                  \sum_{\kappa_m(Q-P)=\xi} w(P)w(Q)
                =\frac{X_t^2}{m^2 x_m}.                              \tag{6}
```
For each pair the difference chooses a unique soluble class, and $`d_m`$ counts its rational lifts. Thus (6) is a samplewise identity. The factor $`m/(2\pi t)`$ below puts the Gaussian at the scale in (17) of the energy note. Define
```math
Y_{m,t}=K_0 W\left(\frac{m}{2\pi t}\right)^2
                                      \mathcal R_{m,t}(D).
```
Then
```math
\boxed{\displaystyle
        x_m Y_{m,t}\ \longrightarrow\
                    B_E:=\frac{C_E d_E^2}{\Omega_E c R_E}
                    \quad\text{in }L^1,\ \text{uniformly in }m.}    \tag{7}
```
Indeed the left side is independent of $`m`$ by (6). By (2) with $`U=X_t^2`$, the $`L^1`$ cost of replacing $`W`$ in it by $`\mathbb E W`$ is $`O(\sqrt{(\log t)/t})`$, and the expectation cost is $`O(t^{-1+\delta/2})`$. By (7)–(9) of the divisor-index note, $`X_t^2/\theta_t^2\to1`$ in $`L^1`$ with the same square-root error. Now $`\theta_t/t\to2\pi d_E/\sqrt{R_E}`$ with exponentially small error by Poisson summation. Equation (9) of the divisor law gives $`\mathbb E W=g_b+O_N((\log t)^{-N})`$ for every fixed $`N`$. This proves (7) with $`L^1`$ error $`O_N((\log t)^{-N})`$, the constants depending also on the curve and the test.

When the two ranks both equal two, the strong leading-term assertion together with finiteness of $`\mathcal X`$ is equivalent to $`Y_{m,t}\to1`$ in $`L^1`$ along $`t\to\infty,\ m=n!,\ n\to\infty`$. In fact the increasing orders $`x_{n!}`$ exhaust the torsion group $`\mathcal X`$. If they are unbounded, (7) gives zero in that limit. Otherwise they stabilize to $`|\mathcal X|`$, and the limit is $`B_E/|\mathcal X|`$. On the explicit curve above, $`c=16=d_E^2`$, so the numerator of this last quotient is $`L''(E,1)/(2\Omega_E R_E)`$.

There is an exact source of integrality on the same sample in (4). Its proof uses the actual Kummer subgroup in the finite Selmer group. The comparison (7) uses the total rational mass. In particular (2) applies even when that mass is restricted to tuples defining a chosen soluble class. It gives the same leading analytic coefficient for every such positive conditioning. Consequently the integer multiplicity in (4) does not prove $`B_E=x_m`$ for large divisible $`m`$. An independent identification of the analytic normalization with that multiplicity remains necessary.

## 5. Checks

The companion check compares direct Jordan expectations on a finite divisor lattice with the conditional first and mixed second products for all possible conditioning divisors. It checks (3)–(6) on finite abelian groups by exact rational linear algebra, including a sample where the support generates a proper subgroup and the unit multiplicity increases. Those are checks of the finite identities and their hypotheses.

The companion calculation is in [`incidence-character-pencil-divisor-heat-check.py`](../checks/incidence-character-pencil-divisor-heat-check.py).
