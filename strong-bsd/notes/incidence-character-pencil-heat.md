# Convolving the local singular kernel with the Green function

Use the minimal tangent $`g_v`$, probability $`\mu_v`$, Mellin integral $`M_v(z)`$ and normalized factor $`A_v(z)`$ of [`incidence-character-pencil-energy.md`](incidence-character-pencil-energy.md). For real $`0<z<1`$ write
```math
F_{v,z}(P)=\frac{e^{(1-z)g_v(P)}}{M_v(z)},\qquad
        k_{v,z}(P)=e^{-z g_v(P)},\qquad \bar g_v=\int g_v\,d\mu_v.
```
The value of $`k_{v,z}`$ at the origin is zero by continuity in this note. In rational sums we handle the origin separately. Write convolution with Haar probability as $`*`$.

We give the following exact passage from the singular kernel to the exponential for the rational height. For all sufficiently small $`z>0`$, simultaneously at every place,
```math
\boxed{\begin{aligned}
       k_{v,z} &= M_v(1+z)-z F_{v,z}*G_{v,z},\\
       G_{v,z} &=\beta_{v,z}(g_v-\bar g_v)+L_{v,z}.
   \end{aligned}}                                                    \tag{1}
```
At every good prime the correction $`L_{v,z}`$ is zero, and (1) holds for the whole interval $`0<z<1`$. At the finitely many bad primes the correction factors through a fixed finite quotient. At the real place it is continuously differentiable. At each place $`\beta_{v,z}\to1`$ and $`L_{v,z}\to0`$ uniformly in the point variable, in $`C^1`$ at infinity. The range of $`z`$ and the convergence are distinct assertions. The convergence of the coefficients as $`z\to0`$ is not uniform in the primes.

A direct product of the signed integrals in (1) has divergent absolute mass. We exhibit this failure and give positive formal-group probabilities recovering the same local heat factors. They lead to a sampling law on actual rational denominators.

## 1. Formal group convolution

At a finite prime let $`E_j`$ denote the formal subgroup of depth $`j\ge1`$ and $`n_p=[E(\mathbb Q_p):E_1]=p V_p`$, using the measure $`V_p=\int|\omega|_p`$. At good primes this is $`\# E(\mathbb F_p)`$. Put $`\ell(P)=\sum_{j\ge1}\mathbf1_{P\in E_j}`$, so that $`\ell(O)=+\infty`$. In minimal coordinates, $`2\ell(P)=\max(0,-v_p(x(P)))`$ off $`O`$. On the formal kernel $`g_p=\ell\log p`$, and at good reduction the same holds on the whole group off $`O`$.

Let $`\mu_j`$ be uniform probability on $`E_j`$ and $`u=p^{-z}`$. Consider
```math
\mathcal I_{p,z}=(1-u)\sum_{j\ge1}u^{j-1}\mu_j,
                         \qquad z>0 .
```
These probabilities form a convolution semigroup. Indeed $`\mu_i*\mu_j=\mu_{\min(i,j)}`$, and the minimum of two independent geometric variables of the indicated form has the sum of the exponents as parameter. Equivalently, at a nontrivial character of depth $`j`$, meaning that $`E_j`$ is the first of these subgroups on which it is trivial, the multiplier is $`u^{j-1}`$. This includes the nontrivial characters factoring through $`E/E_1`$.

We identify these measures with their densities relative to $`\mu_p`$. Put
```math
c_p(z)=\frac{p^{1-z}-1}{n_p(1-p^{-z})},\qquad
                b_p=\frac{\log p}{n_p(1-p^{-1})}.
```
Here $`c_p(z)`$ is a scalar in the local calculation, distinct from a component order. We have the exact density identities
```math
p^{(1-z)\ell}=1+c_p(z)\mathcal I_{p,z},\qquad
               \ell\log p=b_p\mathcal I_{p,1} .                     \tag{2}
```
The first holds off the origin for every $`z>0`$, interpreted at one by continuity. To see it, the density of $`\mu_j`$ is $`n_p p^{j-1}\mathbf1_{E_j}`$, and summing the finite geometric series at a point of finite depth gives (2). At the origin for $`z>1`$, the first equality extends with left side zero.

In particular
```math
\boxed{\displaystyle
       p^{-z\ell(P)}
       =1-\frac{(1-u)(1-p^{-1})}{1-p^{-1}u}\,
                        (\mathcal I_{p,z}*\ell)(P).}                 \tag{3}
```
This uses $`\mathcal I_{p,z}*\mathcal I_{p,1}=\mathcal I_{p,1+z}`$. Equivalently, if $`J`$ has $`\Pr(J=j)=(1-u)u^{j-1}`$, the left side is $`\Pr(P\notin E_J)`$. This second interpretation uses only nonnegative tests. The value at $`O`$ in (3) is zero. The convolution is continuous, since the density of $`\mathcal I_{p,z}`$ is in some $`L^a`$ with $`a>1`$ and $`\ell`$ belongs to every finite $`L^b`$.

## 2. Haar probability on the full local group

At a good prime, $`M_p(z)=1+c_p(z)`$, and
```math
F_{p,z}\mu_p=(1-r_p(z))\mu_p+r_p(z)\mathcal I_{p,z},
 \qquad r_p(z)=\frac{c_p(z)}{M_p(z)} .
```
In this formula $`\mathcal I`$ on the right is the measure. For $`0<z<1`$, this is a convex combination. The multiplier $`r_p(z)`$ is $`q_p(z)`$ of (2) of [`incidence-character-pencil-coherent.md`](incidence-character-pencil-coherent.md). In particular the family is ordered by convolution. For $`0<z<z'<1`$ convolve $`F_{p,z}\mu_p`$ with the probability
```math
\left(1-\frac{r_p(z')}{r_p(z)}\right)\mu_p
                 +\frac{r_p(z')}{r_p(z)}\mathcal I_{p,z'-z}
```
to obtain $`F_{p,z'}\mu_p`$, since $`c_p(z)`$ decreases in this interval.

By (2) and (3), formula (1) holds with
```math
\boxed{\displaystyle
     \beta_{p,z}=
       \frac{(1-p^{-z})(1-p^{-1})}{z\log p\,(1-p^{-1-z})}
                                                   \frac{M_p(z)}{c_p(z)} .} \tag{4}
```
Indeed the constant term of $`k_{p,z}`$ is $`M_p(1+z)`$. For any nontrivial character of depth $`j`$ its coefficient is
$`c_p(1+z)p^{-(1+z)(j-1)}`$.
The coefficient of $`F_{p,z}*(g_p-\bar g_p)`$ is
$`b_p r_p(z)p^{-(1+z)(j-1)}`$, giving (4). Since $`(1-p^{-z})/(z\log p)\to1`$ and $`M_p(z)/c_p(z)\to1`$, this proves the asserted coefficient limit.

At a bad prime $`g_p-\ell\log p`$ factors through some fixed $`E/E_a`$, vanishes on $`E_1`$, and is bounded. This follows from the duplication error in §1 of [`incidence-character-mahler.md`](incidence-character-mahler.md). The error is locally constant with finite image on the compact group. After choosing one open subgroup fixing the error under translation, the same subgroup fixes the errors at every doubling and hence their convergent sum. As a result the differences $`e^{(1-z)g_p}-p^{(1-z)\ell}`$ and $`k_{p,z}-p^{-z\ell}`$ also factor through $`E/E_a`$. On $`E_1`$ the differences are zero, and off it $`\ell=0`$.

The previous coefficient proof with (4) therefore applies to all depths $`j>a`$. For each remaining nontrivial character $`\chi`$ set
```math
\widehat G_{p,z}(\chi)=
                  -\frac{\widehat k_{p,z}(\chi)}
                                {z\widehat F_{p,z}(\chi)},\qquad
                    \widehat G_{p,z}(1)=0.                         \tag{5}
```
At fixed $`p`$, $`F_{p,z}\mu_p`$ converges weakly to the point mass at $`O`$ since the integral outside any neighborhood stays bounded and $`M_p(z)\to+\infty`$. Thus the finitely many denominators after removing $`z`$ tend to one. Also $`(k_{p,z}-1)/z\to-g_p`$ in $`L^1`$ by the integrable logarithmic singularity and bounded negative part. Consequently the correction in (1) is supported on those finitely many frequencies and tends uniformly to zero. This proves (1) at bad reduction for small $`z`$. The identity is pointwise by continuity of the convolution, as in §1.

## 3. The real inverse kernel

At the real place
```math
\boxed{\displaystyle
              \beta_{\infty,z}=\frac{\Omega_E M_\infty(z)}{\pi}
                                          \tan(\pi z/2) .}          \tag{6}
```
It tends to one by the tangent asymptotic $`M_\infty(z)=2/(\Omega_E z)+O(1)`$. We give details of the inversion and error term because the logarithmic singularity precludes a uniform bounded-density argument.

Write $`h=1`$ or 2 for the number of real components and $`A=\Omega_E/h`$. Use coordinates $`(t,e)`$ in $`(\mathbb R/\mathbb Z)\times(\mathbb Z/h)`$ with invariant differential of absolute value $`A\,|dt|`$. For two components one may translate by a real point of order two on the other component. At the identity
```math
g_\infty(t,0)=-\log(A|t|)+\psi(t)
```
where $`\psi`$ is smooth, even and zero at zero. Elsewhere $`g_\infty`$ is smooth. This is the normalized Green function in §1 of the Mahler note. Its agreement with the duplication definition follows from the duplication equation and boundedness of the difference. All Fourier coefficients below use Haar probability, with integer frequency $`n`$ in $`t`$ and either allowed character of the component group.

For nonzero $`n`$, uniformly for $`0<z\le1/4`$, we claim
```math
\begin{aligned}
 \widehat F_{\infty,z}(n,e^*)&=a_z |n|^{-z}
                                      + O_E(z|n|^{-2-z}),\\
 \widehat k_{\infty,z}(n,e^*)&=-z b_z |n|^{-1-z}
                                      + O_E(z|n|^{-3-z}),\\
 a_z&=\frac{2 A^{z-1}\Gamma(z)\cos(\pi z/2)}
                            {hM_\infty(z)(2\pi)^z},\qquad
 b_z=\frac{2A^z\Gamma(1+z)\sin(\pi z/2)}
                            {hz(2\pi)^{1+z}} .
 \end{aligned}                                                       \tag{7}
```
The coefficients $`a_z,b_z`$ tend to $`1,1/(2h)`$ respectively. To verify (7), localize near the identity by a fixed smooth cutoff. The leading powers are $`A^{z-1}|t|^{z-1}/M_\infty(z)`$ and $`A^z |t|^z`$. With frequency convention $`e^{-2\pi int}`$, the Fourier integral of $`|t|^{\alpha-1}`$ off zero frequency is
```math
\frac{2\Gamma(\alpha)\cos(\pi\alpha/2)}
                            {(2\pi|n|)^\alpha}.
```
This follows from the gamma integral with damping $`e^{-\epsilon |t|}`$ and passage to $`\epsilon\downarrow0`$. The cutoff error for the leading powers is rapidly decreasing in $`n`$ away from the singularity. For the first power this estimate is uniform after removing $`1/M_\infty(z)=O_E(z)`$, since sufficiently high derivatives of the discarded tail are absolutely integrable uniformly through $`z=0`$. For the second power, combine the cutoff error and smooth contributions away from the identity. Their sum at $`z=0`$ has zero coefficient for $`n\ne0`$, since the heat is then identically one and its leading nonzero-frequency term in (7) vanishes. Differentiation in $`z`$ preserves rapid decay of these errors, by integrating the discarded tail by parts sufficiently many times with one allowed logarithm. This gives the factor $`z`$ in the second error too.

For the localized remainders, evenness gives a factor $`t^2`$ in $`e^{(1-z)\psi}-1`$ and $`zt^2`$ in $`e^{-z\psi}-1`$, with uniformly smooth quotients. Their respective powers after removing $`O_E(z)`$ are $`|t|^{1+z}`$ and $`|t|^{2+z}`$. A smooth dyadic partition at radii $`s`$ bounds the Fourier contribution of a power $`\beta`$ of this form by $`O_N(s^{1+\beta}(1+s|n|)^{-N})`$ per piece. Summing for $`N\ge5`$ proves the remainders in (7).

For sufficiently small $`z`$ the first line of (7) is bounded below by $`c_E |n|^{-z}`$. At zero integer frequency the nontrivial component coefficient, if present, tends to one by the same concentration used at finite places. We can therefore use (5) at infinity. For $`n\ne0`$ it gives
```math
\widehat G_{\infty,z}(n,e^*)
                       =\frac{b_z}{a_z|n|}+O_E(|n|^{-3}).
```
The corresponding coefficient of $`g_\infty`$ equals $`1/(2h|n|)+O_{E,N}(|n|^{-N})`$ for every $`N`$, by subtracting $`-\log|2\sin(\pi t)|`$ on the identity component. Thus $`G_{\infty,z}-\beta_{\infty,z}(g_\infty-\bar g_\infty)`$ has a uniformly summable Fourier series even after one derivative, since $`2h b_z/a_z=\beta_{\infty,z}`$. Each fixed coefficient tends to zero as in (5), which proves the $`C^1`$ convergence. The convolution is continuous by Hölder's inequality, taking $`F_{\infty,z}\in L^a`$ for $`1<a<1/(1-z)`$ and the other kernel in its conjugate space. This finishes (1).

## 4. Absolute mass and a positive test

Fix $`0<z<1`$ and $`P\in E(\mathbb Q)\setminus\{O\}`$. At almost every good prime $`P\notin E_1`$, so that the integrand
```math
B_p(P,R)= M_p(1+z)-
              z\beta_{p,z}\big(g_p(P-R)-\bar g_p\big)
```
has mean one for $`R`$ with law $`F_{p,z}\mu_p`$. Its absolute mean satisfies
```math
\mathbb E|B_p(P,R)|\ \ge\ 1+c_z p^{z-1}
                                                                  \tag{8}
```
for all sufficiently large $`p`$, with $`c_z>0`$. Indeed the coset $`P+E_1`$ has probability $`1/(n_p M_p(z))\sim1/p`$. On it $`g_p(P-R)\ge\log p`$. By (4),
$`z\beta_{p,z}\log p\sim p^z`$, whereas $`M_p(1+z)+z\beta_{p,z}\bar g_p\to1`$ by $`\bar g_p=b_p`$. This bounds the negative part from below and proves (8). The absolute integrals of products over finite sets of these primes are therefore unbounded as the sets increase. In particular there is no integrable random variable on the independent product space whose conditional expectations on all these finite coordinate sets are the corresponding products of $`B_p`$.

There is an elementary positive formula which also explains the appearance of denominators in this comparison. Use a global minimal equation and write $`x(P)=a(P)/B(P)^2`$ in lowest terms with $`B(P)>0`$. Put
```math
g_*(P)=g_\infty(P)+
                 \sum_{p\ \mathrm{bad}}\big(g_p(P)-\ell_p(P)\log p\big).
```
Then $`\log B(P)=\sum_p\ell_p(P)\log p`$ and $`H(P)/2=g_*(P)+\log B(P)`$. With independent $`J_p`$ of the geometric laws in (3), for every $`z>0`$ we have
```math
\begin{aligned}
 e^{-z H(P)/2}
    &= e^{-z g_*(P)}\Pr\big(\ell_p(P)<J_p\ \text{for every }p\big),\\
 \Theta_E\big(z/(2\pi)\big)
    &=1+\mathbb E\sum_{P\in E(\mathbb Q)\setminus\{O\}}
          e^{-z g_*(P)}
                \mathbf1_{\{\ell_p(P)<J_p\ \text{for every }p\}} .
 \end{aligned}                                                       \tag{9}
```
The first line is a finite product for each point and the second follows by Tonelli. The expectation is finite by the Gaussian lattice sum. In (9) the origin is the initial one, consistent with the rational tangent prescription.

At each good prime exactly the same geometric law satisfies, off the identity,
```math
\mathbb E\big[p^{\ell_p(P)}\mathbf1_{\{\ell_p(P)<J_p\}}\big]
                         = e^{(1-z)g_p(P)} .
```
Integrating in $`P`$ against $`\mu_p`$ gives $`M_p(z)`$. Thus the singular Mellin integral and the rational heat sum can both be obtained by positive tests with this law. Their global normalizations still require comparison. In particular (9) is a mean of pointwise survival probabilities, and it does not assert any independence across rational points tested by the same $`J_p`$.

## 5. Checks

The companion script verifies (2)–(4) with rational geometric parameters at several formal depths and checks the corresponding probabilities by summation. It also tests the $`n^{-3}`$ inverse-kernel error and (6) on the log-sine singularity with $`h=1`$, $`A=2\pi`$, using its exact Fourier recurrence. The latter is a model check for the singular constants. The proof for the elliptic Green function uses (7).

The companion calculation is in [`incidence-character-pencil-heat-check.py`](../checks/incidence-character-pencil-heat-check.py).
