# Degree-zero Green pairings in the logarithmic projection

This note gives a variant of [`marked-eisenstein.md`](marked-eisenstein.md) with a geometric description of its logarithmic tails. Keep $`E:y^2=x(x-10)(x-17)`$, $`N=19040`$, $`M=3`$, $`\chi=(\frac{-3}{\cdot})`$, $`K=\mathbb Q(\sqrt{-3})`$. The ring $`\mathcal O=\mathbb Z[\zeta_3]`$ has six units and class number one. Use the notation $`A_t,C,\kappa,\mathrm e,V_d`$ of that note. We give new symbols for the forms that change with the choice of auxiliary primes.

There are three steps.

1. Replace the projection by one using four split primes. Separate the positive Fourier terms into old theta series at individual prime powers $`h`$.
2. For each fixed $`h`$ identify the two archimedean contributions at index $`n`$ with actual Green pairings of disjoint degree-zero divisors on a compact quaternionic curve. The other contributions are finite positive-definite quaternion norm counts with explicit local multiplicities.
3. Give a convergent prescription for the sum over the moving $`h`$. With a uniform congruence spectral gap all the higher prime powers can be replaced by the actual Green limits and summed absolutely. The remaining issue concerns varying inert primes. A uniform bound by itself does not justify interchanging the two limits there.

Besides the inputs of [`marked-eisenstein.md`](marked-eisenstein.md), we use the standard compact lattice theorem for indefinite division quaternion algebras over $`\mathbb Q`$, strong approximation away from infinity for their norm-one groups, and the spectral theorem on compact hyperbolic surfaces. We separate the quantitative spectral-gap input in §5. We make no assumption identifying the definite counts with arithmetic local intersections.

## 1. A choice of split primes with fixed multipliers

Choose disjoint sets $`P,Q`$ of two split primes each, prime to $`3N`$, for instance $`P=\{13,19\}, Q=\{31,37\}`$. Write $`b_0=\prod_{l\in P\cup Q} l`$, $`L=3Nb_0`$, and use the operators
```math
\mathcal A=\prod_{l\in P}(1-lV_l)\prod_{l\in Q}(1-V_l),
 \qquad
 \mathcal B=\prod_{l\in P}(1-V_l)\prod_{l\in Q}(1-lV_l).
```
Set
```math
\begin{aligned}
       X_0&=\mathcal A A_0/C,&
       Y_0&=\mathcal B V_N A_0/C,\\
       X&=\mathcal A (\partial_t-\kappa)A_t|_0/C,&
       Y&=\mathcal B V_N(\partial_t-\kappa)A_t|_0/C.
 \end{aligned}
```
The level-$`L`$ product $`XY`$ decays rapidly at every cusp. Indeed for each split prime exactly one of the two constant-term multipliers is zero at the origin at a given cusp, by the multiplier calculation in [`marked-eisenstein.md`](marked-eisenstein.md) §2. The same holds after any further dilation of one side prime to $`b_0`$. Thus at least one side has a double zero before taking first derivatives. At infinity each side separately has a double zero. This also proves the requisite decay for products using one of $`X_0,Y_0`$ and a dilation of either side.

Let $`H`$ be the weight-two cuspidal projection of $`XY`$ at level $`L`$, and $`H_n`$ its Fourier coefficients. With $`\mathcal T`$ of [`marked-eisenstein.md`](marked-eisenstein.md) §5 at this level and $`Z=\prod_{l\in P\cup Q}\#E(\mathbb F_l)`$, the exact normalization is
```math
\mathcal T(H)=\frac{Z}{192}
                                    \frac{L''(E,1)}{2\Omega_E}.      \tag{1}
```
To check the use of $`V_N A_s`$, all proper dilates $`V_{N/d}A_s`$ with $`d>1`$ in (2) of that note give old products against $`f`$ and pair to zero. Indeed the products have level $`3N/d`$ before the auxiliary primes. Trace $`f`$ to that level from $`3N`$. At a prime of $`d`$ the trace lowering the conductor exponent kills $`f`$ by newness. Adding the prime 3 to both levels does not change that single-prime trace, by the coset description and the Chinese remainder theorem. Thus the remaining integral with $`V_N A_s`$ is $`N^s I(s,t)`$, and the factor $`N^s`$ does not affect its mixed derivative. The four auxiliary traces contribute $`\prod_l(a_l-l-1)=Z`$, since there are four primes. The rest follows from (13)–(14) of [`marked-eisenstein.md`](marked-eisenstein.md).

## 2. Arithmetic expansion and a moving cutoff

Use $`r(m)=\sum_{d\mid m}\chi(d)`$ on positive integers, with value zero at other nonpositive or nonintegral arguments. Write
```math
X_0=\sum_{m>0} a(m)\mathrm e(mz),\qquad
      Y_0=\sum_{m>0} b(m)\mathrm e(mz).
```
Here $`a(m)`$ and $`b(m)`$ are obtained by applying the dilates in $`\mathcal A,\mathcal B V_N`$ to $`r`$. Extend them by zero off the positive integers. For a prime power put
```math
\lambda_{\ell^k}=-(1-\chi(\ell)^k)\log\ell
                       \quad(k\ge1)
```
and take $`\lambda_h=0`$ otherwise. The nonzero weights occur precisely at powers of 3 and odd powers of inert primes. The identity
```math
u(m)=\sum_{d\mid m}\chi(d)\log(d^2/m)
                       =\sum_h \lambda_h r(m/h)
```
follows by multiplying the Dirichlet series $`\zeta(s)L(\chi,s)`$ by
$`\zeta'(s)/\zeta(s)-L'(\chi,s)/L(\chi,s)`$ in the half-plane of absolute convergence. Hence the positive coefficients of $`X,Y`$ are
```math
x(m)=\sum_h\lambda_h a(m/h),\qquad
               y(m)=\sum_h\lambda_h b(m/h).
```
The negative modes of $`X`$ are
$`-a(m)\Gamma(0,4\pi m\Im z)\mathrm e(-mz)`$, and those of $`Y`$ have $`b(m)`$ instead. There are no constant terms.

For $`n>0,\ U\ge1`$, put
```math
w_{n,U}(m)=\log\frac{(m+n)(m+U)}{m(m+U+n)},\qquad
                 g_n=\sum_{0<m<n}x(m)y(n-m).
```
Define two finite sums and two absolutely convergent sums for each $`h`$ in the support of $`\lambda`$,
```math
\begin{aligned}
  d^1_{h,n}&=\sum_{0<m<n} y(m)a((n-m)/h),&
  d^2_{h,n}&=\sum_{0<m<n} x(m)b((n-m)/h),\\
  G^1_{h,n}(U)&=\sum_{m>0} b(m)a((m+n)/h) w_{n,U}(m),&
  G^2_{h,n}(U)&=\sum_{m>0} a(m)b((m+n)/h) w_{n,U}(m).
 \end{aligned}                                                       \tag{2}
```
The cutoff is needed at this point. For each finite $`U`$ the two sums over $`m,h`$ with weights $`\lambda_h`$ converge absolutely by $`w_{n,U}(m)\le nU/m^2`$ and the divisor bound applied also to the number of $`h\mid m+n`$. Equations (9)–(12) of [`marked-eisenstein.md`](marked-eisenstein.md) give
```math
H_n=g_n-\sum_h\lambda_h
                 \big(G^1_{h,n}(U)+G^2_{h,n}(U)\big)
                              +O_{n,\epsilon}(U^{-1/4+\epsilon}).
                                                                      \tag{3}
```
For fixed $`h`$ both $`G^i_{h,n}(U)`$ have limits $`G^i_{h,n}`$. Indeed $`d^i_{h,n}-G^i_{h,n}`$ is exactly the $`n`$-th coefficient of the weight-two projection of $`(V_h X_0)Y`$ for $`i=1`$, and $`X(V_hY_0)`$ for $`i=2`$, at level $`Lh`$. This follows by the same cusp and projection proof for those products. The finite pieces satisfy
```math
\sum_h\lambda_h d^1_{h,n}
                    =\sum_h\lambda_h d^2_{h,n}=g_n .                \tag{4}
```
Consequently summing **both** complete projected coefficients would double-count the finite convolution. One copy must be removed, and the prescription of (3) must still be respected.

## 3. Realization on one quaternionic curve for each $`h`$

Set $`D=Nh`$. Work with
```math
B_D=K+Kj,\quad j^2=D,\quad jv=\bar vj,\qquad
                       \mathcal O_D=\mathcal O+\mathcal O j.
```
This is split over $`\mathbb R`$. It is a division algebra over $`\mathbb Q`$ since at least two of the inert primes $`2,5,17`$ still occur to odd order in $`D`$. At such a prime $`D`$ cannot be a norm from $`K`$. Take $`\Gamma_D=\mathcal O_D^1`$ acting by orientation-preserving isometries on $`\mathbb H`$. Let $`\Gamma`$ be its principal subgroup congruent to one modulo $`b_0\mathcal O_D`$, and $`C_h=\Gamma\backslash\mathbb H`$. The group $`\Gamma`$ injects into $`\operatorname{PSL}_2(\mathbb R)`$ and is torsion-free. Indeed the trace is integral and congruent to 2 modulo $`b_0`$. Finite-order elements have trace between $`-2`$ and 2, and the division algebra has no nontrivial unipotents. The surface is compact by the quaternionic lattice theorem. Let $`z_0`$ be the point fixed by $`K^\times`$.

For $`l\in P\cup Q`$, fix a prime $`\pi_l`$ of $`\mathcal O`$ of norm $`l`$, writing $`\bar\pi_l`$ for its conjugate. In the matrix model of $`\mathcal O_D/l`$ use
```math
A+Bj\longmapsto
               \begin{pmatrix}
                   A_{\pi_l}&D B_{\pi_l}\\
                   B_{\bar\pi_l}&A_{\bar\pi_l}
               \end{pmatrix}.
```
Here the subscripts denote reduction. Define on a column $`v=(v_1,v_2)^t`$ over $`\mathbb F_l`$
```math
w_l^{12}(v)=(1-l\,\mathbf1_{v_1=0})(1-\mathbf1_{v_2=0}),
                 \qquad w_l^{21}(v)=w_l^{12}(v_2,v_1).
```
On the first column of the matrix of $`\alpha`$ take the product of $`w_l^{12}`$ for $`l\in P`$ and $`w_l^{21}`$ for $`l\in Q`$ to define $`W_1(\alpha)`$. Interchange $`12,21`$ for $`W_2`$.

Write $`\mathrm N`$ for the norm from $`K`$. The two sets of quaternion elements for (2) are
```math
\begin{array}{c|c|c|c}
    i&\alpha&\mathrm{nrd}(\alpha)&m\\ \hline
    1 & h x+yj & hn & N\,\mathrm N(y)\\
    2 & D y+xj & Dn & \mathrm N(x)
 \end{array}
 \qquad x,y\in\mathcal O.                                           \tag{5}
```
In each set require the indicated reduced norm. Denote the set by $`\mathcal S_i`$. All terms with $`m=0`$ have zero weight. Let
```math
\mathcal D^i_{h,n}
                 =\sum_{\alpha\in\Gamma\backslash\mathcal S_i}
                         W_i(\alpha)[\alpha z_0]
```
on $`C_h`$. Use actual elements including both signs before dividing by $`\Gamma`$. The weights are left $`\Gamma`$-invariant. These are finite divisors with total variation bounded in terms of $`n,b_0`$ only. To see this, put $`b=h`$ or $`D`$ respectively. We have $`\alpha\in I_b=b\mathcal O+\mathcal O j`$, a left ideal since $`b\mid D`$. Then
```math
[I_b:\mathcal O_D\alpha]
                     =\frac{\mathrm{nrd}(\alpha)^2}{b^2}=n^2 .
```
Equal principal left ideals at fixed positive norm give the same $`\Gamma_D`$-orbit. The number of sublattices of index $`n^2`$ in a rank-four free group is bounded in terms of $`n`$, and $`[\Gamma_D:\Gamma]`$ and the weights are bounded in terms of $`b_0`$.

The pushforward of each divisor to $`\Gamma_D\backslash\mathbb H`$ is zero. By strong approximation for the indefinite norm-one group, reduction modulo $`b_0`$ maps $`\Gamma_D`$ onto $`\prod_{l\mid b_0}\operatorname{SL}_2(\mathbb F_l)`$. In applying the theorem, the norm-one units of the order at the other primes give the prescribed compact open subgroup, and at the chosen split primes the order is the full matrix order. On each full $`\Gamma_D`$-orbit a nonzero first column is distributed uniformly among nonzero columns under the left action. Each local weight has sum zero there, since the $`l-1`$ lines with both entries nonzero give weight one, one axis gives zero and the other gives $`1-l`$. A zero column itself has weight zero. This proves the assertion, including when $`l\mid n`$. In particular the divisors have degree zero.

To verify that the column weights really give (2), use $`6r(t)=\#\{v\in\mathcal O:\mathrm N(v)=t\}`$ for $`t>0`$. Imposing a dilate $`l`$ on such a count is the same as requiring divisibility by a fixed prime of norm $`l`$. Either one of the two primes works. In the first row of (5) choose $`\pi_l`$ on $`x`$, $`\bar\pi_l`$ on $`y`$, and in the second choose $`\pi_l`$ on $`y`$, $`\bar\pi_l`$ on $`x`$. The multipliers $`h,D`$ are units at these primes. This accounts for the entire expansion of the dilates in the two weights, and explains the use of one **column** for the averaging proof.

In the real matrix algebra one may use the action on $`\mathbb C`$ by $`v\mapsto Av+\sqrt D B\bar v`$ for $`\alpha=A+Bj`$. Thus
```math
u(z_0,\alpha z_0):=\cosh d(z_0,\alpha z_0)
          =\frac{\mathrm N(A)+D\,\mathrm N(B)}
                 {\mathrm N(A)-D\,\mathrm N(B)}
          =1+\frac{2m}n
```
in both rows of (5). The supports of the weighted divisors avoid $`z_0`$ on the quotient. In fact an element taking $`z_0`$ into its $`\Gamma`$-orbit can be translated on the left to one with $`B=0`$, hence has zero weight.

## 4. The Green pairing and the radial remainder

Use the positive Laplacian $`\Delta`$ of curvature $`-1`$ and the hyperbolic area measure $`d\mu`$. For a degree-zero divisor $`\mathcal D`$ let $`g_{\mathcal D}`$ have mean zero and satisfy $`\Delta g_{\mathcal D}=2\pi\mathcal D`$. The logarithmic singularity of a unit mass is $`-\log d`$ up to a bounded term. For disjoint degree-zero divisors define their pairing by evaluation of this Green potential on the second divisor.

Let
```math
\begin{aligned}
 Q_0(u)&=\tfrac12\log((u+1)/(u-1)),&
 K_R(u)&=Q_0(u)-Q_0(u+R),\\
 k_R(u)&=\frac{2R(u^2+Ru+1)}{((u+R)^2-1)^2},&
                  R&=2U/n .
 \end{aligned}
```
Use $`u(z,w)=\cosh d(z,w)`$ in the hyperbolic plane and periodize by summing in $`w`$ over $`\Gamma`$. The kernel $`K_R`$ has an absolutely convergent periodization off the diagonal, by its $`O_R(u^{-2})`$ decay and the orbit count $`O(u)`$ up to radius $`\cosh d\le u`$. This count follows by packing disjoint hyperbolic disks about the orbit. The injectivity radius is bounded below independently of $`h`$, since a nontrivial element of $`\Gamma`$ has absolute trace at least three. The same periodization works for $`k_R`$, including on the diagonal.

For $`u>1`$, the radial Laplacian is $`-((u^2-1)\partial_u^2+2u\partial_u)`$. Therefore
```math
\Delta K_R(u(z,w))=2\pi\delta_w-k_R(u(z,w)),
             \qquad \int_1^\infty k_R(u)\,du=1 .
```
Let $`A_R`$ be convolution on $`C_h`$ with the periodization of $`k_R/(2\pi)`$. It is a self-adjoint averaging operator commuting with $`\Delta`$. Summing $`K_R`$ against $`\mathcal D`$ gives the potential $`g_{\mathcal D}-A_R g_{\mathcal D}`$, by the Laplacian identity and zero mean. By (2), (5), and
$`w_{n,U}(m)=2K_R(1+2m/n)`$,
```math
18\,G^i_{h,n}(U)=
           g_{\mathcal D}(z_0)-(A_R g_{\mathcal D})(z_0),
                      \qquad \mathcal D=\mathcal D^i_{h,n}.          \tag{6}
```
The factor is $`36/2`$ from the two norm representations and the kernel. No quotient by the two signs is made in the definition of the divisor.

For each fixed surface $`A_R g_{\mathcal D}\to0`$ uniformly as $`R\to\infty`$, as proved quantitatively below. Thus
```math
18\,G^i_{h,n}
              =\left\langle
                 \mathcal D^i_{h,n},\
                    [z_0]-\frac1{|\Delta_0|}
                        \sum_{\delta\in\Delta_0}[\delta z_*]
                \right\rangle_{\rm Gr},
                          \qquad \Delta_0=\Gamma_D/\Gamma.          \tag{7}
```
Choose any $`z_*`$ whose orbit avoids the divisor supports, possible since the supports are finite. The mean of the potential over this orbit is zero because the averaged divisor vanishes by §3. More explicitly the deck average of a divisor supported on a fiber distributes its total coefficient uniformly on that fiber, even when there are stabilizers. The deck average of the potential therefore solves the homogeneous equation and has mean zero. This gives a pairing of **disjoint degree-zero divisors** without evaluating a Green function on its diagonal. The qualification is archimedean. No equality to a global arithmetic height follows from (7) alone.

## 5. Uniformity in the varying quaternion order

For the following uniform estimates take as an additional input the congruence spectral gap $`\lambda_1(C_h)\ge3/16`$ for the first positive eigenvalue. This is the form of the Selberg bound for congruence quaternionic surfaces obtained via the automorphic transfer to $`\operatorname{GL}_2`$. The required level is a congruence level of the norm-one group of an order, even where that order is nonmaximal. Alternatively the uniform bound itself can be used as the explicit hypothesis. For the fixed-surface limit in (7) one only needs $`\lambda_1(C_h)>0`$.

Here are details of the analytic estimate. On an eigenfunction of eigenvalue $`\lambda>0`$, spherical averaging at radius $`\cosh d=u`$ multiplies by the normalized solution of the radial eigenfunction equation. It has the integral representation
```math
\varphi_\lambda(u)=\frac1{2\pi}
             \int_0^{2\pi}
               (u+\sqrt{u^2-1}\cos\theta)^{-1/2+\nu}\,d\theta,
                    \qquad \nu^2=1/4-\lambda,
```
with nonnegative real part for $`\nu`$. This follows by averaging a power of the imaginary coordinate on the plane with value one at the center, then using uniqueness of the regular radial solution. For $`\lambda\ge3/16`$, $`0\le\Re\nu\le1/4`$. Splitting near $`\theta=\pi`$, where the base is comparable to $`u^{-1}+u|\theta-\pi|^2`$ for $`u\ge2`$, gives
```math
|\varphi_\lambda(u)|
                             \ll (1+\log u)u^{-1/4}.
```
For $`R\ge1`$ we have $`k_R(u)\ll Ru/(u+R)^3`$. Integration in $`u`$ gives operator norm $`O((1+\log R)R^{-1/4})`$ for $`A_R`$ on the mean-zero $`L^2`$ space. For each nonnegative integer $`j`$, the radial function $`\Delta^j k_R`$ obeys the same pointwise upper bound up to a constant depending on $`j`$. Indeed all iterated $`u\partial_u`$ derivatives of the rational expression for $`k_R`$ satisfy it since $`u+R\ge2`$, and the radial operator is polynomial in these derivatives with bounded coefficients and their derivatives. Integration of the spherical functions then gives the same norm bound for $`\Delta^j A_R`$, by applying the differentiated kernel. The periodization and differentiation are justified by absolute convergence for fixed $`R`$.

The local Sobolev inequality on disks of a common embedded radius, with the usual local elliptic estimate, bounds the uniform norm of a smooth function $`v`$ by a constant times $`\|v\|_2+\|\Delta v\|_2`$ for the unnormalized area norm. This constant is independent of $`h`$. The Green potentials in (6) have uniformly bounded $`L^2`$ norm for fixed $`n`$. Indeed test $`\Delta g_{\mathcal D}=2\pi\mathcal D`$ against the inverse Laplacian of a smooth mean-zero unit vector of $`L^2`$. The uniform norm of that inverse is bounded by the same inequality and the spectral gap. Now use the total variation bound of §3 and duality. Hence (6) gives
```math
G^i_{h,n}(U)-G^i_{h,n}
                     =O_{n,\epsilon}(U^{-1/4+\epsilon})           \tag{8}
```
uniformly in $`h`$. Here and below the fixed auxiliary level is allowed in the constants. For a single surface the same proof uses
$`\max(0,\Re\sqrt{1/4-\lambda_1})<1/2`$
in place of $`1/4`$ in the bound on $`\Re\nu`$, giving a positive decay exponent.

There is a second estimate from the norm representations. For $`h>2n`$ we have $`m=h j-n`$ with $`j\ge1`$ in both sums in (2). The divisor bound and $`w_{n,U}(m)\ll_n\min(m^{-1},Um^{-2})`$ imply, for $`1\le U\le h^4`$,
```math
G^i_{h,n}(U)\ll_{n,\epsilon}h^{-1+\epsilon}.
```
Indeed sum the first bound for $`j\le h^3`$ and the second for $`j>h^3`$, allowing an arbitrarily small power in the divisor bound. At $`U=h^4`$ use (8), then use (8) again for $`U>h^4`$. This proves
```math
|G^i_{h,n}|+\sup_{U\ge1}|G^i_{h,n}(U)|
                             \ll_{n,\epsilon}h^{-1+\epsilon}.       \tag{9}
```
For $`h>2n`$ one also has $`G^i_{h,n}(U)\ll_{n,\epsilon} U h^{-2+\epsilon}`$ directly from the second kernel bound.

Consequently the terms with $`h=3^k`$ or odd inert powers of exponent at least three converge absolutely in (3), uniformly in $`U`$, and can be replaced in the limit by (7). For the inert primes, fix $`0<\delta<1/4`$. Those up to $`U^{1/4-\delta}`$ can be replaced by the limits with total error $`O_{n,\delta}(U^{-\delta/2})`$ by (8). Those above $`U^{1+\delta}`$ contribute $`O_{n,\delta}(U^{-\delta/2})`$ by the second kernel bound, absorbing the logarithm in a small power. This isolates the moving interval
```math
U^{1/4-\delta}<\ell\le U^{1+\delta}.         \tag{10}
```
Its contribution is defined by (6) in the prescription (3). Estimate (9) is not summable over those varying primes with weights $`\log\ell`$. Thus replacing this last contribution by a sum of the bare limits in (7) requires a further argument.

## 6. The finite positive-definite terms

For $`\ell`$ inert or $`\ell=3`$, let $`\mathfrak l`$ be the sole prime of $`K`$ above $`\ell`$, put $`e_\ell=2`$ for inert $`\ell`$ and $`e_3=1`$, and normalize $`v_{\mathfrak l}`$ by a uniformizer. Make the following two lists of nonzero $`x,y\in\mathcal O`$,
```math
\begin{array}{c|c|c}
 i&\text{norm condition}&u_i\\ \hline
 1& h\,\mathrm N(x)+N\ell\,\mathrm N(y)=n & y\\
 2& D\,\mathrm N(y)+\ell\,\mathrm N(x)=n & x .
 \end{array}
```
They are exactly the positive-definite versions of (5), with $`j^2=-D\ell`$ and the same reduced norms. Write $`W_i(x,y)`$ for the split column weight of (5) on the displayed coordinates. It is unchanged when $`j^2`$ is changed this way, since $`\ell`$ is prime to $`b_0`$. Then
```math
d^i_{h,n}=
           -\frac1{36}\sum_{\ell} e_\ell\log\ell
                   \sum_{x,y}
                       (1+v_{\mathfrak l}(u_i)) W_i(x,y).           \tag{11}
```
For inert $`\ell`$ collect the terms with powers $`\ell^{2j+1}`$ in §2. After retaining the first $`\ell`$ factor in the norm condition, each further exponent $`2j`$ is realized by requiring $`\ell^j\mid u_i`$ in $`\mathcal O`$. This counts $`1+v_{\mathfrak l}(u_i)`$ possibilities. At 3 one uses instead powers of a generator of norm three and obtains the same length. These additional divisibility conditions commute with all the split ones. The coefficient is exactly $`\lambda_{\ell^k}/36`$ on each such occurrence, proving (11). Both finite lists are empty for $`h>n`$.

In particular the projected coefficient at fixed $`h`$ in §2 has a finite weighted norm count and an archimedean degree-zero Green pairing with explicit common scale. Formula (11) is a representation-theoretic count. Identifying it with the entire nonarchimedean contribution to a Néron pairing would require proving the local intersection formula on appropriate models, including bad primes, vertical terms, field normalization, and the choice of the second divisor in (7). This is not asserted. Even an individual height comparison would leave the moving-prime problem (10) and a relation to the two independent rational points on $`E`$.

## 7. What is established by the varying-level construction

Equations (1)–(7) hold for the four auxiliary primes without a uniform spectral-gap hypothesis. They express the real coefficient by finite rational projection of the Green pairings with their radial remainders with the common cutoff $`U`$ and one finite convolution, with error tending to zero at a specified rate. Equations (8)–(10) isolate the remaining summation issue under the additional spectral input. Equation (11) is exact for each finite contribution. The curves, degree-zero divisors and definite norm counts in this construction vary with the extra prime power. No rationality of the ratio to $`R_E`$ follows just by identifying these different sources of logarithms.
