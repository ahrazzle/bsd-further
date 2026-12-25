# The diagonal derivative as a closed form and an integral Hecke cycle

For the curve $`E:y^2=x(x-10)(x-17)`$ use $`N=19040`$, $`d=59`$ and $`\chi=(\frac{-d}{\cdot})`$. This is a fixed-level counterpart to the half-sum in [`marked-59-pure.md`](marked-59-pure.md). It dispenses with the auxiliary split primes and all the intersection-model hypotheses. We first compute a whole homology class by resolving an Eisenstein product into pairs of rows. Taking its elliptic component afterwards gives the real leading coefficient. The homology identity works before selecting a newform.

The inputs beyond the elementary calculations are the continuation near zero of the two Eisenstein series of [`marked-eisenstein.md`](marked-eisenstein.md), the usual modular-curve correspondences, Hodge theory on compact curves, and the weight-two coefficient bound for the sharp cutoff. The elliptic specialization uses modularity and the twist and period calculations of [`marked-59.md`](marked-59.md). No rank-two leading-term conjecture is used.

## 1. Statement

Write $`z=x+iy`$, $`t=(s-1)/2`$, initially real, and set
```math
\begin{aligned}
 A_t(z)&=\frac12\sum_{\substack{(a,b)\ne(0,0)\\d\mid a}}
           \frac{\chi(b)y^t}{(az+b)|az+b|^{2t}},\\
 B_t(z)&=\frac12\sum_{\substack{(c,e)\ne(0,0)\\dN\mid c,\ (e,N)=1}}
           \frac{\chi(e)y^t}{(cz+e)|cz+e|^{2t}},\\
 \eta_s&=\operatorname{Im}(A_t B_t\,dz),\qquad
 b(s)=\int_0^\pi\sin^{s-1}\theta\,d\theta .
 \end{aligned}                                                        \tag{1}
```
Each row sum is absolutely convergent for $`s>2`$. Both have weight one and character $`\chi`$ on $`\Gamma_0(dN)`$. For real $`s`$ near one we use their continuations. Take the ordinary map $`\pi:X_0(dN)\to X_0(N)`$, and write $`\pi^!`$ for homological transfer. Use positively oriented intersection $`I(D,C)`$ with the tangent to $`D`$ first and the complex orientation on the curve.

For rational cusps write $`\{u,v\}`$ for the path from $`u`$ to $`v`$. Set
```math
\Delta_\chi=\sum_{a\bmod d}\chi(a)\{\infty,a/d\}
                                    \quad\text{on } X_0(N).
```
This is an integral **absolute** cycle. Indeed the nonzero summands end at the same cusp, equivalent to zero since $`(d,N)=1`$, and the character sum vanishes. For $`m\ge1`$, let $`T_m`$ be the integral correspondence acting by the sum of
```math
z\longmapsto (a z+r)/b,\qquad
          a b=m,\quad (a,N)=1,\quad r\bmod b
```
on modular symbols. It includes the bad-prime operators. With these conventions put
```math
u_m(C)= I(T_m\Delta_\chi,C)
                 \qquad(C\in H_1(X_0(N),\mathbb Z)).
```

**Fixed-level identity.** The real form $`\eta_s`$ is closed. For a compact loop avoiding the cusps or a sum of such loops representing $`C`$,
```math
\boxed{\displaystyle
         \int_{\pi^! C}\eta_s
             =\frac{b(s)}{d^s}\sum_{m\ge1}\frac{u_m(C)}{m^s}.}       \tag{2}
```
This holds for $`s>2`$ and in a neighborhood of $`s=1`$. The series on the right near one converges in ordinary order including its first two derivatives. More precisely there is a cusp form of weight two and level $`N`$ with **integral** Fourier coefficients $`u_m(C)`$, and for $`j=0,1,2`$
```math
\sum_{m>X}\frac{u_m(C)(\log m)^j}{m}
                                   \ll_{C,\epsilon} X^{-1/6+\epsilon}.
                                                                        \tag{3}
```
In particular
```math
\left.\frac{d^2}{ds^2}\left(\frac{d^s}{b(s)}
                      \int_{\pi^! C}\eta_s\right)\right|_{s=1}
       =\lim_{X\to\infty} I\left(
               \sum_{m\le X}\frac{\log^2 m}{m} T_m\Delta_\chi,\ C\right).
                                                                        \tag{4}
```
The sum in (4) is a finite linear combination of integral cycles with explicit real coefficients. Its convergence holds in the real homology of $`X_0(N)`$ by applying (3) to a basis. This statement makes no summation assertion at $`s=1`$ about the pointwise absolute values of the original rows.

## 2. Closedness and the angular primitive

For $`F_t=y^t/((az+b)|az+b|^{2t})`$ differentiation gives
```math
2iy\,\partial_{\bar z} F_t
       =-t\left(1+\frac{2iay}{a\bar z+b}\right) F_t
       =-t\,\overline{F_t}.
```
Hence the same equations hold for $`A_t,B_t`$ for real $`t`$, first by absolute convergence and then by continuation. In particular
```math
\partial_{\bar z}(A_tB_t)
             =\frac{it}{2y}(\overline{A_t}B_t+A_t\overline{B_t})
```
is purely imaginary. For a function $`G`$,
$`d\operatorname{Im}(G\,dz)=2\operatorname{Re}(\partial_{\bar z}G)\,dx\wedge dy`$.
This proves closedness on the open curve. We show below that there are no cusp periods. The argument uses compact paths and does not require rapid decay at the cusps.

For $`s>2`$ multiply the two absolutely convergent sums in (1). For a row pair write $`u=az+b,\ v=cz+e,\ D=ae-bc`$. If $`D=0`$, write $`u=\lambda w,\ v=\mu w`$ with $`w=c_0z+e_0`$ a primitive integral row and $`\lambda,\mu`$ nonzero integers. Put $`h_w=y/|w|^2`$. Completing the row to a determinant-one matrix shows
```math
dh_w=\operatorname{Im}(dz/w^2).
```
The row-pair contribution before the character and $`1/4`$ is the differential of
```math
\frac{\operatorname{sgn}(\lambda\mu)}
                   {|\lambda\mu|^s}\,\frac{h_w^s}{s}.
```
These primitives sum absolutely locally uniformly, by the two scalar sums and the ordinary convergence of $`\sum_w |w|^{-2s}`$ on compact sets. Their sum with weights is invariant since the rows are permuted with their product character and $`h_w(\gamma z)=h_{w\gamma}(z)`$. Thus parallel pairs have zero periods.

Changing either row to its negative leaves the weighted differential unchanged. The factor $`1/4`$ therefore lets us count $`D>0`$ modulo simultaneous sign. For such a pair define $`\theta=\arg(u/v)\in(0,\pi)`$. Then
```math
\sin\theta=\frac{Dy}{|u||v|},\qquad
       d\theta=D\,\operatorname{Im}\frac{dz}{uv}.
```
The differential for the pair, apart from $`\chi(b)\chi(e)`$, is exactly
```math
D^{-s}\sin^{s-1}\theta\,d\theta .              \tag{5}
```
Both the orientation and the power of $`D`$ in (5) will matter.

## 3. From rows to integral geodesics

Write $`\Gamma=\Gamma_0(dN)/\{\pm1\}`$. Each $`D>0`$ orbit modulo simultaneous sign is free under $`\Gamma`$, with a unique representative of the form
```math
v=k,\qquad u=dm z+b,\qquad
             k,m\ge1,\quad (k,dN)=1,\quad b\bmod dm .                 \tag{6}
```
Here we ignore pairs of zero weight. Indeed $`k=\gcd(c,e)`$ is prime to $`dN`$ and $`(c/k,e/k)`$ completes to a matrix of $`\Gamma_0(dN)`$. Right action by its inverse makes $`v=k`$. The first entries have the stated form by the determinant and congruence conditions, with only translations left over. The weight becomes $`\chi(k)\chi(b)`$. The determinant in (6) is $`d k m`$.

For the orbit of (6) the ray of angle $`\theta_0\in(0,\pi)`$ in the $`u/v`$ plane pulls back to a proper path from $`-b/(dm)`$ to $`\infty`$, oriented outwards along the ray. Every such path has the same relative class on the quotient, represented at $`\theta_0=\pi/2`$ by the vertical geodesic. The homotopy between any two angles in the open interval goes uniformly to the cusps at both ends. For a compact loop on the open curve, integrate the sum over $`\Gamma`$ of (5) by slicing in $`\theta`$. The resulting signed count for almost every angle is precisely intersection with this relative path, with the relative path first. In detail one can lift finitely many arcs of the loop to compact arcs in the upper half-plane. On each arc and each translate the substitution in (5) counts crossings with the sign of increasing angle. The ordered radial and increasing-angle tangents give the positive orientation. Absolute convergence on compact arcs for $`s>2`$ allows summation under this angular integral. For each fixed interior angle the path has only a compact portion meeting the loop on the quotient, so the signed count agrees with the ordinary relative intersection, using piecewise smooth transverse representatives or excluding the null set of critical angles. This gives $`b(s)`$ times the oriented intersection, in addition to the factor $`D^{-s}`$.

For the transferred loop, projecting each such relative path down to $`X_0(N)`$ computes the same intersection by the covering formula off the cusps. Use
```math
\Delta_m=\sum_{a\bmod dm}\chi(a)\{\infty,a/(dm)\}
                                  \quad\text{on }X_0(N).
```
The substitution $`a=-b`$ and reversal of the geodesic cancel two minus signs, by oddness of $`\chi`$. Thus the orbit sum after angular integration is
```math
\frac{b(s)}{d^s}
           \sum_{\substack{k,m\ge1\\(k,N)=1}}
                    \frac{\chi(k)}{(k m)^s}\, I(\Delta_m,C).        \tag{7}
```
Here one may initially use a loop in the punctured curve and relative symbols, since the zero cusp periods on the lower curve will also follow from the next calculation.

For every $`n\ge1`$ the action on symbols gives
```math
T_n\Delta_\chi
                =\sum_{\substack{k m=n\\ (k,N)=1}}\chi(k)\Delta_m .
                                                                        \tag{8}
```
Indeed the endpoints on the left are $`(k a+d r)/(dm)`$ for $`r\bmod m`$ and $`a\bmod d`$. If $`d\nmid k`$ the numerators run bijectively over the residues modulo $`dm`$, and the reindexed character is multiplied by $`\chi(k)`$. If $`d\mid k`$ the sum over $`r`$ is independent of $`a`$ and the character cancels. Integral translation of the endpoint does not change these paths on the quotient. This works even when $`d\mid m`$ or $`m`$ has factors in $`N`$. Formula (8) also proves inductively that the $`\Delta_m`$ are absolute cycles. Grouping by the determinant $`dn`$ in (7) proves (2) for $`s>2`$ and proves the vanishing of the cusp periods of the **trace**.

For completeness the untraced form also has zero cusp periods. One can use the same orbit argument on $`X_0(dN)`$. In (6), at the terminal endpoint $`-b/(dm)`$ the cusp can depend on $`b`$, so we instead use the constant term. By the periodic Fourier expansion of [`marked-eisenstein.md`](marked-eisenstein.md) each factor at any cusp has constant a linear combination of $`y^t,y^{-t}`$, up to terms exponentially small as $`y\to\infty`$. In fact only one of the powers can occur for both factors at a given cusp, and with the same phase up to real scalars, as checked next. Thus the product constant is real up to exponential decay. Integrating over a horizontal period and using closedness proves the claim.

To see the phase directly take a cusp matrix with first column $`(\alpha,\gamma)^t`$. In transformed row coordinates $`(m,n)`$, the two residue conditions at $`d`$ are both the original condition that the first coordinate be zero and the weight the quadratic character of the second. If $`d\mid\gamma`$, the new first coordinate is zero modulo $`d`$ and the weight is a real scalar times $`\chi(n)`$. The average over $`n\bmod d`$ for each $`m\ne0`$ vanishes. If $`d\nmid\gamma`$, the new first coordinate determines the original second modulo $`d`$ and the new second is then prescribed modulo $`d`$. In this case no $`m=0`$ term survives. For nonzero $`m`$, the real average weight at fixed $`m`$ multiplies the zero Fourier integral of
```math
\frac{y^t}{(u+i m y)|u+i m y|^{2t}}\quad (u\in\mathbb R),
```
which is purely imaginary by parity. In both cases the additional restrictions at $`N`$ are independent by the Chinese remainder theorem. This gives the claimed common phase, real in the first case and imaginary in the second. The cusp-period identities continue on compact loops to real $`s`$ near one.

## 4. Continuation with an ordinary cutoff

By Hodge theory take a weight-two cusp form $`g`$ at level $`N`$ such that
```math
I(D,C)=\operatorname{Re}\int_D g(z)\,dz
```
for all absolute cycles $`D`$. By the displayed correspondence convention the integral on $`T_m\Delta_\chi`$ uses $`T_m g`$ on $`\Delta_\chi`$. The linear functional $`G\mapsto\int_{\Delta_\chi} G(z)\,dz`$ is a finite complex linear combination $`\sum_j b_j a_j(G)`$ of Fourier coefficients on the finite-dimensional cusp space, by injectivity of the Fourier expansion. Since
```math
a_j(T_m g)=\sum_{\substack{r\mid(m,j)\\(r,N)=1}}
                         r\,a_{mj/r^2}(g)=a_m(T_j g),
```
the coefficients $`u_m(C)`$ are the real parts of the coefficients of $`\sum_j b_j T_j g`$. Taking the half-sum with the form $`G(z)\mapsto\overline{G(-\bar z)}`$ gives a cusp form $`g_C`$ with the required coefficients. Integrality follows from the absolute intersection, independent of this representation. In particular (2) is an identity with $`b(s)d^{-s}L(g_C,s)`$. The Mellin integral for a cusp form gives continuation to $`s=1`$, and the left side continues on compact paths by the Fourier expansions of (1). For complex continuation of the imaginary part one takes the difference of the original analytic family and its conjugate at the conjugated parameter, divided by $`2i`$.

Here is an elementary cutoff estimate to justify moving from continuation to (3). We give the details for any weight-two cusp form $`G`$ at level $`N`$. Use the Fricke transform $`G^*=G|_2 W_N`$ in determinant-normalized slash notation, and put $`c=4\pi^2/N`$. The weight-two Hecke bound on a fixed level gives
```math
|a_n(G)|+|a_n(G^*)|\ll_{\epsilon,G} n^{1/2+\epsilon}.
```
One can use the usual newform bound and finitely many dilates. For the elliptic specialization below Hasse and the prime-power recurrence suffice. The first Riesz mean satisfies
```math
\begin{aligned}
        S_1(x)&=\sum_{n\le x} (x-n)a_n(G)\\
              &=-c\sum_{n\ge1} a_n(G^*)
                         \left(\frac{x}{c n}\right)^{3/2}
                                       J_3(2\sqrt{c n x}) .
 \end{aligned}                                                       \tag{9}
```
To verify this take the Laplace transform in $`x`$ at $`v>0`$. The left side gives $`v^{-2}G(iv/(2\pi))=-c v^{-4}G^*(2\pi i/(Nv))`$ by the Fricke formula. The transform of the Bessel factor on the right is $`v^{-4}e^{-cn/v}`$ by the power series for $`J_3`$. For each fixed $`n`$ the series is integrable term by term after taking absolute values. For summation over $`n`$ instead use $`|J_3(w)|\ll w^{-1/2}`$ for $`w>0`$, bounding the summands before transformation by $`O(x^{5/4}n^{-5/4+\epsilon})`$. This also gives continuity and proves (9) by uniqueness of the Laplace transform.

For $`x\ge2`$, $`H=x^{1/3}`$, put $`Y=x/H^2`$. Take the difference quotient of (9) on $`[x,x+H]`$. For $`n\le Y`$ differentiate the Bessel factor to get $`(x/(cn))J_2(2\sqrt{c n x})`$, using the variable in that interval. For larger $`n`$ bound the two endpoints separately. The standard bound $`|J_\nu(w)|\ll_\nu w^{-1/2}`$ for $`\nu=2,3`$ follows also by the oscillatory integral on $`[0,\pi]`$, cutting out distance $`w^{-1/2}`$ around $`\pi/2`$ and integrating by parts outside for $`w>1`$. The difference quotient is bounded by
```math
O_{G,\epsilon}\left(
                   x^{3/4}Y^{1/4+\epsilon}
                       +H^{-1}x^{5/4}Y^{-1/4+\epsilon}\right).
```
It differs from the sharp sum $`\sum_{n\le x}a_n(G)`$ by $`O_{G,\epsilon}(Hx^{1/2+\epsilon})`$. Thus the sharp sum is $`O_{G,\epsilon}(x^{5/6+\epsilon})`$. Partial summation proves ordinary convergence locally uniformly for $`\operatorname{Re}s>5/6`$, also with any fixed logarithmic power. This proves (3) and (4).

## 5. Specialization to the real elliptic cycle

Let $`\phi:X_0(N)\to E`$ be the modular parametrization with
$`\phi^*\omega=c_\phi\,2\pi i f(z)\,dz`$, $`c_\phi>0`$, $`\omega=dx/(2y)`$.
Use the period convention of [`marked-59.md`](marked-59.md), in particular
```math
\Omega_E=2\omega^+,\qquad
          \frac{\sqrt d\,L(E\otimes\chi,1)}{\omega^-}=32 .
```
Use cycles $`\gamma^+,\gamma^-`$ on the elliptic curve with periods $`\omega^+`$, $`i\omega^-`$, respectively. The full real two-torsion gives the rectangular lattice in this basis. Thus $`I(\gamma^-,\gamma^+)=-1`$.

The Gauss sum calculation of [`marked-59.md`](marked-59.md) is
```math
\int_{\phi_*\Delta_\chi}\omega
             =c_\phi\, i\sqrt d\,L(E\otimes\chi,1)
             =32c_\phi i\omega^- .
```
Since this differential detects both real homology coordinates, $`\phi_*\Delta_\chi=32c_\phi\gamma^-`$. For every $`m`$ the same calculation after $`T_m`$ multiplies the result by $`a_m(f)`$, including when $`m`$ has bad factors. Hence
```math
u_m(\phi^!\gamma^+)
          =I(\phi_*T_m\Delta_\chi,\gamma^+)=-32c_\phi\,a_m(f).
```
The transfer here may be defined by a loop avoiding the finite branch locus, or by the homology map dual to pushforward under intersection. The former gives the same class on the compact curve by lifting small circles around branch points.

In particular, if $`\mathcal P(s)=\int_{\pi^!\phi^!\gamma^+}\eta_s`$, then
```math
\boxed{\displaystyle
              \mathcal P(s)=-32c_\phi\, d^{-s} b(s)\,L(E,s),\qquad
             \mathcal P''(1)=-\frac{32\pi c_\phi}{d}\,L''(E,1).}      \tag{10}
```
The second derivative in (10) uses $`s`$, with $`b(1)=\pi`$ and $`L(E,1)=L'(E,1)=0`$. Differentiating the family in $`t`$ gives four times this derivative, since $`s=1+2t`$. In the notation of the diagonal family the $`t`$-derivative of order two is the sum of the two pure second derivatives and twice the mixed derivative. Thus the half-sum computation has a closed-form version on the fixed modular curve. This version uses the two original families in (1), before the split cutoffs and the normalizations of the Fourier projection.

Equivalently $`\phi_*\pi_*\eta_s`$ denotes the real cohomology class whose periods are these transferred periods. Its period at $`\gamma^-`$ is zero because all the $`\phi_*T_m\Delta_\chi`$ lie on the same imaginary line. Since $`\operatorname{Re}\omega`$ has period $`\omega^+`$ on $`\gamma^+`$, the sought equality $`L''(E,1)/(2\Omega_E)=R_E`$ is exactly
```math
\boxed{\displaystyle
        \left.\frac{d^2}{ds^2}[\phi_*\pi_*\eta_s]\right|_{s=1}
              =-\frac{128\pi c_\phi}{d}\,R_E[\operatorname{Re}\omega].}
                                                                        \tag{11}
```
Here $`R_E`$ is the determinant of the full abscissa heights of $`P=(1,12)`$ and $`Q=(8,12)`$ as in [`marked-period.md`](marked-period.md). The calculation gives the integral cycles and their exact Hecke coefficients in the left side. It does not identify the real scalar of that class with the height determinant. In fact the calculation shows that on this elliptic component all the individual unweighted cycles already lie on a single integral line. Their varying scalar factors and the limiting logarithmic weights in (4) are essential.

## 6. A pointwise cancellation at the center

Normalize $`\phi(\infty)=O`$ and use the integral multiplier $`1\le c_\phi\le2`$ of [`marked-eisenstein.md`](marked-eisenstein.md). At $`s=1`$ we have the stronger equality of meromorphic differentials
```math
\phi_*\pi_*(A_0 B_0\,dz)=0.                    \tag{12}
```
We first give the residue calculation, then the cusp images and the holomorphic conclusion. The input on modular cusps is the ordinary classification on $`X_0(N)`$. For a reduced cusp $`a/b`$, with $`c=(b,N)`$, the parameters are $`c`$ and the unit $`a(b/c)`$ modulo $`(c,N/c)`$. The field of definition is contained in $`\mathbb Q(\zeta_{(c,N/c)})`$, and the width is $`w_c=N/(c^2,N)`$.

Write $`M=N/32=595,\ k=L(\chi,1)`$, and $`V_m A_0(z)=A_0(mz)`$. The constant term of $`A_0`$ at a matrix with first column $`(\alpha,\gamma)^t`$ is
```math
k\chi(\alpha)\quad(d\mid\gamma),\qquad
        -ik\chi(\gamma)/\sqrt d\quad(d\nmid\gamma).
```
For the second formula, factor the matrix modulo left action of $`\Gamma_0(d)`$ as the inversion matrix followed by a translation. The left character is $`\chi(\gamma)`$, and the inversion constant follows from $`A_0|_1 W_d=-i A_0`$ in [`marked-59.md`](marked-59.md). For $`V_m A_0`$ take the primitive column $`(m\alpha/g,\gamma/g)^t`$ with $`g=(m,\gamma)`$ and multiply the constant by $`g/m`$. This follows by factoring the upper triangular matrix with diagonal entries $`g,m/g`$ after completing that column, and using the unnormalized dilation $`V_m`$.

Take $`m\mid N`$ and trace the product $`A_0 V_m A_0`$ from $`dN`$ to $`N`$ at the cusp of parameter $`c`$. The $`d+1`$ matrices are indexed by the projective bottom rows at $`d`$. Exactly one transformed first column has lower entry divisible by $`d`$, and for all of them $`g=(m,c)`$. The constants just computed give for the trace
```math
k^2\frac{g}{m}\big(\chi(m/g)-\chi(g)\big)
                 = k^2\frac{g}{m}\chi(g)(\chi(m)-1).
```
Use $`B_0=\sum_{r\mid N}\mu(r)\chi(r)V_{N/r}A_0/r`$ with the Möbius function $`\mu`$. As $`\chi(2)=-1`$ and all odd prime factors of $`N`$ split, only odd $`r`$ contribute. The resulting constant of $`\pi_*(A_0 B_0\,dz)`$ before the $`dz`$ is
```math
-\frac{2k^2}{N}\sum_{r\mid M}\mu(r)\,(N/r,c)\chi((N/r,c)).
```
It vanishes if any prime of $`M`$ does not divide $`c`$, by cancellation over that prime. For $`c=M2^j`$ it is $`-2k^2\varphi(M)(-2)^j/N`$, where $`\varphi`$ is Euler's totient. Multiplication by $`w_c/(2\pi i)`$ gives the residues. Apart from a common factor the residues per cusp for $`0\le j\le5`$ are
```math
(32,-16,8,-8,16,-32).                      \tag{13}
```
In particular they are exchanged with opposite sign by $`W_{32}`$, which replaces $`j`$ by $`5-j`$ without changing the odd denominator.

Every cusp of $`X_0(N)`$ maps into $`E[2]`$. Indeed $`(c,N/c)\mid4`$, so the images are in $`E(\mathbb Q(i))`$. For $`p=13,29`$, each of the $`p+1`$ terms of $`T_p`$ at a cusp is that same cusp since $`p\equiv1\bmod 4`$. This follows directly from the cusp parameters, including after removing any common factor $`p`$. The correspondence from $`X_0(N)`$ to $`E`$ given by summing the images under $`\phi`$ of these terms equals $`a_p(f)\phi`$. The two maps agree on differentials by the Hecke identity and at $`\infty`$ by normalization. Thus the cusp images are killed by both $`16`$ and $`36`$, the values of $`p+1-a_p(f)`$. Reduction at a prime above each of $`13,29`$ is injective on 4-torsion and both residue fields have degree one. Hence $`E(\mathbb Q(i))[4]`$ has at most four elements and equals the rational full two-torsion.

The Atkin–Lehner involution $`W_{32}`$ on $`\phi`$ acts by $`-1`$ up to a translation, since the full Fricke sign is $`-1`$ and the three odd involutions act on $`f`$ by $`+1`$. The translation is zero. Indeed $`W_{32}\infty`$ is the cusp $`1/M`$, and the edge computation (15) of [`marked-eisenstein.md`](marked-eisenstein.md) gives
```math
|\operatorname{Re}(G(1/M)-G(0))|<\omega^+/8,\qquad
  |\operatorname{Im}(G(1/M)-G(0))+2\omega^-|<\omega^-/8 ,
```
where $`dG=2\pi i f(z)\,dz,\ G(\infty)=0`$. Here $`G(0)=L(E,1)=0`$. The image is a two-torsion point and the bounds, with the integral multiplier $`c_\phi`$, force the origin. For a replay using the same scaled-integer error bounds as in [`marked-eisenstein.md`](marked-eisenstein.md) §6 one needs only two of the Fourier tables.

```python
import runpy
from cypari2 import Pari
m = runpy.run_path("marked-eisenstein.py")
p = Pari()
E = p.ellinit([0, -27, 0, 170, 0])
N = m["N"]
a = [0] + list(map(int, p.ellan(E, 12*N)))
assert [r+1-a[r] for r in (13,29)] == [16,36]
tables = {r: m["fourier_table"](r,a) for r in (32,N)}
x, y = m["edge"]((595,1), tables)
u, v = (m["period_square_roots"](j) for j in (7,10))
assert 16*abs(x) < u and 16*abs(y+2*v) < v
```

The pushforward of a meromorphic differential with only simple poles has at most simple poles and sums the residues over each fiber. This follows also by tracing the Laurent expansion under $`q\mapsto q^e`$. By (13) and the identities $`\phi W_{32}=-\phi,\ \phi(\text{cusps})\subset E[2]`$, the residues now cancel in every fiber. The resulting differential on $`E`$ is holomorphic. All periods of its imaginary part vanish by (2) and the calculation in §5 at the central zero. A holomorphic differential on an elliptic curve with that property is zero, proving (12).

## 7. The first derivative potential and open paths

Let $`\Phi=\phi\pi`$, and on the complement of the branch values and cusp images form the odd projection
```math
\psi_s=\tfrac12\left(\Phi_*\eta_s-[-1]^*\Phi_*\eta_s\right),\qquad
    \lambda(s)=-\frac{32c_\phi b(s)}{d^s\omega^+} L(E,s).
```
Include the negatives of those exceptional values in the excluded set. This projection retains the full cohomology class since $`[-1]`$ acts as minus one on $`H^1(E)`$. For real $`s`$ near one there is a unique odd continuous primitive after the harmonic term is removed:
```math
\boxed{\displaystyle
          \psi_s=\lambda(s)\operatorname{Re}\omega+dF_s,\qquad
          F_s(-T)=-F_s(T),\qquad F_s(\bar T)=F_s(T).}               \tag{14}
```
The identity of differentials holds on the open set, and local potentials, hence path integrals, extend across the excluded points. In particular $`F_s`$ vanishes on all of $`E[2]`$. The functions are real analytic in $`s`$ near one with values in continuous functions. At the center
```math
F_1=0,\qquad \psi'_1=dF'_1,\qquad
       \psi''_1=-\frac{32\pi c_\phi}{d\omega^+}L''(E,1)
                            \operatorname{Re}\omega+dF''_1 .        \tag{15}
```

Here are details of extension and regularity. For an interior point above a branch value, a local smooth primitive of $`\eta_s`$ exists by closedness. In the coordinate $`w=q^e`$ of the map, the sum of its values on the $`e`$ inverse branches is continuous at zero. Subtracting its limiting constant gives $`O(|w|^{1/e})`$. The bounds for derivatives of order $`a`$ off the value are $`O(|w|^{1/e-a})`$ for $`a=1,2,3`$, by the chain rule.

At a cusp use the exponential local parameter $`q`$ and $`Y=\log(1/|q|)`$. The common-phase calculation in §3 gives a local primitive of the form
```math
C_+(s)Y^s+C_-(s)Y^{2-s}+\text{constant}
                           +O\big(|q| Y^A\big)                      \tag{16}
```
for $`s`$ in a sufficiently small interval about one. The constants absorb the cusp width. To verify the error, integrate the nonconstant terms from infinity along a vertical ray, using closedness and the vanishing horizontal period. Nonzero frequencies of each factor at the cusp have absolute frequency at least the reciprocal of the width, because the stabilizer acts trivially on each factor. Indeed for a cusp of denominator $`c`$ at level $`dN`$, the lower-right entry of the width translation after conjugation is $`1`$ modulo $`d`$, since either $`d\mid c`$ or $`d`$ divides the width. The Fourier expansion and its fixed derivatives thus have exponential decay times a polynomial in $`Y`$ after removal of the constant. The bound in (16) holds with a possibly larger $`A`$ after applying up to three derivatives in $`Y,\arg q`$, and also after any fixed parameter derivatives. The expansions continue locally uniformly to complex parameters near one by the conjugation convention of §4.

The point below the cusp is in $`E[2]`$. Use the elliptic logarithm based there as coordinate $`w`$, so $`[-1]`$ sends $`w`$ to $`-w`$. Inverting $`\Phi`$ gives on each branch
```math
Y=e^{-1}\log(1/|w|)+C+O(|w|^{1/e}).
```
The constant $`C`$ is independent of the branch, by expanding the inverse as a power series in $`w^{1/e}`$ with nonzero linear term. In the odd projection all the radial terms of (16) evaluated at $`e^{-1}\log(1/|w|)+C`$ cancel. The rest is $`O(|w|^{1/e}(1+|\log|w||)^A)`$, with derivative of order $`a\le3`$ costing at most $`|w|^{-a}`$ and increasing $`A`$ if necessary. These are bounds on the local primitives. They hold for parameter derivatives as well.

This proves extension by continuous local primitives. The periods computed in §5 are exactly the periods of $`\lambda(s)\operatorname{Re}\omega`$, giving the globally single-valued difference potential. Odd normalization removes the additive constant. Complex conjugation $`z\mapsto-\bar z`$ fixes $`\eta_s`$ as a real form, by the real row weights, and commutes with the maps, proving the conjugation relation in (14). The local expansions and integration on compact paths give the claimed parameter regularity. Formula (12) and the double zero now give (15).

In particular a positive real half-period path from $`O`$ to $`(17,0)`$ has integral
```math
\int_{O}^{(17,0)}\psi_s
                       =-\frac{16c_\phi b(s)}{d^s}L(E,s).
```
The path follows the connected real circle in the direction of positive $`\omega`$. Its ends are fixed by inversion, so the exact term vanishes for every $`s`$. For the other open paths the exact term can be removed by the following uniform division average.

## 8. Uniform division averaging

Use the normalized Haar measure and linear coordinates on the real two-dimensional torus $`E(\mathbb C)`$. Choose $`0<\alpha<1`$ less than $`1/e`$ for all local degrees of $`\Phi`$. Uniformly for $`T\in E(\mathbb C)`$ and $`j=0,1,2`$,
```math
\frac1m\sum_{[m]Z=T} F^{(j)}_s(Z)
                            =O_\alpha(m^{-1-\alpha})                \tag{17}
```
for $`m\ge1`$ and $`s`$ in a small closed interval about one. The superscripts denote parameter derivatives. In particular there are $`m^2`$ terms and the normalization is $`m^{-1}`$, as appropriate for the trace of a one-form.

To prove (17), the local bounds of §7 give for $`F_s^{(j)}`$, after subtracting the value at a singular point, a bound $`O(r^\alpha)`$ and for derivatives of order $`a=1,2,3`$ a bound $`O(r^{\alpha-a})`$, where $`r`$ is distance to the point. Smooth cutoffs allow this subtraction separately near every such point. For a nonzero Fourier frequency $`n`$ of length $`R`$, the part at distance $`r\le 2/R`$ contributes $`O(R^{-2-\alpha})`$. On dyadic annuli $`r\ge1/R`$, integrate three times in the frequency direction using a smooth partition. The resulting bounds $`O(R^{-3}r^{\alpha-1})`$ sum to $`O(R^{-2-\alpha})`$, also accounting for the smooth part away from the exceptional set. Thus the Fourier series is absolutely convergent, and the constant coefficient is zero by oddness. Averaging over the division points retains just the frequencies $`mn`$, and the normalization in (17) gives at most
```math
O\left(m\sum_{n\ne0}|mn|^{-2-\alpha}\right)
                            =O_\alpha(m^{-1-\alpha}).
```

For a fixed path $`\Gamma`$ on $`E(\mathbb C)`$ and its full lift under multiplication by $`m`$, (14)–(17) imply
```math
\frac1m\int_{[m]^!\Gamma}\psi_s^{(j)}
            =\lambda^{(j)}(s)\int_\Gamma\operatorname{Re}\omega
                                         +O_\alpha(m^{-1-\alpha}).
```
Indeed the harmonic form on each of the $`m^2`$ lifts integrates to $`1/m`$ of its integral on the original path. The error comes just from the endpoint sums and is uniform in those endpoints. This includes paths between algebraic points, with all local potentials interpreted by continuity. In particular the first derivative disappears in this normalized average, and the second retains the scalar of (11). Neither (14) nor (17) is an arithmetic evaluation of $`F'_1`$ on rational points or an identity for the canonical height matrix.
