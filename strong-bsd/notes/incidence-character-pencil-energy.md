# Logarithmic energy of the split pencil and one height on every Selmer model

The primitive simultaneous table at $`s=1`$ is a logarithmic potential on the projective line. On the split locus this potential is constant and minimizes the energy. The minimum determines the endpoint $`U_p(1)`$ of [`incidence-character-pencil-nonsplit.md`](incidence-character-pencil-nonsplit.md). The same potential is obtained by pushing down a canonical two-point height.

Here is the global calculation. Use a minimal differential $`\omega`$ of $`E/\mathbb Q`$, Haar probability $`\mu_v=|\omega|_v/V_v`$ on $`E(\mathbb Q_v)`$, and the local Néron function $`g_v`$ with $`g_v(P)+\log|t(P)|_v\to0`$ in a minimal tangent parameter at the origin. In particular $`2\sum_v g_v(P)=H(P)`$, the full logarithmic canonical abscissa height for a nonzero rational point. Write
```math
\begin{aligned}
   M_v(z)&=\int_{E(\mathbb Q_v)} e^{(1-z)g_v(P)}d\mu_v(P),\\
   A_v(z)&=\frac{\zeta_v(1)}{\zeta_v(z)}M_v(z),\qquad
   \mathcal H(z)=\prod_v A_v(z),\\
   \zeta_p(z)&=(1-p^{-z})^{-1},\qquad
   \zeta_\infty(z)=\pi^{-z/2}\Gamma(z/2).
 \end{aligned}                                                       \tag{1}
```
The product converges absolutely for $`\Re z>1/2`$. It has $`\mathcal H(1)=1`$, and its continuation along the positive real axis satisfies
```math
\boxed{\displaystyle
    \mathcal H(z)=\frac{C_E}{\Omega_E c}\, z^b(1+O_E(z))
                                \qquad (z\downarrow0).}             \tag{2}
```
Here $`b`$ is analytic rank, $`C_E=L^{(b)}(E,1)/b!`$, $`\Omega_E=V_\infty`$ is the full period and $`c=\prod_p c_p(E)`$. The proof uses modularity and the Rankin–Selberg residue at one. We also give a finite coefficient cutoff without elliptic RH.

For an $`m`$-covering $`\pi_\xi:C_\xi\to E`$ consider the same pair of arguments at every place,
```math
P-Q,\qquad P-Q+\pi_\xi(Q),\qquad P,Q\in C_\xi.             \tag{3}
```
For $`m=2`$ on the trivial covering these are $`P-Q,P+Q`$. Averaging over the local Kummer classes makes the two arguments independent Haar, giving $`M_v(z)^2`$. The global Gaussian on the same two arguments, averaged over the actual Selmer coverings, has leading coefficient $`d_E^2/(R_E\#\mathcal X[m])`$ at scale $`z^{-r}`$, where $`r`$ is the rational rank, $`d_E`$ the torsion order, $`R_E`$ the full-height regulator and $`\mathcal X`$ the Tate–Shafarevich group. Thus (2) and the global count give the desired two sides. Their product is evaluated in §6. The independent local average and the coherent localization of global classes are different operations, and the leading-term comparison remains open.

## 1. The minimal tangent normalization and the determinant

For definiteness use a global minimal Weierstrass equation with standard $`b_i`$ invariants. A homogeneous duplication lift is
```math
D(X,Z)=\big(X^4-b_4X^2Z^2-2b_6XZ^3-b_8 Z^4,\
          4X^3Z+b_2X^2Z^2+2b_4XZ^3+b_6Z^4\big).
```
Write $`\mathbf x(P)=(x(P),1)`$ off $`O`$ and $`\mathbf x(O)=(1,0)`$. For a nonzero lift $`a`$ set
```math
G_v(a)=\lim_{n\to\infty}4^{-n}\log\|D^n(a)\|_v,\qquad
        g_v(P)=\tfrac12G_v(\mathbf x(P))\quad(P\ne O)
```
using the maximum norm. The two forms have no common projective zero. Hence $`\log\|D(a)\|_v-4\log\|a\|_v`$ is bounded on the projective line, and telescoping proves existence, continuity and $`G_v(ca)=G_v(a)+\log|c|_v`$. At good primes the two forms stay coprime so $`G_p=\log\|\cdot\|_p`$. In particular only finitely many places contribute to the sum on any rational point, and taking the sum gives the stated canonical height. For the tangent parameter $`t=-x/y`$ we have $`x=t^{-2}(1+O(t))`$ and $`\omega=(1+O(t))\,dt`$. Thus $`g_v+\log|t|_v\to0`$ since $`G_v(1,0)=0`$. At a finite prime the identity $`g_p=-\log|t|_p`$ holds on the entire formal kernel, even at bad reduction, by the leading unit of the first coordinate of $`D`$ and the integral formal series for $`x`$.

Over the reals the error in the tangent formula is $`O(|t|^\alpha)`$ for some $`\alpha>0`$. Indeed the bounded projective difference in the preceding paragraph is Lipschitz on the compact real projective line, as is the duplication map there. If the latter has Lipschitz bound $`L\ge1`$, choose $`0<\alpha\le1`$ with $`L^\alpha<4`$. The telescoping series for $`G_\infty-\log\|\cdot\|_\infty`$ then converges in the Hölder norm of exponent $`\alpha`$.

For $`P\ne\pm Q`$, using any nonzero projective lifts $`a,b`$ of the two abscissas,
```math
\boxed{\displaystyle
       g_v(P-Q)+g_v(P+Q)
          =G_v(a)+G_v(b)-\log|\det(a,b)|_v .}                     \tag{4}
```
For a verification write $`h(P,Q)=x(P)-x(Q)`$ and $`\psi(P)=2y(P)+a_1x(P)+a_3`$. The left side of (4) minus the right with affine lifts extends continuously over the compact product of local point groups. This follows from the tangent singularity and the divisor
```math
\operatorname{div}(h)=[P=Q]+[P=-Q]-2[P=O]-2[Q=O]
```
on $`E^2`$. At any intersection use the pullbacks of the respective tangent parameters as local equations of the divisors, whose product with the indicated powers differs from $`h`$ by a regular unit. By the duplication lift, $`g_v(2P)=4g_v(P)-\log|\psi(P)|_v`$ on the regular locus. Also
```math
\frac{h(2P,2Q)}{h(P,Q)^4}
              =-\frac{\psi(P-Q)\psi(P+Q)}{\psi(P)^2\psi(Q)^2}.
```
Indeed their divisors agree by the displayed divisor and
$`\operatorname{div}(\psi)=[2]^*[O]-4[O]`$, and the constant follows by $`Q\to O`$. Thus the continuous difference is multiplied by four by simultaneous doubling. Boundedness forces it to vanish. Homogeneity and continuity off the common abscissa give (4), including one origin.

## 2. The primitive table as an equilibrium potential

Fix an odd good prime of the minimal equation. Write
```math
F(X,Z)=4X^3 Z+b_2X^2 Z^2+2b_4XZ^3+b_6 Z^4,\qquad
    n_p=p+1-a_p,\quad \lambda=p^{-1}.
```
Thus the split directions including the branches are precisely the abscissas of $`E(\mathbb Q_p)`$. Multiplication of $`F`$ by a square unit makes no difference here. In particular this applies to the quartic in [`incidence-character-pencil-pair.md`](incidence-character-pencil-pair.md), whose completed-square equation has an extra factor four.

Give the projective line its measure $`dw`$ from additive Haar in the two primitive charts $`(x,1)`$, $`x\in\mathbb Z_p`$, and $`(1,y)`$, $`y\in p\mathbb Z_p`$, with $`\mathbb Z_p`$ of mass one. Define
```math
d\nu_p(w)=\mathbf1_{F(w)\in\mathbb Q_p^{\times2}}
                                   |F(w)|_p^{-1/2}dw,\qquad
  T_p(y)=\int v_p(\det(w,y))\,d\nu_p(w)
```
with primitive lifts of projective directions. There is no atom at a branch. By the two sheets and $`\omega=dx/(2y_E+a_1x+a_3)`$ on the affine curve, the pushforward $`\sigma_p`$ of Haar probability is $`2p\nu_p/n_p`$. In particular $`\nu_p`$ has mass $`n_p/(2p)`$. The factor two counts the two points above an ordinary split direction.

For a split $`y=x(Q)`$, (4) and the good norm give
```math
\begin{aligned}
       (\log p)\int v_p(\det(w,y))\,d\sigma_p(w)
       &=\int (g_p(P-Q)+g_p(P+Q))\,d\mu_p(P)\\
       &=2(\log p)\sum_{j\ge1}\frac{1}{n_p p^{j-1}} .
 \end{aligned}
```
Indeed $`g_p/\log p`$ is the depth in the formal group, zero outside the formal kernel. The kernel at depth $`j`$ has index $`n_p p^{j-1}`$. Both translations preserve Haar, also for $`Q`$ of order two. Hence $`T_p(y)=1/(p-1)`$ at **all** split directions.

If $`F(y)\ne0`$, let $`k=\lfloor v_p(F(y))/2\rfloor`$ and $`\chi`$ be zero at odd valuation and the Legendre symbol of the unit part otherwise. Then
```math
(p-1)T_p(y)=
            1-\frac{(1-\chi)(1+\lambda)}{2(1-\chi\lambda)}\lambda^k .
                                                                    \tag{5}
```
For a nonsplit unit $`y`$ in the sense $`F(y)`$ is a nonsquare unit, the potential vanishes since its reduction disk is disjoint from the support. At a nonsplit direction in a branch disk, $`F`$ is a local parameter there, with differences of equal absolute value to the chart differences. The contribution from split values of valuation $`2j`$, $`j\ge1`$, has mass $`(1-\lambda)\lambda^j/2`$. Its determinant valuation against $`y`$ equals $`\min(2j,v_p(F(y)))`$, even at equality since the unit classes differ. Summing gives (5). In the zero-discriminant case take the deficit on the right to be zero.

Let $`\Phi_p(y;1)`$ denote the primitive quadratic-order factor at $`s=1`$ of the nonsplit note. Comparing (5) with (1) there at $`q=0`$ gives
```math
\boxed{\displaystyle
       \Phi_p(y;1)=(1-\lambda)(1+2T_p(y)).}                        \tag{6}
```
This is an identity on all primitive directions. The content sum at $`s=1`$ in that note is consequently
```math
G_p(F(y);q)=1+\lambda
       -2\lambda(1-q)U_p(q)(1-(p-1)T_p(y)).
```

For any probability $`\sigma`$ supported on the split locus, use the energy
```math
I_p(\sigma)=\iint v_p(\det(w,y))\,
                                      d\sigma(w)d\sigma(y).
```
The determinant valuation is the sum over $`j\ge1`$ of the indicators of equal reduction in $`\mathbb P^1(\mathbb Z/p^j)`$. Thus
```math
I_p(\sigma)-I_p(\sigma_p)=
             \sum_{j\ge1}\sum_{B\ {\rm at\ depth}\ j}
                                (\sigma(B)-\sigma_p(B))^2\ge0 .      \tag{7}
```
Here $`B`$ ranges over the reduction disks. The cross term is finite and equals $`I_p(\sigma_p)`$ by the constant potential proved above, so the equality includes infinite energy. Equality of energies determines all disk masses. This proves uniqueness of the minimizer. The normalization of the scalar in §2 of the nonsplit note is exactly
```math
\boxed{\displaystyle
       U_p(1)=\frac{p+1}{2}\min_\sigma I_p(\sigma)
              =\frac{p(p+1)}{(p-1)n_p}
              =-\frac{p+1}{\log p}M'_p(1).}                       \tag{8}
```
In particular the energy determines the local point count without any differentiation of a global product.

## 3. The local singular residue at every place

The integral $`M_v(z)`$ exists for $`\Re z>0`$. The tangent calculation gives
```math
\lim_{z\downarrow0} A_\infty(z)=\frac1{\Omega_E},\qquad
       \lim_{z\downarrow0} A_p(z)=\frac1{V_p}
                       =\frac{L_p(E,1)}{c_p(E)} .                  \tag{9}
```
Indeed the two real sides near the origin give $`M_\infty(z)=2/(z\Omega_E)+O_E(1)`$, using the Hölder error of §1. The reciprocal of $`\zeta_\infty(z)`$ is $`z/2+O(z^2)`$ and $`\zeta_\infty(1)=1`$. At a finite prime the contribution of the formal kernel is
```math
\frac{1-\lambda}{V_p}\sum_{j\ge1}p^{-jz}
                         =\frac{(1-\lambda)u}{V_p(1-u)},
                         \qquad u=p^{-z}.
```
The remaining integral is entire in $`z`$, since $`g_p`$ is bounded there. The equality for $`V_p`$ follows from the minimal differential, the smooth identity component on reduction and the index of that component. All limits in (9) have error $`O_v(z)`$.

At good primes the complementary integral is $`1-1/n_p`$ since $`g_p=0`$ there. Therefore, putting $`d=a_p/p,\ P_p(u)=1-du+\lambda u^2`$,
```math
M_p(z)=1+\frac{u-\lambda}{P_p(1)(1-u)},\qquad
 A_p(z)=\frac{1-d+(d-\lambda)u}{(1-\lambda)P_p(1)} .                \tag{10}
```
The Euler-normalized local factor retains the $`s=1`$ primitive potential through its first derivative at $`z=1`$, since
```math
A'_p(1)=(\log p)\left(\frac{1}{p-1}
                                      -\frac{U_p(1)}{p+1}\right)
```
for odd good $`p`$. In particular these derivatives are absolutely summable by Hasse.

## 4. Global continuation and the constant

Take $`S`$ to contain the bad primes and two. Use the normalized symmetric-square function $`L_2^S(s)`$ with local inverse roots $`\alpha_p^2/p,1,\beta_p^2/p`$ outside $`S`$, where $`\alpha_p+\beta_p=a_p,\ \alpha_p\beta_p=p`$. Its value at one is finite and nonzero. For this input one may use the classical Rankin–Selberg theorem for a holomorphic cusp form applied to the modular form of $`E`$. Explicitly
```math
\sum_{(n,\prod_{p\in S}p)=1}\frac{|a_n|^2}{n^{1+s}}
                   =\frac{\zeta^S(s)L_2^S(s)}{\zeta^S(2s)}
                         \qquad (\Re s>1).
```
The full series has a simple pole at one with positive residue. Removal of finitely many Euler factors preserves this property because each of those factors is finite and positive at one. The displayed equality follows from the Hecke recurrence. It gives the stated continuation near one, also in the CM case.

In the norm of absolute power-series coefficients in $`u`$, the good factors satisfy
```math
\begin{split}
      A_p(z)&=1+(d+d^2-\lambda)u+O_1(p^{-3/2}),\\
      A_p(z)P_p(u)&=1+(d^2-\lambda)(u-u^2)+O_1(p^{-3/2}).
 \end{split}                                                       \tag{11}
```
Indeed $`d=O(p^{-1/2})`$ and the constant coefficient in (10) is
$`1+O(p^{-3/2})`$, using the exact cancellation of the first-order $`\lambda`$ terms in the denominator. The trace of the three normalized inverse roots is $`a_p^2/p-1`$. Thus
```math
B_p(u)=A_p(z)P_p(u)
                  \frac{L_{2,p}(1+2z)}{L_{2,p}(1+z)}
                         =1+O_1(p^{-3/2}),\qquad B_p(1)=1 .          \tag{12}
```
The same estimates for the errors in (11) and (12) hold with the coefficient of $`u^j`$ weighted by $`1+j`$, by geometric expansion of the three inverse linear factors at arguments $`\lambda u,\lambda u^2`$. For (11) all the expressions are polynomials of bounded degree.

It follows that (1) converges normally on compact subsets of $`\Re z>1/2`$, and there
```math
\mathcal H(z)=
      A_\infty(z)L(E,1+z)\,
        \frac{L_2^S(1+z)}{L_2^S(1+2z)}
       \prod_{p\in S}\frac{A_p(z)}{L_p(E,1+z)}
       \prod_{p\notin S}B_p(p^{-z}).                              \tag{13}
```
The right side continues the product along the positive axis. The last product has limit one with $`O_E(z)`$ error, by (12) and $`\sum p^{-3/2}\log p<\infty`$. The symmetric-square ratio tends to one with the same order of error, the finite product tends to $`1/c`$, and the real factor gives $`1/\Omega_E`$. This proves (2). Retaining only the leading trace term of (11) would miss the second-order combination giving the symmetric-square ratio. No local normalization other than (1) has been inserted to remove that ratio at the endpoint.

### Finite integer cutoff

One can take the limit using finite sums of the actual factors (10). For $`p\notin S`$ put
```math
A_p(z)=a_{p,0}(1+\gamma_p p^{-z}),\qquad
      a_{p,0}=\frac{1-d}{(1-\lambda)P_p(1)},\qquad
      \gamma_p=\frac{d-\lambda}{1-d}.
```
Enlarge $`S`$ by the finitely many primes with $`1-d=0`$, if any. The product of the $`a_{p,0}`$ converges absolutely with tail $`1+O(X^{-1/2})`$ beyond $`X`$ by (11). Let $`\gamma(n)`$ be multiplicative, supported on squarefree integers prime to $`S`$, with these first coefficients. For $`z=1/t,\ t\ge2,\ X=2^{t^2}`$ one has
```math
\begin{aligned}
 \mathcal H(1/t)={}&
      A_\infty(1/t)\prod_{p\in S}A_p(1/t)
      \prod_{\substack{p\le X\\p\notin S}}a_{p,0}
                 \sum_{n\le X}\frac{\gamma(n)}{n^{1/t}}
                              +O_E(e^{-c_0 t})                    \tag{14}
 \end{aligned}
```
for some $`c_0>0`$.

To prove this, convolve the coefficients of $`L^S(E,1+z)`$ with those of the local series $`(1+\gamma_p u)P_p(u)`$. The latter equal one plus $`O_1(1/p)`$ by (11). Their global sum of absolute coefficients through $`x`$ is bounded by a fixed power of $`1+\log x`$ via Mertens' theorem. By modularity the former have partial sums $`O_E((1+\log x)^2)`$ as in §4 of the nonsplit note. Hence the partial sums of $`\gamma(n)`$ are bounded by a fixed power of $`1+\log x`$. The Dirichlet series gives the continuation for $`\Re z>0`$ by partial summation, and at $`z=1/t`$ its tail is $`O_E(X^{-1/t}(1+\log X+t)^C)`$ for a fixed $`C`$. The finite product factors in (14) are bounded at this endpoint. This proves (14), with the outer real and finitely many local integrals retained as integrals.

## 5. The same two arguments in local and rational averages

Let $`m\ge2`$ and use an $`m`$-covering $`\pi_\xi:C_\xi\to E`$ with its torsor action. At a place where the covering is soluble give $`C_\xi(\mathbb Q_v)`$ its translated Haar probability. In any local trivialization $`\pi_\xi(Q)=mQ+\delta`$ with the class of $`\delta`$ in $`E(\mathbb Q_v)/mE(\mathbb Q_v)`$ independent of the origin chosen. The sign of the representative can equivalently be reversed with a consistent choice of Kummer map. Define
```math
D_{\xi,v}(P,Q)=g_v(P-Q)+g_v(P-Q+\pi_\xi(Q)).
```
For integration the singular sets have measure zero. For rational sums we prescribe the value zero for a term $`g_v(O)`$ by removing $`-\log|t|_v`$ in the minimal tangent. We denote this prescription by a superscript $`\#`$. Thus it agrees with $`H(O)=0`$, including in a double coincidence.

For a fixed local class write $`J_{v,\delta}(z)`$ for the integral of $`e^{(1-z)D_{\xi,v}}`$ in the two probability variables. The change $`U=P-Q,\ V=U+\pi_\xi(Q)`$ sends the pair to independent Haar restricted to $`V-U\equiv\delta\bmod mE(\mathbb Q_v)`$, with the measure renormalized there. Indeed $`U,Q`$ are independent Haar, and $`mQ`$ is uniform on the image. Thus for $`e_{v,m}=[E(\mathbb Q_v):mE(\mathbb Q_v)]`$
```math
J_{v,\delta}(z)=
       e_{v,m}\int_{V-U\equiv\delta}
                 e^{(1-z)(g_v(U)+g_v(V))}\,d\mu_v(U)d\mu_v(V),
              \qquad
        \frac1{e_{v,m}}\sum_{\delta}J_{v,\delta}(z)=M_v(z)^2 .       \tag{15}
```
All these integrals converge for $`\Re z>0`$. In particular the square of (1) is obtained by the normalized local average of the two-point integral with the local Tate factors squared.

### The double pole and the abscissa quotient

In the residue calculation using only the trivial class,
```math
\lim_{z\downarrow0}
             \left(\frac{\zeta_v(1)}{\zeta_v(z)}\right)^2
               J_{v,\delta}(z)
           =\frac{e_{v,m}}{V_v^2}\mathbf1_{\delta=0}.              \tag{16}
```
Both singularities can contribute together only for $`\delta=0`$. For a proof take a small open neighborhood of $`O`$ contained in $`mE(\mathbb Q_v)`$. On the product of two such neighborhoods use (9). The part where at least one argument stays outside the neighborhood is $`O_v(1/z)`$ before the two Tate factors, by boundedness there and (9) on the other variable.

The exact local index is
```math
e_{v,m}=\frac{\#E(\mathbb Q_v)[m]}{|m|_v}
```
by the Jacobian of multiplication by $`m`$ in the invariant differential and the finite kernel. For $`m=2`$ on a curve with full rational two-torsion it is four at odd primes, eight at two, and two at infinity. Relative to four the product of the exceptional factors is one. Formula (4) already descends to abscissas without any choice of sheet. Integrating its exponential against the pushforward of probability on **each** abscissa therefore gives $`J_{v,0}`$, with no further factor of two. Equivalently the two simultaneous singularities occur at the common rational local two-torsion points, with the inverse Jacobian $`1/|2|_v`$. The local double-pole computation and the pushforward calculation agree also at the real and dyadic places.

### Rational summation on every Selmer covering

Let $`h_m=\#\operatorname{Sel}_m(E)`$. For $`z>0`$ put
```math
\begin{aligned}
    \mathcal R_m(z)&=\frac1{h_m}
       \sum_{\xi\in\operatorname{Sel}_m(E)}
       \sum_{P,Q\in C_\xi(\mathbb Q)}
       \exp\!\left(-\frac{2\pi z}{m}\sum_v D_{\xi,v}^{\#}(P,Q)\right),\\
    \Theta_E(y)&=\sum_{U\in E(\mathbb Q)}e^{-\pi y H(U)} .
 \end{aligned}
```
Then
```math
\boxed{\displaystyle
             \mathcal R_m(z)=
              \frac{\Theta_E(z/m)^2}{m^r\#\mathcal X[m]}.}           \tag{17}
```
Indeed the two global arguments of (3) contribute $`(H(U)+H(V))/2`$ to the sum of local functions. For any ordered $`U,V`$, the class of $`V-U`$ modulo $`mE(\mathbb Q)`$ picks exactly one soluble covering class. There are $`\#E(\mathbb Q)[m]`$ choices of $`Q`$ there and a unique $`P`$ for each. This multiplicity divided by $`h_m`$ gives (17) by the Selmer exact sequence. This argument proves convergence as well.

For the trivial degree-two covering alone, the exponent is $`-\pi z (H(P)+H(Q))`$ by the parallelogram law. Its sum is $`\Theta_E(z)^2`$. Counting directly on its split projective directions requires weight two for each ordinary direction in each column and weight one for a rational branch, including infinity. We keep the diagonal pairs by the tangent convention. In particular in rank zero with only rational two-torsion this still gives $`d_E^2`$. Omitting the diagonals before taking a limit would lose a positive contribution in rank zero.

## 6. The comparison

Poisson summation on the full-height lattice of covolume $`\sqrt{R_E}`$ gives
```math
\begin{aligned}
   \mathcal R_m(z)&=\frac{d_E^2 z^{-r}}{R_E\#\mathcal X[m]}
                   (1+O_E(e^{-c_1 m/z})),\\
   \mathcal H(z)\mathcal R_m(z)&=
          \frac{C_E d_E^2}{\Omega_E c R_E\#\mathcal X[m]}\,
             z^{b-r}(1+O_E(z))
                  \qquad(0<z\le1,\quad z\downarrow0) .
 \end{aligned}                                                       \tag{18}
```
Here $`c_1>0`$. In rank zero the first equality is exact without error. The bounds are uniform in $`m`$. Consequently, at $`m=n!`$ and $`z=1/(n h_m)`$, convergence of the product to one is equivalent to rank equality, finiteness of $`\mathcal X`$, and the strong leading formula together. If $`r>b`$ then $`z^{-1}/\#\mathcal X[m]\ge n`$, whereas if $`r<b`$ the product tends to zero. With equal ranks use that $`\mathcal X[n!]`$ exhaust $`\mathcal X`$ by restriction and corestriction.

The scale $`z/m`$ in (17) removes the elementary lattice factor $`m^r`$. The same local height is used on both sides of (18). The analytic factor comes from a singular Mellin limit after independently averaging the local shifts. The arithmetic factor comes from a Gaussian limit on coherent global classes. Neither the local equality (15) nor the common height identity proves that their product tends to one.

## 7. Finite checks

The companion [`incidence-character-pencil-energy-check.py`](../checks/incidence-character-pencil-energy-check.py) integrates over all reduction disks through depth four for $`F=xy(x-10y)(x-17y)`$ at $`3,11,13`$. The branch disks are continued using the simple-root parameter. The program checks 46,838 directional potentials with a representative at each branch and sums the energy including the infinite tail. The resulting minimum energies are $`3/4,11/80,13/96`$, respectively. It verifies the local moment identity at four arguments per prime, then checks the finite group version of the class averaging and ordered-pair multiplicities on 78,768 triples. The finite group checks cover both even and odd levels and include points fixed by negation. These tests use exact arithmetic and do not test the global comparison in (18).
