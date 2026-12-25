# Two rational point terms in one sum over integral slopes

Use the notation of [the cone calculation](circle.md) and [the order coefficient calculation](circle-density.md), including the assumptions of analytic and rational rank two. Write
```math
A=\frac{2\Omega_E c}{C_E},\qquad
 I=-\frac{\pi d}{2\sqrt R},\qquad C=\frac8{\pi^2}I^2.
```
Here $`d=\#E(\mathbb Q)_{\rm tors}`$, $`c=\prod_p c_p(E)`$ and the regulator uses the full canonical $`x`$-height. A single rational sum has a range with slope $`A`$ and an intercept containing $`I`$, a further range with quadratic coefficient $`3AI/4`$ in a different logarithmic variable, and a range where the sum tends to zero. The proven ranges leave a gap, including the scale of the square root of the quartic discriminant.

## 1. Weights and the integral vectors

For every $`v=(a,b)\in\mathbb Z^2`$ use the **actual** discriminant
```math
\Delta(v)=b^2(a_1a+a_3b)^2+
                   4b(a^3+a_2a^2b+a_4ab^2+a_6b^3).
```
In particular $`\Delta(gv)=g^4\Delta(v)`$. Let $`c_m(v)`$ be (1) of the order coefficient calculation applied to this discriminant, with $`t=\infty`$ at zero. Each $`c_m`$ is periodic modulo $`m`$ and invariant under multiplication by units there. Indeed set
```math
B=b(a_1a+a_3b),\qquad D=b(a^3+a_2a^2b+a_4ab^2+a_6b^3).
```
The monic polynomial $`T^2+BT-D`$ has discriminant $`\Delta`$, and the number of roots modulo $`p^j`$ is $`c_{p^j}+c_{p^{j-1}}`$ for $`j\ge1`$. This proof works on imprimitive vectors and at two. In particular $`|c_m(v)|\le\sqrt m`$.

Use the even Schwartz function $`h`$ and the test $`J_Y(v)=2\sum_m c_m(v)h(m/Y)/Y`$ of that calculation, with $`h(0)=0,\ \widehat h(0)=1,\ \operatorname{supp}\widehat h\subset(-1,1)`$. Here and below a sum over $`m`$ starts at one. Choose a smooth $`w`$ compactly supported on positive radii with
```math
\int w(r)\,\frac{dr}r=1,\qquad
 \int w(r) r^{-1/2}dr=\int w(r)\,dr=0 .
```
Three distinct dilates of one positive bump suffice by the Vandermonde determinant.

Use a smooth weight $`\chi`$ of mean one on each component of $`E(\mathbb R)`$ that vanishes to high order at the branch points. More precisely identify the identity component by a group isomorphism $`u`$ with $`\mathbb R/\mathbb Z`$, and take a normalized constant times $`\sin^{2J}(2\pi u(2P))`$, with $`J`$ sufficiently large. This is a finite trigonometric polynomial on $`2P`$. For real $`v`$ with $`\Delta(v)>0`$, put
```math
F(v)=\sum_{y} \chi(P) w(\|(b^2,ab,b^2y,a^2)\|),
              \qquad P=(a/b,y)\in E(\mathbb R).
```
Extend by zero elsewhere. For $`x\ge0`$ also put
```math
G_x(v)=F(v)\Delta(v)^{-1/2}\widehat h(x/\Delta(v))\quad(\Delta>0),
```
again zero elsewhere. These functions have common compact support off the origin, with $`G_x=0`$ for large $`x`$. They have any **prescribed finite** number of bounded derivatives in $`v,x`$ by taking $`J`$ large enough. Indeed $`b^2 y=(-B\pm\sqrt\Delta)/2`$. On the compact annulus near a branch, the two points are smooth in the signed square root of a simple zero of the projective quartic. This includes infinity by the chart $`s=b/a,\ z=x(P)/y`$ of the local cone calculation. The factor $`\chi`$ vanishes to order at least $`2J`$ in the square root. Differentiating the last test loses at most one inverse power of $`\Delta`$ per derivative since $`x/\Delta`$ is bounded on its support.

Use $`H,Y>0`$ and set
```math
N=H^4/Y,\qquad K=N/H,\qquad
      S(H,Y)=\sum_{v\in\mathbb Z^2} F(v/H)J_Y(v).
```
The notation $`K`$ in this note denotes a scale. Both signs of each integral vector are included. For estimates with a specified power of decay we always choose $`J`$ large enough for that power.

## 2. Reflection and the first two terms

Put
```math
R_0(H)=\sum_{v\in\mathbb Z^2} F(v/H)\mathbf1_{\Delta(v)\ {\rm square}},
 \qquad \overline c_m=m^{-2}\sum_{v\bmod m}c_m(v).
```
Use the determinant pairing in Fourier transforms of functions of two variables, and define
```math
c_m^\vee(w)=\frac1m\sum_{v\bmod m} c_m(v)e^{2\pi i\det(v,w)/m}.
```
These coefficients are multiplicative in $`m`$ by unit invariance. By (3) of the order coefficient calculation applied to the actual discriminant, and Poisson summation on each congruence class,
```math
\begin{split}
 S(H,Y)
 &=R_0(H)+\frac2{H^2}\sum_m\sum_v c_m(v)G_{m/N}(v/H)\\
 &=R_0(H)+V(N)
      +2\sum_{w\in\mathbb Z^2\setminus\{0\}}\sum_m
           \frac{c_m^\vee(w)}m\,\widehat G_{m/N}(Hw/m),\\
 V(N)&=2\sum_m\overline c_m\,\widehat G_{m/N}(0).
\end{split}                                                         \tag{1}
```
Only $`m\ll N`$ occur in these two lines. The zero frequency uses $`c_m^\vee(0)=m\overline c_m`$.

Use the density $`f`$, the convolution powers $`\Phi_n`$, and their transform $`M(s)^n`$ from the first calculation. Thus $`\mu=M'(0)`$ and $`r`$ in the support of $`\Phi_n(r)`$ lies in $`[n/32,(32+1/32)n]`$. For a fixed real polynomial $`P`$ with $`P(0)=1`$, set $`\Psi_n=P(-\partial_r)\Phi_n`$. The choice of extra zeros will be specified for each use. For any fixed $`\alpha>0`$,
```math
\int \Psi_n(r) R_0(e^{\alpha r})\,dr
                        =I+O(n^{-1/6}).                           \tag{2}
```
This also holds uniformly on compact positive intervals of $`\alpha`$. To see this, grouping $`v`$ by primitive rays gives
```math
R_0(H)=2\sum_{P\in E(\mathbb Q)}\chi(P)\,
          K_2(2\log H-h_4(P)),\qquad
 K_2(t)=\sum_{j\ge1}w(j^2 e^{-t}).
```
Branch points have weight zero. The kernel has integral $`-1/2`$ and rapid decay as in §2 of the first calculation, now with transform $`\zeta(2s)\int w(v)v^{s-1}dv`$. The pole at $`s=1/2`$ is canceled.

The lattice count (7) of that calculation holds unchanged with weight $`\chi`$. Its constant mode gives the same main term. Each other mode on the free lattice of a torsion coset is a nontrivial character since a non-torsion rational point has irrational coordinate after doubling. In the proof by convolution with a thin disk bump, Poisson summation for that character shifts the dual lattice away from zero. It gives the same $`O((1+x)^{1/3})`$ bound for the smoothed nonconstant modes. The shell used for smoothing and the bounded change in height cost the same error by the unweighted lattice count. This proves the weighted count. The integral and variation bounds of §2 there still apply to $`\Psi_n`$ since a fixed number of derivatives can be placed on a fixed initial convolution power. Its integral is one and the variation is $`O(n^{-1/2})`$. The change of variable to $`4\alpha r`$ now proves (2).

For the other term set $`D_*(s)=\sum_m\overline c_m m^{-s}`$. At a prime put $`z=p^{-s}`$ and let $`G_p^{\rm sc}(z)`$ be the original scalar numerator from [the angular calculation](circle-real.md). Averaging over primitive vectors and vectors divisible by $`p`$ gives
```math
D_*(s)=\prod_p
     \frac{G_p^{\rm sc}(z)+p^{-1} z^2(1-z^2)}
                     {(1-z^2)(1-z^4)}
     =\frac{\zeta(2s)\zeta(4s)}{\zeta(1+4s)L(E,1+s)}H_*(s),
 \qquad H_*(0)=c .                                                \tag{3}
```
Indeed the local order series on $`pv`$ is $`1+p z^2+p^2 z^4 Z_v(z)`$, where $`Z_v`$ is the local series on $`v`$. Thus the local average $`D_{*,p}`$ satisfies
```math
D_{*,p}=(1-p^{-2})\int Z_\theta\,d\eta_p+
                  p^{-2}(1+p z^2)+z^4 D_{*,p}.
```
This gives the first formula including at bad primes. At good odd primes the numerator there is
$`1-a_p(p-1)z/p^2+(p-1)z^2/p^2-z^4/p`$.
Dividing by $`(1-z^4/p)L_p(E,1+s)^{-1}`$ gives a normally convergent product for $`\Re s\ge-1/32`$ by the Hasse bound. The fixed exceptional factors are holomorphic there by the angular bounds. At $`s=0`$ the extra numerator term vanishes. Thus the ratio at every prime is $`c_p(E)`$. In particular $`D_*(s)\sim c/(C_E s)`$.

Write $`\mathcal G(s)=\int_0^\infty \widehat G_x(0)x^{s-1}dx`$. It has a simple pole of residue
```math
\widehat G_0(0)=\int_{\mathbb R^2}
                     F(v)\Delta(v)^{-1/2}dv=\Omega_E.
```
Indeed in the two half-planes use $`a/b=x(P)`$ and
$`r=b^2\|(1,x(P),y,x(P)^2)\|`$. The measure on each sheet is
$`|\omega|\,dr/(2r)`$ on each half-plane, and $`\int_E\chi|\omega|=\Omega_E`$. The same substitution gives $`\int F=0`$ using $`\int w(r)dr=0`$. The transform $`\mathcal G`$ continues through $`\Re s=-1/32`$ after subtraction of the constant at zero.

Choose $`P`$ to cancel the poles away from zero of $`D_*`$ on $`-1/32\le\Re s\le9/16,\ |\Im s|\le13/16`$. It suffices to include $`1-2s,\ 1-4s`$ and factors for all noncentral zeros of the two denominator functions with multiplicities. Then
```math
\int \Psi_n(r)V(e^r)\,dr
     = A(\mu n+\kappa_P)+O(e^{-\delta n}),\qquad
 \kappa_P=\left.\frac{d}{ds}\frac{2s^2P(s)D_*(s)\mathcal G(s)}{A}
                                                     \right|_{s=0}. \tag{4}
```
Indeed the inversion integral has integrand $`2P(s)M(s)^nD_*(s)\mathcal G(s)`$ on $`\Re s=9/16`$. Use absolute convergence there and shift just the bounded segment as in §4 of the first calculation. The double pole gives (4).

## 3. The nonzero frequencies

For a primitive vector $`u\in\mathbb Z_p^2`$ and $`i\ge0`$, write
```math
W_i(z)=\sum_{k\ge0} c_{p^k}^\vee(p^i u)z^k.
```
Use $`A_i(z)`$ for the same series with constant term one but the sum defining the transform restricted to primitive vectors at all positive depths. Dependence on $`p,u`$ is implicit. Then at every prime
```math
W_i(z)=A_i(z)+\mathbf1_{i\ge1}p z^2+
                     \mathbf1_{i\ge3}p^4 z^4 W_{i-3}(z).           \tag{5}
```
Indeed the extra series on $`pv`$ is $`1+p z^2+p^2 z^4 Z_v`$ as in §2. The level-two indicator sums to $`p`$ for $`p\mid p^i u`$ and vanishes otherwise. In depth $`k\ge4`$ the sum on $`v\bmod p^{k-1}`$ has coefficient $`p^2 c_{p^{k-4}}(v)`$. Summing the last three digits requires $`i\ge3`$ and gives $`p^6`$, yielding the factor in (5) with the two transform normalizations.

At good odd primes put $`T_u(z)=(1-z^2)Z_u(z)`$ as in (5) of the order coefficient calculation. Then
```math
\begin{split}
 A_0(z)&=T_u(z)+a_p z/p,\\
 A_i(z)&=1-(p-1)a_p z/p-z^2+
               \mathbf1_{i\ge2}p^2z^2 A_{i-2}(z)\qquad (i\ge1).
 \end{split}                                                       \tag{6}
```
For $`k=1`$ the sum of $`c_p`$ over the lines is $`-a_p`$. Summing over unit multiples gives the two degree-one terms. For $`k\ge2`$ the primitive part of $`c_{p^k}-c_{p^{k-2}}`$ extended by zero has mean zero over the lifts of every projective class at depth $`k-1`$. Its normalized Fourier transform is itself. Indeed summing over unit multiples leaves $`p^k`$ times the coefficient on the line singled out by the dual vector if primitive, and zero for imprimitive dual vectors by the mean-zero property. The remaining part, $`c_{p^{k-2}}`$ restricted to primitive vectors, transforms for $`k\ge3`$ by the elementary inflation factor $`p^2\mathbf1_{i\ge2}`$ with $`i`$ lowered by two. At $`k=2`$ the primitive indicator contributes $`p^2\mathbf1_{i\ge2}-\mathbf1_{i\ge1}`$. This proves (6).

At any fixed exceptional prime $`A_i(z)`$ is holomorphic for $`|z|<p^{-1/2}`$, uniformly bounded by $`O_{p,\epsilon}(p^i)`$ on $`|z|\le p^{-1/2-\epsilon}`$. Indeed for $`k>i`$ the sum over unit multiples is zero outside the slope class of $`u`$ modulo $`p^{k-i-1}`$. By $`|c_{p^k}|\le p^{k/2}`$ its normalized transform is $`O_p(p^{i+k/2})`$. For $`k\le i`$ the trivial estimate $`p^{3k/2}`$ suffices. Formula (5) gives the same bound for $`W_i`$.

Let $`w=g u`$ with $`g>0`$ and $`u`$ primitive integral. If $`\Delta(u)\ne0`$ write $`\Delta(u)=D f_0^2`$ with $`D`$ fundamental or $`1`$, allowing either sign. Put
```math
\mathcal L_u(s)=
 \begin{cases}
  L(s,\chi_D),&\Delta(u)\ne0,\\
  \zeta(2s-1),&\Delta(u)=0 .
 \end{cases}
```
Then
```math
\sum_m c_m^\vee(w)m^{-s}=\mathcal L_u(s) B_w(s),\qquad
 B_w(s)=\prod_p W_{v_p(g)}(p^{-s})/\mathcal L_{u,p}(s),             \tag{7}
```
where $`B_w`$ is holomorphic for $`\Re s>1/2`$ and
```math
B_w(s)\ll_{\epsilon,E} g^{1+\epsilon}
                         (1+\|u\|)^\epsilon
                         \qquad(\Re s\ge1/2+\epsilon).
```
The identity starts in absolute convergence far to the right. At a good odd prime away from $`g f_0`$ in the nonbranch case the local quotient is
$`1-z^2+(a_p z/p)(1-\chi_D(p)z)`$, with summable deviation on the stated strip. At a branch direction the same assertion holds away from $`g`$ with $`1-p z^2`$ in place of $`1-\chi_D(p)z`$. At primes dividing $`f_0`$, (1) of the order coefficient calculation bounds $`Z_u`$ by $`O_\epsilon(1)`$ there. For primes dividing $`g`$ the two recurrences give $`O_\epsilon((i+1)^2p^i)`$, since $`p^2|z|^2\le p,\ p^4|z|^4\le p^2`$. The fixed exceptional estimates apply to every $`u`$. Multiplication and the elementary divisor bound prove the claim.

In particular the only possible pole on this half-plane is at one, over a rational point. Put
```math
\rho_u(g)=\prod_p (1-p^{-1})W_{v_p(g)}(1/p)
                  \qquad(\Delta(u)\ {\rm square}).
```
The residue is $`\rho_u(g)`$ at a positive square, half that at a branch point, and zero otherwise.

## 4. A second rational sum with a uniform error

For a unit real vector $`\nu`$ put
```math
\mathcal P_\nu(y)=\int_0^\infty
                      \widehat G_x(y\nu/x)\,\frac{dx}x\qquad (y>0).
```
For $`P\in E(\mathbb Q)`$ let $`u_P`$ be either primitive integral representative of its abscissa, including $`[1:0]`$ at infinity. Write $`h_P=\log\|u_P\|`$, $`\nu_P=u_P/\|u_P\|`$. Define
```math
{\cal R}(K)=2\sum_{P\in E(\mathbb Q)}\sum_{g\ge1}
          \rho_{u_P}(g)\,\mathcal P_{\nu_P}(g e^{h_P}/K).
```
Signs of the representative do not matter by evenness. This sum converges absolutely for any fixed $`K>0`$, by the bounds below and the decay of the real Fourier transform. For $`N\ge1`$,
```math
\boxed{\displaystyle
 S(H,H^4/N)=R_0(H)+V(N)+{\cal R}(N/H)+
 O_\epsilon\!\left(N^{-1/2+\epsilon}
                    (1+N/H)^{5/2+\epsilon}\right).}              \tag{8}
```
For the exponent $`5/2`$ we use the fourth moment over fundamental discriminants in §3 of [the continuation calculation](pencil-continuation.md). The weaker exponent $`3`$ follows from individual convexity alone.

For the proof let $`w=gu\ne0`$, $`y=\|w\|/K,\ \nu=w/\|w\|`$ and
```math
\mathcal M_{y,\nu}(z)=\int_0^\infty
            \widehat G_x(y\nu/x)\,x^{z}\frac{dx}x .
```
For fixed $`y>0`$ this integral is holomorphic throughout any prescribed bounded real strip when the required number of derivatives is used. In particular on $`\Re z=-1/2+\epsilon`$ it satisfies
```math
|\mathcal M_{y,\nu}(z)|\ll_{B,\epsilon}
       (1+|\Im z|)^{-B}(1+y^{-1/2})(1+y)^{-B} .                   \tag{9}
```
Use integration by parts in $`\log x`$. Each derivative costs a bounded number of derivatives of the compactly supported $`G_x`$, with factors polynomial in $`y/x`$ absorbed by real Fourier decay. Integrating over $`0<x\ll1`$ gives (9). All needed values of $`B`$ are finite.

The inner sum in (1) before multiplication by two is the inverse integral of
```math
N^{s-1}\mathcal M_{y,\nu}(s-1)\mathcal L_u(s) B_w(s).
```
Move from absolute convergence to $`\Re s=1/2+\epsilon`$, using (7), (9) and polynomial vertical bounds for the Dirichlet functions. The residues give $`{\cal R}(K)`$ exactly. In fact each nonbranch square slope contributes two signs and two rational points, and each branch slope has two signs, one point and the half residue.

For clarity the needed average bound from the continuation calculation is
```math
\sum_{u\ {\rm primitive},\,0<\|u\|\le T}
       |\mathcal L_u(1/2+\epsilon+i\tau)|
          \ll_\epsilon T^{5/2+\epsilon}(1+|\tau|)^B,\qquad T\ge1 .
```
We may enlarge the vertical exponent $`B`$ here. The quartic is separable. For nonzero values in a discriminant block $`|D|\asymp X`$, the multiplicity of $`D`$ is $`O_\epsilon(T^{2+\epsilon}/\sqrt X)`$ by the binary form representation bound proved there. Hölder's inequality with the fourth moment costs
$`T^{3/2+\epsilon}(T^2\sqrt X)^{1/4}`$, and $`X\ll T^4`$. The finite branch directions and the principal character have polynomial vertical bounds. This proves the displayed estimate with the usual decrease in the auxiliary $`\epsilon`$.

Thus over $`0<\|w\|\le T`$ the bound for the sum of absolute values of $`\mathcal L_u B_w`$ has the same exponent up to $`\epsilon`$, by
$`\sum_{g\le T}g^{1+\epsilon}(T/g)^{5/2+\epsilon}\ll T^{5/2+\epsilon}`$. Apply (9) on dyadic shells with a sufficiently large power. The loss $`y^{-1/2}`$ on the smaller shells is summable, and the larger shells decay. This proves (8) after decreasing the initial $`\epsilon`$. With individual convexity the corresponding sum over $`u`$ costs $`T^{3+\epsilon}`$, giving the alternative bound.

## 5. The series on a split ray

For every primitive rational $`u`$ with square $`\Delta(u)`$ consider
```math
D_u(s)=\sum_{g\ge1}\rho_u(g) g^{-s}.
```
Uniformly in these $`u`$,
```math
\boxed{\displaystyle
 D_u(s)=
 \frac{\zeta(s)\zeta(2s)\zeta(3s)}
      {\zeta(1+2s)\zeta(1+3s)L(E,1+s)}\,H_u(s),\qquad
 H_u(0)=c,\qquad D_u(0)=-\frac{3c}{4C_E}.}                        \tag{10}
```
The identity starts on $`\Re s>1`$, and $`H_u`$ is bounded and holomorphic on a fixed neighborhood of $`\Re s\ge0`$.

Indeed write $`x=p^{-s}`$, $`r_p=1/p`$ and use $`A_i,W_i`$ at $`z=1/p`$. At a good odd prime (2) of the order coefficient calculation gives $`A_0=1+r_p+a_p r_p^2`$. Put $`b=(1-r_p)L_p(E,1)^{-1}`$. By (6)
```math
\sum_{i\ge0} A_i x^i
  =\frac{A_0+b x/(1-x)}{1-x^2}.
```
Applying (5) gives
```math
\sum_{i\ge0}W_i x^i
   =\frac{1+r_p+a_p r_p^2-(a_p r_p+r_p^2)x-r_p x^3}
            {(1-x)(1-x^2)(1-x^3)}.                               \tag{11}
```
For the local factor of $`H_u`$ multiply the numerator by $`1-r_p`$ and divide by
$`(1-r_p x^2)(1-r_p x^3)L_p(E,1+s)^{-1}`$.
Expansion and the Hasse bound give a normally convergent product, for example on $`\Re s\ge-1/32`$. At $`x=1`$ the ratio is one. At the unshifted argument the local factor in $`D_u`$ is $`(1-r_p)\sum_i W_i x^i`$, without factoring out $`W_0`$ at the exceptional primes.

Here is the check at all exceptional places. For $`i\ge2`$ the differences of the primitive transforms satisfy
```math
A_i(1/p)-A_{i-2}(1/p)
       =(1-p^{-1})c_p(E)L_p(E,1)^{-1}+O_p(p^{-i/2}).             \tag{12}
```
Indeed at $`1/p`$ each normalized transform term in $`A_i`$ is the integral over primitive $`v\in\mathbb Z_p^2`$ of $`c_{p^k}(v)`$ times the additive character for $`p^iu`$ at depth $`k`$. In the difference the levels 1 and 2 contribute their primitive integrals. The remaining terms use $`c_{p^k}-c_{p^{k-2}}`$ with the same character. For $`k\le i`$ the character is one. For $`k>i`$ replacing it by one costs $`O_p(p^{-i/2})`$ in total by the angular numerator bounds of §3 of the angular calculation. Equivalently (1) of the order coefficient calculation gives the bound using $`\Pr(t\ge j)\ll_p p^{-2j}`$. After replacement, the sum telescopes to $`G_p^{\rm sc}(1)`$, proving (12).

Consequently $`(1-x)(1-x^2)\sum A_i x^i`$ is holomorphic on $`|x|<\sqrt p`$ and has value $`(1-p^{-1})c_p(E)L_p(E,1)^{-1}`$ at one, uniformly bounded on smaller closed disks independently of $`u`$. In (5) the additional term $`r_p x/(1-x)`$ before dividing by $`1-x^3`$ contributes zero after that numerator operation at one. This gives $`c_p(E)`$ for the local factor of $`H_u(0)`$, proving the second assertion in (10). The same formulas give $`|\rho_u(g)|\ll_\epsilon g^\epsilon`$ uniformly by (11), (12) and the divisor bound, with the constant factors $`(1-r_p)A_0=1+O(p^{-3/2})`$ at good primes. Finally $`\zeta(0)^3=-1/8`$, and the two inverse zeta poles at $`1+2s,1+3s`$ cancel the double zero of $`L(E,1+s)`$. This proves (10).

## 6. The real transform and the second point count

Let $`\mathcal P_\nu^*(s)`$ denote the Mellin transform of $`\mathcal P_\nu`$. For $`0<\Re s\le2`$,
```math
\mathcal P_\nu^*(s)=
        \int_0^\infty\int_0^\infty
          x^{s-1}r^{s-1}\widehat G_x(r\nu)\,dr\,dx .
```
Uniformly in $`\nu`$,
```math
\mathcal P_\nu^*(s)=\frac{\Omega_E}{s^2}+O(1/|s|)
                      \quad(s\to0),\qquad
                     \mathcal P_\nu^*(1)=0 .                       \tag{13}
```
For the continuation past zero subtract the value at $`x=0`$ and the value at $`r=0`$ separately near the two boundaries. The product corner is $`\widehat G_0(0)=\Omega_E`$. The remaining integrals give at most simple poles since the first derivatives and the mixed derivative are bounded, with real Fourier decay at infinity. The vanishing at one follows from $`\int_0^\infty G_x(v)\,dx=0`$ by $`h(0)=0`$. Away from zero in positive real strips the transform has any required fixed polynomial vertical decay by integration by parts. In particular the pole of $`\zeta(s)`$ at one in (10) is canceled. This vanishing is important for starting the bounded contour at $`9/16`$.

Fix $`0<\theta<1/5`$. In addition to the zeros used in (4), choose $`P`$ so $`P(\theta s)`$ cancels the poles at $`1/2,1/3`$ and the noncentral denominator zeros with full multiplicities in (10) on
$`0\le\Re s\le9/16,\ |\Im s|\le13/(16\theta)`$. This finite prescription can require more spectral information than the original calculation. For $`K=e^{\theta r}`$,
```math
\int \Psi_n(r){\cal R}(e^{\theta r})\,dr
            =\frac34 AI\,\theta^2\mu^2 n^2+O(n^{4/3}).             \tag{14}
```

Here are details. For a fixed point $`P_0`$, write $`u=u_{P_0},\ \nu=\nu_{P_0},\ l=h_{P_0}`$. Before the outer factor two in $`{\cal R}`$, the averaged contribution is the inverse vertical integral on $`9/16`$ of
```math
e^{-ls}P(\theta s)M(\theta s)^n D_u(s)\mathcal P_\nu^*(s).
```
First invert the ray sum to the right of one, then move to $`9/16`$ **before** inserting the smoothing by using (13), the vertical decay and absolute convergence of the denominator factors there. The shift has no poles by (13). Now smooth and move the bounded segment to $`1/n`$. The original tails and the two horizontal sides are exponentially small uniformly in $`P_0`$, by the bound on $`M`$ and (10). On the new segment the factor $`P(\theta s)D_u(s)\mathcal P_\nu^*(s)`$ has expansion
```math
-\frac{3c\Omega_E}{4 C_E s^2}+\frac{b_{u,\nu}}s+O(1),
 \qquad |b_{u,\nu}|\ll1.
```
The uniform bounded remainder contributes $`O(n^{-1/2})`$, and the simple pole $`O(1)`$ by the survival integral of §5 of the angular calculation. Extending the double-pole integral to the whole line costs exponentially little. Thus the point contributes
```math
-\frac{3c\Omega_E}{4C_E}\,\mathbb E[(\theta T_n-l)_+]+O(1),
```
where $`T_n`$ is a sum of $`n`$ independent variables of density $`f`$.

It suffices to sum over $`l\le(33\theta+1)n`$. For the remaining points use real Fourier decay, $`\rho_u(g)\ll_\epsilon g^\epsilon`$ and the support of $`\Psi_n`$ to get an exponentially small tail. The bound $`\|\Psi_n\|_1\ll1`$ follows by placing the derivatives on a fixed initial convolution power. We have $`h_P=H_{\rm can}(P)+O_E(1)`$ for the full canonical height, so the disk count of the first calculation gives
```math
\#\{P:h_P\le L\}=\frac{\pi d}{\sqrt R}L+O_E((1+L)^{1/3}).
```
Integrate this and use $`\mathbb E[T_n^2]=\mu^2n^2+O(n)`$. The $`O(1)`$ errors per point cost $`O(n)`$. Restoring the factor two gives (14).

## 7. Ranges and what remains open

Set $`H=e^{\lambda r/4}`$, $`Y=e^{(\lambda-1)r}`$, so $`N=e^r`$ and $`K=e^{(1-\lambda/4)r}`$. For fixed $`\lambda`$ use the polynomial of (4), with the additional zeros of §6 if $`16/5<\lambda<4`$. Then
```math
\begin{aligned}
 \int \Psi_n(r) S(H,Y)\,dr
   &= A(\mu n+\kappa_P)+ I + O(n^{-1/6})
                                        &&(\lambda>4),\\
   &= A(\mu n+\kappa_P)+ I +{\cal R}(1)+O(n^{-1/6})
                                        &&(\lambda=4),\\
   &= \tfrac34 AI (1-\lambda/4)^2\mu^2 n^2 + O(n^{4/3})
                                        &&(16/5<\lambda<4),\\
   &= O(e^{-\delta n})                 &&(1<\lambda<4/3).
\end{aligned}                                                        \tag{15}
```
The first three lines follow from (2), (4), (8), (14), and the rapid decay of $`{\cal R}(K)`$ as $`K\downarrow0`$ to the needed fixed order. The third line alone uses the fourth moment, and then only to reach $`16/5`$ in place of $`10/3`$. In fact for any fixed $`K>0`$, choosing $`H=e^r/K,\ Y=H^4/e^r`$ gives the second line with $`{\cal R}(K)`$ in place of $`{\cal R}(1)`$. The bounded translation in $`\log H`$ has no effect on (2).

For the last line apply Poisson summation directly to $`F(v/H)c_m(v)`$. The zero frequency vanishes since $`\int F=0`$. For $`m\le H`$ the error is
$`O_B(H^2\sqrt m\,(m/H)^B)`$ by Fourier decay and $`|c_m|\le\sqrt m`$. For $`m>H`$ use $`O(H^2\sqrt m)`$. Averaging with $`2h(m/Y)/Y`$ gives $`O_B(H^2\sqrt Y\,(Y/H)^B)`$ for $`1\le Y\le H`$. Since $`Y/H=e^{(3\lambda/4-1)r}`$, a sufficiently large fixed $`B`$ proves the claim. Here as in the previous estimates the degree $`J`$ of the real cutoff is chosen after fixing the desired $`\lambda`$ or compact range of $`\lambda`$'s bounded away from the excluded endpoints.

The wide rectangle in §6 can be avoided by separating the two averages. For example, take independent real integrations in $`r,l`$ against $`\Psi_{jn}(r)\Psi_n(l)`$, with $`N=e^r,\ K=e^l,\ H=N/K,\ Y=H^4/N`$, and an integer $`j>5\cdot1025`$. The support gives $`\log N>(5+\delta')\log K`$ for a fixed $`\delta'>0`$. Formula (8) has exponentially small error. In (14) use just $`l`$ with $`\theta=1`$, since the proof of the ray average itself needs only a fixed positive $`\theta`$. The first term (2) is bounded uniformly after integrating in $`r`$ for each $`l`$, by its same proof with a translation, and (4) contributes $`O(n)`$. Thus the quadratic coefficient is $`\tfrac34 AI\mu^2`$, now using only the original bounded rectangle on the nonnegative side. For (4) the negative segment can be made arbitrarily short. In particular at conductor 389 the spectral certificate of the cone calculation for $`L`$, the nonvanishing on $`\Re s=1`$ of the Riemann zeta function away from its pole, and compactness suffice with $`P=(1-2s)(1-3s)(1-4s)`$.

The direct zero asymptotic cannot overlap the nonzero leading terms in (15), even if the strong leading coefficient formula holds. In particular extending one error bound through the entire gap would give a contradiction. The estimate in (8) loses control before $`Y=H^2`$, corresponding to $`\lambda=2`$, and the dual rational sum is itself of quadratic order in the newly reached range. These calculations isolate the product $`AI`$ as well as $`A,I`$. They do not prove $`8I^2/\pi^2=\#\mathrm{Ш}(E)\, A`$, nor rationality of that ratio.

The companion script [`circle-intercept.py`](../checks/circle-intercept.py) imports [`circle-density.py`](../checks/circle-density.py) from the same directory. On the curves of conductors 389 and 1088 it checks (5), the applicable good-prime formulas (6), and the scalar recurrences at levels through $`2^{12},3^7,5^5,7^4,17^2,389^2`$ on selected dual rays. It also checks (11) by formal coefficients through degree twelve. All these checks use exact arithmetic.
