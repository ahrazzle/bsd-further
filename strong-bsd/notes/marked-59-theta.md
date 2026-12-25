# A common ordinary determinant series and a limit of algebraic period areas

Use $`N=19040`$, $`d=59`$, $`\chi=(\frac{-d}{\cdot})`$, $`E:y^2=x(x-10)(x-17)`$. All the periods here are at fixed modular levels $`X_0(dN)`$ and $`X=X_0(N)`$. Keep
```math
X_0(dN)\xrightarrow{\pi}X\xrightarrow{\phi}E,\quad
  \Phi=\phi\pi,\qquad
  \eta_s=\operatorname{Im}(A_tB_t\,dz),\quad t=(s-1)/2
```
from [`marked-59-closed.md`](marked-59-closed.md), the corrected divisors, translated paths and Green function of [`marked-59-green.md`](marked-59-green.md), and the geodesic differentials $`\omega_n(s)`$ of [`marked-59-orbits.md`](marked-59-orbits.md). In particular $`\mathrm d`$ denotes exterior differentiation and $`d`$ without a differential sign is 59.

The angular recursion changes the result on relative paths. With kernel $`\mathrm d\theta`$ the sum of central values on these paths was termwise zero. With kernel $`\sin^2\theta\,\mathrm d\theta`$ the **same ordinary positive-determinant series** now gives the real height entries on relative paths and the analytic coefficient on the absolute cycle, with logarithmic weights in the latter case. The relative calculation also gives a representation by finite sums of algebraic multiples of elliptic period areas at each division level.

The cusp analysis and the ordinary absolute-cycle calculation use the inputs of the three notes just cited. The sharp cutoff on relative paths uses additional standard spectral and automorphic inputs listed in §5. The theta formula and its division limit in §§1–3, and the smooth summation of §4, are independent of those extra inputs.

## 1. Statement

Write $`P_1=(1,12), P_2=(8,12)`$, $`H_{ij}=H(P_i,P_j)`$ for the full canonical abscissa height pairing, and $`R_E=\det(H_{ij})`$. Use the translated chains
```math
D_j=\sum_T n_{j,T}[T],\qquad
    \Gamma_{ij}=\sum_T n_{j,T}(\gamma_i-T),\qquad
       \gamma_i:O\longrightarrow P_i
```
of [`marked-59-green.md`](marked-59-green.md) (2)–(3), with $`\gamma_i`$ piecewise straight in logarithm coordinates and each translated path avoiding the origin. Write $`\gamma^+`$ for the positive connected real cycle, $`\Omega_E`$ for the full real period, and $`\phi^*\omega=2\pi i c_\phi f(z)\,dz`$. Use full homological or path transfer, denoted by $`{}^!`$, without averaging. The geodesic series is
```math
\mathcal W=\sum_{n\ge1}\frac{\omega_n(3)}{dn},
            \qquad
        \omega_n(3)=\omega(T_n\Delta_\chi,3),\quad
        \Delta_\chi=\sum_{a\bmod d}\chi(a)\{\infty,a/d\}.
```
Thus the individual kernels are the angle derivatives of $`\theta/2-\sin(2\theta)/4`$, summed over the oriented geodesics including all their level translates. In what follows the sum over $`n`$ is taken in increasing order.

**The two evaluations.** For every even integer $`m\ge2`$, define
```math
B_{ij}(m)=
          \sum_{n\ge1}\frac1{dn}
                       \int_{\phi^![m]^!\Gamma_{ij}}\omega_n(3).
```
Then for some $`\alpha>0`$,
```math
\boxed{\begin{aligned}
      B_{ij}(m)&=A H_{ij}+O(m^{-\alpha}),\qquad
                          A=\frac{5184\pi}{35105},\\
      \sum_{n\ge1}\frac{\log^2 n}{dn}
                   \int_{\phi^!\gamma^+}\omega_n(3)
                &=-\frac{16\pi c_\phi}{d}L''(E,1).
 \end{aligned}}                                                        \tag{1}
```
One may choose $`0<\alpha<1`$ smaller than the reciprocal of every local degree of $`\Phi`$. Both conclusions still hold as limits with the common cutoff $`n\le m^{96}`$, with the same error in the first line.

The absolute identity follows at once from (4) of [`marked-59-orbits.md`](marked-59-orbits.md). The integral is $`b(3)I(T_n\Delta_\chi,\phi^!\gamma^+)=-16\pi c_\phi a_n(f)`$, since $`b(3)=\pi/2`$. The ordinary convergence and the bound $`O_\epsilon(X^{-1/6+\epsilon})`$ for the tail beyond $`X`$ follow from [`marked-59-closed.md`](marked-59-closed.md) (3). The remaining work concerns the relative identity. The underlying sharp estimate, proved in §§4–6, is
```math
\left\|\mathcal W-\sum_{n\le X}\frac{\omega_n(3)}{dn}\right\|_{C^k}
                                \ll_{k} (1+y)^{b_k} X^{-1/24}         \tag{2}
```
on fixed coordinate patches and in cusp strips at height $`y`$, using the hyperbolic norm and derivatives. The exponents $`b_k`$ are finite. A smooth version already suffices if one wants a summation prescription with no spectral assumptions.

## 2. The raised angular kernel

For real $`s`$ set
```math
Y_s=\pi_*\big(y\operatorname{Re}(\overline{A_t} B_t)\big),
                     \qquad t=(s-1)/2 .
```
We use the real-analytic families near one, or their complexifications by the conjugated-parameter convention. This is a scalar trace on $`X`$. In the notation of (1) and (3) of [`marked-59-orbits.md`](marked-59-orbits.md) we have, first for $`s>2`$,
```math
\begin{aligned}
       \mathcal W(s)
            &=d^{-s}\sum_{n\ge1}n^{-s}\omega_n(s+2)\\
            &=\frac{(\Delta_1+s(s-1))\xi_s}{s^2-1}
              =\frac{s\pi_*\eta_s-\mathrm dY_s}{s+1}.             \tag{3}
 \end{aligned}
```
In fact $`\Delta_1`$ is the nonnegative Hodge Laplacian in the hyperbolic metric, and the first equality of the second line is the angular recursion (5) there. The parallel term $`\mathrm d E_N(z,s)`$ is killed by the numerator. For the other term the codifferential of $`\operatorname{Im}(G\,dz)`$ is $`-2y^2\operatorname{Im}(\partial_{\bar z}G)`$. The equation $`2iy\partial_{\bar z} A_t=-t\overline{A_t}`$ and its counterpart for $`B_t`$ give
```math
\mathrm d^*\pi_*\eta_s=-(s-1)Y_s .
```
Since the form is closed this proves (3). Computations on compact sets may use the absolutely convergent row expansion with fixed spatial derivatives for $`s>2`$.

The last expression in (3) is regular at $`s=1`$. We denote $`Y_s|_{s=1}`$ by $`Y_1`$, with the index always referring to $`s`$. In particular this uses the two undifferentiated theta series. The pointwise cancellation in [`marked-59-closed.md`](marked-59-closed.md) (12) gives
```math
\boxed{\displaystyle
              \phi_*\mathcal W(1)=-\tfrac12\,\mathrm d Z,\qquad
                    Z=\phi_*Y_1 .}                                  \tag{4}
```
This is an identity on the open set away from cusp images and branch values. The scalar trace provides the local primitives at the branch values.

At a cusp $`\mathfrak a`$ of $`X_0(dN)`$ use the notation $`c_{\mathfrak a}(s),\varepsilon_{\mathfrak a},w_{\mathfrak a},e_{\mathfrak a}`$ of [`marked-59-green.md`](marked-59-green.md) §2 for its constant contribution, sign, width and local degree of $`\Phi`$. At $`s=1`$ the product constant in the differential $`\eta_1`$ contributes $`c_{\mathfrak a}(1)dy`$. The constant in $`y\operatorname{Re}(\overline{A_0} B_0)`$ is instead $`\varepsilon_{\mathfrak a} c_{\mathfrak a}(1)y`$. Indeed both original constants are real in the positive case and purely imaginary in the negative case. All nonconstant terms give exponential decay times powers of $`y`$.

Suppose the cusp lies over $`R\in E[2]`$. For $`w`$ the local elliptic logarithm at $`R`$ and $`L=\log(1/|w|)`$, summing $`y`$ over the local inverse branches gives
```math
\frac{w_{\mathfrak a}}{2\pi}L+\text{constant}
                                         +O(|w|^\alpha).
```
The factor $`e_{\mathfrak a}`$ cancels because each inverse branch gives $`L/e_{\mathfrak a}`$ in its exponential parameter. The bounds for up to three derivatives of the remainder cost the corresponding inverse powers of $`|w|`$, by the local expansions in [`marked-59-green.md`](marked-59-green.md). For the undifferentiated theta series the nonconstant frequencies at a cusp have exponential rate at least $`2\pi/w_{\mathfrak a}`$, as checked there. Hence the indicated choice of $`\alpha`$ suffices. At a noncuspidal branch value one has only the local constant and the same remainder bounds.

In each cusp fiber the sum of $`w_{\mathfrak a} c_{\mathfrak a}(1)/(2\pi)`$ is zero by the pointwise cancellation of differentials. After inserting $`\varepsilon_{\mathfrak a}`$, only twice the positive-sign contribution remains. That contribution before doubling occurs solely at infinity, above $`O`$, with value $`A/2`$ by (9) and §4 of [`marked-59-green.md`](marked-59-green.md). This gives
```math
Z(w)=A\log(1/|w|)+O(1)\quad\text{at }O,
```
and no other logarithms, including no log-log terms. More precisely, if $`G`$ is the mean-zero elliptic Green function of the same note and $`\bar Z`$ denotes the scalar mean, then $`Z-A G-\bar Z`$ is continuous, has zero mean and has the indicated derivative estimates after subtraction of its values at the finite exceptional set.

For $`V_m(Z;B)=\sum_{[m]U=B}Z(U)`$ this implies
```math
V_m(Z;B)=m^2\bar Z+A G(B)+O(m^{-\alpha})        \tag{5}
```
uniformly for $`B\ne O`$. Indeed the Green distribution law
$`\sum_{[m]U=B}G(U)=G(B)`$ follows from the Laplacian and zero mean. The continuous remainder has Fourier coefficients $`O((1+|n|)^{-2-\alpha})`$ by the annular integration by parts in [`marked-59-closed.md`](marked-59-closed.md) §8. Full transfer on the two-dimensional torus keeps only the frequencies divisible by $`m`$ and multiplies by $`m^2`$, giving the error. Formula (4) therefore gives
```math
\int_{\phi^![m]^!\Gamma_{ij}}\mathcal W(1)
         =-\tfrac12\sum_T n_{j,T}
                   \big(V_m(Z;P_i-T)-V_m(Z;-T)\big)
         =A H_{ij}+O(m^{-\alpha}).                                 \tag{6}
```
This uses the fully corrected value $`-2H_{ij}`$ for the signed Green sum in [`marked-59-green.md`](marked-59-green.md) (18). It is important here to include the principal functions in $`D_j`$. The endpoint differences cancel the zero-frequency term of (5).

## 3. An arithmetic interpretation of each finite division trace

At every algebraic point $`B\ne O`$ away from cusp images the scalar in (5) is built from ordinary elliptic curves over algebraic numbers. For the trace in (6) only points above $`P_i-T`$ and $`-T`$ with $`T\in\operatorname{supp} D_j`$ are used. These endpoints are nonzero algebraic points. For even $`m`$ the division fibers avoid all cusp images because those are in $`E[2]`$.

For each point $`x`$ of $`X_0(dN)`$ in such a fiber of $`[m]\Phi`$, choose its elliptic curve $`C_x`$ and a nonzero invariant differential over $`\overline{\mathbb Q}`$. Write its oriented period lattice as $`\Omega(\mathbb Z+\tau\mathbb Z)`$ with $`\operatorname{Im}\tau>0`$, in a basis compatible with the cyclic marking. Let
```math
\theta_1=A_0/(2\pi/\sqrt d),\qquad
      \theta_2=B_0/(2\pi/\sqrt d),\qquad
      a_i(x)=\frac{2\pi i}{\Omega}\theta_i(\tau).
```
Both $`a_i(x)`$ are algebraic. Indeed the two weight-one forms have rational Fourier expansions by [`marked-59.md`](marked-59.md) and the dilation formula for $`B_0`$. Their twelfth powers divided by the usual normalized modular discriminant $`\Delta`$ are modular functions defined over $`\overline{\mathbb Q}`$ by the rational structure or the $`q`$-expansion principle. The value of $`(2\pi/\Omega)^{12}\Delta(\tau)`$ is algebraic by the Weierstrass discriminant formula for $`C_x`$ with its chosen differential. This proves the assertion also when either theta value is zero. These arguments use the ordinary algebraic modular-curve interpretation at a noncuspidal algebraic point, with a finite level extension if necessary.

Consequently the contribution of $`x`$ to $`V_m(Z;B)`$ is
```math
\frac{\mathcal V(C_x)}{d}
                         \operatorname{Re}\big(\overline{a_1(x)}a_2(x)\big),
                       \qquad \mathcal V(C_x)=|\Omega|^2\operatorname{Im}\tau .
                                                                        \tag{7}
```
Use multiplicity the local degree on a branched fiber. The product in (7) is independent of changing the compatible basis or the algebraic differential. In particular each entry of (6) is a finite real algebraic linear combination of complex period areas of elliptic curves at algebraic points. Formula (6) gives convergence to a canonical height matrix after division by the single, explicit constant $`A`$. It does not assert algebraicity of any of those period areas.

## 4. Smooth determinant sums from the periodic row weights

Here and below $`X`$ used as a positive real number is a cutoff. We prove first that any smooth dyadic partition in $`n`$ sums (3) to the displayed continuation at $`s=1`$. The angular power in that equation is crucial.

Let $`W`$ be supported on $`[1/2,2]`$ with
```math
|W^{(j)}|\ll_j X^{\delta j},\qquad 0\le\delta<1/2.
```
Use fixed coordinate strips with $`y`$ bounded below, $`|x|`$ bounded, including the high parts of the cusps after integral change of coordinates. Consider
```math
\sum_{n\ge1} W(n/X)(dn)^{-s}\omega_n(s+2).
```
For $`s`$ in a compact set with $`\sigma=\operatorname{Re}s>1/2`$, any sufficiently small $`\epsilon>0`$, and every fixed number $`k`$ of hyperbolic derivatives, the bound is
```math
\ll (1+y)^{b_k}
          \left(X^{3-(2-2\delta-2\epsilon)(1+\sigma)}\log(2X)
                                                          +X^{-2}\right).
                                                                        \tag{8}
```
The exponent of $`1+y`$ can depend on the other fixed choices.

Use the row expansion leading to (3) of [`marked-59-orbits.md`](marked-59-orbits.md). There are only finitely many trace translates. In each, the row weights remain a product of two periodic functions, one per integer row, each of mean zero on a full period square. This follows from the character in (1) of [`marked-59-green.md`](marked-59-green.md) and the coprimality of $`d,N`$. The change of coordinates acts invertibly modulo their common period $`dN`$. Signs may be handled by taking both simultaneous signs with weight $`1/2`$ and restricting to positive determinant, without breaking the full integer sums. The cutoff vanishes near determinant zero.

Let the row vectors have Euclidean lengths in smooth dyadic blocks of sizes $`U,V\ge1`$, with $`U\ge V`$ after interchanging their roles if necessary. Write $`u=az+b,\ v=cz+e,\ D=ae-bc`$ and $`D=dn\asymp X`$. Then $`UV\gg X`$. On these strips $`|u|\gg U, |v|\gg V`$. Apart from the periodic weight the kernel is
```math
D^{-s}\sin^{s+1}\theta\,\mathrm d\theta,\qquad
        \sin\theta=Dy/(|u||v|),\qquad
        \mathrm d\theta=D\operatorname{Im}(dz/(uv)).
```
It and its fixed spatial derivatives are bounded in hyperbolic norm by a polynomial in $`1+y`$ times
```math
X^2(UV)^{-2-\sigma}.
```
Each Euclidean derivative in a coordinate of the longer row, including the derivatives of the cutoff and block weights, costs at most a further polynomial in $`1+y`$ times $`X^\delta V/X`$, by the linear determinant formula and $`1/U\ll V/X`$.

If $`UV\le X^{2-2\delta-2\epsilon}`$, then $`V\le X^{1-\delta-\epsilon}`$. Expand the longer-row periodic function in finite additive characters. Every frequency has at least one nonzero coordinate modulo the period. Summation by parts arbitrarily often in that coordinate gives a gain $`X^{-j\epsilon}`$ for $`j`$ differences, with fixed constants from the nonzero frequency and from the spatial height bounds. Indeed shifting the summation variable multiplies the character by a fixed nonidentity root of unity, and finite differences of the smooth factor are bounded by the corresponding derivatives. The trivial count $`O(U^2V^2)`$ and sufficiently many differences give the $`X^{-2}`$ bound on these blocks.

For the other blocks count pairs directly. For a fixed shorter row with content $`g`$, there are $`O(X/g)`$ possible positive determinants because $`g\mid D\ne0`$. At each such determinant the longer rows lie on a line with step size comparable to $`V/g`$. Thus there are $`O(Ug/V)`$ choices, since $`U\ge V`$. Summing over shorter rows gives $`O(XUV)`$. The dyadic sum of $`X^3(UV)^{-1-\sigma}`$ for $`UV>X^{2-2\delta-2\epsilon}`$ proves (8).

With $`\delta=0`$, (8) makes the smooth partition sum holomorphic for $`\operatorname{Re}s>1/2`$, locally in smooth topology. For this assertion choose $`\epsilon`$ separately on each compact set. Agreement with (3) follows by continuation from $`s>2`$. At $`s=1`$ we may also take $`\delta=1/8,\ \epsilon=1/32`$, giving $`O((1+y)^{b_k}X^{-1/3})`$ after absorbing the logarithm. Consequently a cutoff equal to one below $`X-X^{7/8}`$, zero above $`X+X^{7/8}`$, with derivatives of order $`j`$ bounded by $`O_j(X^{-7j/8})`$, sums to $`\mathcal W(1)`$ up to that error. This follows by comparing with a fixed smooth cutoff at $`X`$ and using a dyadic partition on the remaining tail. No positivity or monotonicity is needed for the transition function.

## 5. Spectral inputs for removing the smoothing

We specify the extra inputs in the proof of the ordinary cutoff. They are the standard automorphic spectral decomposition at one fixed congruence level, the newform and oldform descriptions of Hecke action, the standard degree-two functional equations and the Kim–Sarnak bound. The exact uses are as follows.

* For square-integrable closed one-forms, the harmonic space consists of the holomorphic weight-two cusp forms and their conjugates in differential notation. The exact part is isometric, by the polar decomposition of the gradient, to the weight-zero scalar space orthogonal to constants. The isometry intertwines the Hecke correspondences since the scalar Laplacian and gradient commute with the correspondences. These facts also follow from §3 of [`marked-59-orbits.md`](marked-59-orbits.md).
* Use the ordinary spectral decomposition of that scalar space into Maass cusp forms and the Eisenstein integral. In trivial character the continuous representations at level $`N`$ are induced from pairs of opposite unitary twists of primitive characters $`\psi,\bar\psi`$ with conductor squared dividing $`N`$. Here only the trivial character and $`\chi_{-4}`$ occur. There is no nonconstant residual space. In each spectral representation the level-$`N`$ vectors have the usual degeneracy basis from their primitive level. For the continuous spectrum this is needed only almost everywhere.
* For the normalized good Hecke operators the primitive Dirichlet series are the unitary $`L(z,\Pi)`$ of these representations. In the continuous case this is $`L(z+i u,\psi)L(z-i u,\bar\psi)`$ with $`u`$ real. In the cuspidal cases these $`L`$-functions are entire. The continuous case has poles only for $`\psi=1`$, at $`1\pm i u`$ with multiplicities. Use their standard completed functional equations $`z\leftrightarrow 1-z`$ with contragredient, fixed finite conductor dividing $`N`$, and two real gamma factors $`\Gamma_{\mathbb R}(z+\mu_j)=\pi^{-(z+\mu_j)/2}\Gamma((z+\mu_j)/2)`$. The shifts for Maass forms are $`\epsilon_0\pm i u`$ with parity $`\epsilon_0=0,1`$, and those for holomorphic weight two are $`1/2,3/2`$. Use the standard polynomial growth in vertical strips away from poles. The normalized coefficient bound used is $`|\lambda_\Pi(n)|\le \tau(n)n^\vartheta`$, $`\vartheta=7/64`$, from Kim–Sarnak for Maass forms and the usual bounds for the other representations. The possible exceptional imaginary parameter is bounded by $`\vartheta`$. Harmless level-dependent constants in these bounds are allowed.

All uses of those inputs below are uniform in the spectral parameter with a polynomial cost in $`1+|u|`$. For the finite harmonic part put $`u=0`$ in such costs.

To identify the actual operator in our series, let $`\mathcal M_n`$ be the integral matrices of determinant $`n`$ with lower-left entry divisible by $`N`$ and upper-left entry prime to $`N`$, modulo simultaneous sign. Left representatives under $`\Gamma=\Gamma_0(N)/\{\pm1\}`$ are the upper triangular matrices in the definition of $`T_n`$ of [`marked-59-closed.md`](marked-59-closed.md). For instance one obtains this form by reducing the first column by its positive content, completing its primitive column in $`\Gamma_0(N)`$ and reducing the upper-right entry by a translation. Let $`T_n^\vee`$ be the adjoint of the sum of pullbacks by these left representatives. It is the sum of pullbacks by inverses of right representatives, by change of variables on the correspondence. Then
```math
\omega_n(3)=T_n^\vee\,\omega_1(3).                \tag{9}
```
Indeed $`\alpha_{B J,s}=(B^{-1})^*\alpha_{J,s}`$ for a positive determinant map $`B`$. The orbit of the sum over left representatives and the sum over right representatives of the original orbit both run through all $`B\in\mathcal M_n`$, with multiplicities. The fixed-$`n`$ sums converge absolutely on compact sets. This also verifies the convention at bad primes.

Write $`\mathcal A_n=n^{-1/2}T_n^\vee`$ on a spectral block. Its operator Dirichlet series is the product of the primitive $`L`$-function (or its dual) and a matrix polynomial in $`p^{-z}`$ for $`p\mid N`$, of bounded degree and norm of coefficients depending only on $`N`$. Here is the finite-level verification. For the forward action write $`U=p^{-1/2}T_p`$ at $`p\mid N`$ and $`j_0`$ for the exponent gap from the primitive level. On the local vectors $`v_j`$ obtained by determinant-normalized dilation by $`p^j`$ one has
```math
U v_j=\sqrt p\,v_{j-1}\quad(j\ge1),\qquad
   U v_0=\lambda_\Pi(p)v_0-
            \mathbf 1_{p\ {\rm unramified}}\,p^{-1/2}v_1 .
```
The first equality counts the $`p`$ translations and the second deletes the other branch of the good Hecke operator when passing to a level divisible by $`p`$. At a ramified primitive level the good extra branch is already absent. Thus $`U^{j_0}`$ followed by $`U^2-\lambda_\Pi(p)U+1`$ in the unramified case, or by $`U-\lambda_\Pi(p)`$ in the ramified case, is zero. The powers $`U^j`$ give the normalized bad-prime operators by the translation formula. Multiplying the matrix geometric series by the inverse primitive Euler factor therefore leaves a polynomial. The operator norm of $`U`$ is at most $`\sqrt p`$ by the two degree-$`p`$ projections and Cauchy–Schwarz, so the polynomial coefficients are bounded independently of any conditioning of the dilation basis. The adjoint follows by taking adjoints of coefficients. Multiplicativity and the good Hecke recurrence now prove the stated description, and in particular
```math
\|\mathcal A_n\|\ll_{N,\epsilon}
                                                n^{\vartheta+\epsilon}.
```

## 6. A sharp cutoff by two signed smoothings

Choose a smooth real function $`\rho`$ supported in $`(-1,1)`$ of integral one and moments of orders $`1,\ldots,6`$ zero. It exists by multiplying a positive interior bump by a polynomial of degree at most six and inverting its positive definite moment matrix. Set
```math
W_R(t)=\int_{(t-X)/R}^{\infty}\rho(v)\,dv,\qquad
                            h=X^{1/3},\qquad H=X^{7/8}.
```
For each spectral block we claim
```math
\left\|\sum_n n^{-1/2}\mathcal A_n
                      \big(\mathbf 1_{n\le X}-W_H(n)\big)\right\|
                   \ll (1+|u|)^b X^{-1/24}                         \tag{10}
```
with fixed finite $`b`$. We take $`X`$ large enough that $`H<X/2`$. Replacing the sharp cutoff by $`W_h`$ costs
```math
O_\epsilon(X^{1/3-1/2+\vartheta+\epsilon})
                            =O_\epsilon(X^{-11/192+\epsilon}),
```
which suffices. The remaining difference $`W_h-W_H`$ is smooth and supported away from zero. Its weighted Mellin transform is
```math
\begin{aligned}
      F(z)&=\int_0^\infty (W_h(t)-W_H(t))t^{z-3/2}\,dt\\
      &=\frac1{z-1/2}\int \rho(v)
           \big((X+hv)^{z-1/2}-(X+Hv)^{z-1/2}\big)\,dv .
 \end{aligned}                                                       \tag{11}
```
This is entire. By Mellin inversion integrate $`F(z)\sum_n\mathcal A_n n^{-z}`$ on $`\operatorname{Re}z=2`$, then move to $`-1/8`$. The vertical decay of (11) for fixed $`X`$ and polynomial strip bounds justify the move.

The only poles crossed are those just specified in the continuous case. For $`|u|\ge1/8`$ the two poles are separate and the residues of the Dirichlet series grow at most polynomially in $`1+|u|`$. By the six vanishing moments, Taylor expansion through degree six in $`R v/X`$ bounds (11) there by
```math
O\big((1+|u|)^b X^{1/2}(H/X)^7\big).
```
For $`|u|\le1/8`$ take both poles together by a circle of radius $`1/4`$ about 1. The same argument with $`X^{3/4}`$ instead of $`X^{1/2}`$ bounds the total by $`O(X^{-1/8})`$, including the double pole at zero spectral parameter.

On the new line the primitive functional equation supplies an absolutely convergent dual series at $`9/8-i\tau`$, $`z=-1/8+i\tau`$, since $`1/8>\vartheta`$. Its absolute sum is uniformly bounded, also after the finite matrix polynomial of §5. The gamma ratio is $`O((1+|\tau|+|u|)^b)`$, and for $`|\tau|\ge C(1+|u|)^2`$ has size $`O(|\tau|^{5/4})`$. For bounded $`|\tau|`$ up to this threshold the first bound with (11) suffices, giving $`O((1+|u|)^{b'}X^{-5/8})`$.

Above this threshold and below $`X^{11/16}`$, take dyadic intervals $`|\tau|\asymp T`$ of fixed sign. After expanding the absolutely convergent dual series and the finite polynomial, apply (11) one $`v`$ at a time. Apart from the gamma ratio, every oscillation from the conductor, the Dirichlet coefficients or the base $`X+Rv`$ is a linear phase in $`\tau`$. The phase of the gamma ratio has second derivative
```math
-2/\tau+O((1+|u|)^2/\tau^2)
```
by Stirling with differentiated remainder on these intervals. In detail each of the two real gamma factors contributes $`-1/\tau`$ from the difference of the dual and original phases. Choose the threshold constant large enough. The modulus of the gamma ratio has first derivative $`O(T^{1/4})`$ by the same expansion. After including $`1/(z-1/2)`$, the amplitude and its total variation on the interval are $`O(T^{1/4})`$ apart from $`X^{-5/8}`$ and the summable coefficients. The second derivative test for oscillatory integrals thus gives
```math
O\big(X^{-5/8} T^{3/4}\big).
```
The dyadic sum is $`O(X^{-7/64})`$. For $`|\tau|> X^{11/16}`$ still above the spectral threshold, integrate by parts in $`v`$ in (11). Each integration gains $`O(X/(|\tau|h))`$, at most $`O(X^{-1/48})`$ at the lower edge. For instance 48 integrations suffice for an absolute bound smaller than the preceding one. This proves (10).

The initial vector $`\omega_1(3)`$ is in the domain of every power of the Hodge Laplacian. This follows by the recurrence (5) of [`marked-59-orbits.md`](marked-59-orbits.md) and its cusp estimates at all higher angular powers. The Hecke operators commute with the Laplacian. Applying (10) in the spectral decomposition, with arbitrarily many powers of $`1+\Delta_1`$ on the initial vector to absorb $`1+|u|`$, gives the same $`O(X^{-1/24})`$ bound in every fixed $`L^2`$ Sobolev norm for the difference between the sharp sum and the $`W_H`$ sum. Here we used (9) and the factor $`1/d`$. Interior elliptic Sobolev estimates give the bound in $`C^k`$ on compact sets. In a cusp one may lift a fixed-radius hyperbolic ball to the upper half-plane. Its covering multiplicity on the quotient is $`O(1+y)`$ by the translations in that cusp, so the bound there loses only a fixed power of $`1+y`$. Combining with §4 proves (2) and $`\mathcal W=\mathcal W(1)`$. The same conclusion holds for fixed paths in the open surface by integration.

## 7. A common growing cutoff

We finish the verification that (2) is sufficient when the division levels grow. Keep the finitely many translated paths in §1 fixed and away from $`O`$. Their lifts under multiplication by even $`m`$ have distance at least $`c/m`$ from every two-torsion point of $`E`$, since multiplication by $`m`$ maps those points to $`O`$ and is $`m`$-Lipschitz. The cusp heights of the further lifts to $`X`$ are $`O(1+\log m)`$ by the local exponential parameter and finite local degree. The sum of their hyperbolic lengths on $`X`$ is $`O(m^2)`$. To check this last bound each of the $`m^2`$ first lifts is piecewise straight of total flat length $`O(1/m)`$ with a fixed number of pieces. Near a cusp the inverse hyperbolic length density is $`O(1/r)`$ for distance $`r`$ to its image, so the length per sheet is bounded. Near an interior branch of local degree $`e`$ the density is $`O(r^{1/e-1})`$. The integral along a straight segment of bounded length is uniformly bounded even if it crosses the branch value, by the one-dimensional power integral. Outside fixed disks the inverse densities are bounded. The estimates sum over only finitely many fixed sheets and local charts. A path through a branch value can also be reached by perturbation with the same bounds.

The sharp tail for (6) therefore costs at most $`O(m^2(1+\log m)^b X^{-1/24})`$. Taking $`X=m^{96}`$ gives $`O(m^{-2}(1+\log m)^b)`$, absorbed by $`O(m^{-\alpha})`$. This proves (1) with the common cutoff. At fixed determinant the angular sums over the modular group in this cutoff still use their convergent orbit definition.

Thus if $`B^{\rm cut}(m)`$ denotes the matrix on the first line of (1) cut off at $`m^{96}`$ and $`P^{\rm cut}(m)`$ the sum on the second line with that same cutoff, the remaining equality $`L''(E,1)/(2\Omega_E)=R_E`$ amounts to
```math
\lim_{\substack{m\to\infty\\2\mid m}}
        \left(\det B^{\rm cut}(m)
             +\frac{d A^2}{32\pi c_\phi\Omega_E}P^{\rm cut}(m)\right)=0 .
```
The relative calculation uses the nonharmonic part on the translated chains. The absolute cycle uses only the harmonic part. Ordinary convergence and the arithmetic interpretation (7) do not supply a relation equating these two different evaluations.
