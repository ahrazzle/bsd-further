# Reciprocity for the nonzero frequencies at the square-root scale

Keep the assumptions and notation of [the integral-slope calculation](circle-intercept.md). In particular $`A=2\Omega_E c/C_E,\ I=-\pi d/(2\sqrt R)`$. We give a reciprocal sum for the terms left after taking all the poles in that calculation. In an antisymmetric test at the square-root scale their quadratic coefficient is forced. A direct calculation also gives a nonzero asymptotic on the opposite side of the first transition.

## 1. An exact decomposition

Let $`U(v,t)`$ be even in $`v\in\mathbb R^2`$ and $`t\in\mathbb R`$, supported in a fixed compact annulus in $`v`$, vanishing on $`\Delta(v)\le0`$, with rapid decay in $`t`$. Use sufficiently many bounded weighted derivatives throughout. As in the preceding calculation, any needed finite degree of smoothness suffices. Write $`U_t(v)=U(v,t)`$. The hat on $`U_t`$ denotes the two-dimensional determinant Fourier transform. The hat on functions of the scalar argument alone uses the phase $`e^{-2\pi i x\xi}`$.

For $`N,H>0`$, put $`K=N/H`$ and
```math
\mathfrak S_U(H,N)=\frac2N\sum_{v\in\mathbb Z^2}\sum_{m\ge1}
                           c_m(v) U(v/H,m/N).
```
Poisson summation on the plane gives
```math
\frac{N}{H^2}\mathfrak S_U(H,N)
    = V_U(N)+\mathcal R_U(K)+\mathcal E_U(H,N),                    \tag{1}
```
with the following definitions. Use
```math
V_U(N)=2\sum_m\overline c_m\,\widehat U_{m/N}(0),\qquad
 \mathcal P_{U,\nu}(y)=\int_0^\infty\widehat U_t(y\nu/t)\frac{dt}t ,
```
and let $`\mathcal R_U`$ be the sum over rational points from §4 of the preceding calculation with this $`\mathcal P_{U,\nu}`$. For a nonzero integer vector $`w=g u`$ with $`g`$ positive and $`u`$ primitive, put $`\nu=w/\|w\|,\ y=\|w\|/K`$, and
```math
T_w=\sum_m \frac{c_m^\vee(w)}m\,\widehat U_{m/N}(Hw/m),\qquad
 r_w=\begin{cases}
     \rho_u(g),&\Delta(u)>0\ \text{a square},\\
     \rho_u(g)/2,&\Delta(u)=0,\\
     0,&\text{otherwise}.
       \end{cases}
```
Then
```math
\mathcal E_U(H,N)
        =2\sum_{w\ne0}\left(T_w-r_w\mathcal P_{U,\nu}(y)\right).
```
Signs and multiplicities in this decomposition are exactly those of (1) and (8) in the preceding calculation. Its proof of (8) gives
```math
\mathcal E_U(H,N)\ll_\epsilon N^{-1/2+\epsilon}
                              (1+K)^{5/2+\epsilon}\quad(N\ge1).    \tag{2}
```
Rapid decay of $`U`$ and its derivatives in $`t`$ handles the upper tail in place of compact support. The bound loses control at $`N=H^2`$.

## 2. Reciprocal lengths in the error

For fixed $`w`$, use the factorization (7) of the preceding calculation
```math
\sum_m c_m^\vee(w)m^{-s}=\mathcal L_u(s)B_w(s),\qquad
                    B_w(s)=\sum_{j\ge1}\beta_w(j)j^{-s}.
```
The series for $`B_w`$ converges absolutely on $`\Re s>1/2`$, with the same bound for its absolute series as the bound given there for $`B_w`$. Indeed the local estimates in that proof hold coefficientwise with absolute values, using the geometric majorant for $`Z_u`$ and absolute values in both recurrences. We need only the resulting bound at $`s=1`$.

For $`t>0`$ put
```math
\phi_w(t)=t^{-1}\widehat U_t(y\nu/t).
```
Extend by zero at zero. If $`\Delta(u)\ne0`$, write it as $`D f_0^2`$ with fundamental discriminant $`D`$ or $`D=1`$. Extend $`\phi_w`$ to the negative line with parity $`\epsilon_D`$, zero for positive $`D`$ and one for negative $`D`$. Then
```math
\boxed{\displaystyle
 T_w-r_w\mathcal P_{U,\nu}(y)
  =\frac{i^{\epsilon_D}}{\sqrt{|D|}}\sum_{j\ge1}\frac{\beta_w(j)}j
         \sum_{n\ge1}\chi_D(n)
             \widehat\phi_w\left(\frac{nN}{j|D|}\right).}          \tag{3}
```
Indeed before Poisson summation the expression for $`T_w`$ is
```math
\frac1N\sum_j\beta_w(j)\sum_{m\ge1}
                              \chi_D(m)\phi_w(jm/N).
```
Apply Poisson summation for the primitive quadratic character, using its Gauss sum $`i^{\epsilon_D}\sqrt{|D|}`$. The dual zero frequency occurs only for $`D=1`$. It gives $`B_w(1)\widehat\phi_w(0)/2=\rho_u(g)\mathcal P_{U,\nu}(y)`$, with no original zero term. This proves (3), including the odd character sign.

For $`\Delta(u)=0`$ use the even function $`\psi_w(t)=|t|\phi_w(t^2)`$ with value zero at zero. The formula becomes
```math
T_w-r_w\mathcal P_{U,\nu}(y)=
     \sum_{j\ge1}\frac{\beta_w(j)}j
       \sum_{n\ge1}\widehat\psi_w\left(n\sqrt{N/j}\right).          \tag{4}
```
Here the coefficients of $`\zeta(2s-1)`$ are $`m`$ on squares $`m^2`$. The sum before transforming is
$`\sum_j\beta_w(j)\sum_m m\phi_w(jm^2/N)/N`$, and
$`\widehat\psi_w(0)=\int_0^\infty\phi_w(t)dt=\mathcal P_{U,\nu}(y)`$, explaining the half residue.

In (3) and (4) sum first in $`n`$. The resulting groups are absolutely summable in $`j,w`$ at fixed $`H,N`$. To see this, the original sum for each $`j`$ and its subtracted zero term are bounded together in absolute value by
```math
\frac{|\beta_w(j)|}{j}\,O_{H,N,B}((1+\|w\|)^{-B})
```
for sufficiently many fixed derivatives. Indeed $`\phi_w,\psi_w`$ have an integrable decreasing majorant of this size before the coefficient is inserted, by real Fourier decay at $`y/t`$ for small $`t`$, and rapid decay in $`t`$ for large $`t`$. Use the Riemann sum bound for this majorant, with mesh $`j/N`$ or $`\sqrt{j/N}`$ respectively. Now use absolute convergence at one. Absolute summability after arbitrary rearrangement of the three indices is not asserted.

## 3. The midpoint identity

For a fixed real $`v`$ with $`\Delta(v)>0`$ use the scalar transform
```math
(\mathscr T U)(v,t)=\frac1{\sqrt{\Delta(v)}}
      \widehat{U(v,\cdot)}\left(\frac{t}{\Delta(v)}\right).
```
Extend by zero elsewhere. Require both tests to have the regularity stated above. This is an involution on even functions. At $`N=H^2`$, the reflection (3) of [the order coefficient calculation](circle-density.md) on each $`v`$ gives
```math
\mathfrak S_U(H,H^2)-\mathfrak S_{\mathscr T U}(H,H^2)
      =\sum_{\Delta(v)\ {\rm positive\ square}} L_U(v/H),
 \quad
 L_U(z)=\int_\mathbb R U(z,t)\,dt-\sqrt{\Delta(z)}U(z,0).           \tag{5}
```
Here $`v`$ in the sum runs over integral vectors of both signs. Indeed
$`\sqrt{\Delta(v)}=H^2\sqrt{\Delta(v/H)}`$. Substitution in (1) gives an exact reciprocity law for the difference of the two non-polar terms (3)–(4).

In particular put
```math
h^-=(h-\widehat h)/2,\qquad
 U^-(v,t)=\frac{F(v)}{\sqrt{\Delta(v)}}
                   h^-(t/\sqrt{\Delta(v)})\quad(\Delta>0).
```
The functions $`F,h`$ are those of the preceding calculation. Here $`\widehat h^-=-h^-`$, $`h^-(0)=-1/2`$, and $`\widehat h^-(0)=1/2`$. The branch zeros of $`\chi`$ ensure the required regularity, using Schwartz bounds for the scaled $`h^-`$. We have $`\mathscr T U^-=-U^-`$ and $`L_{U^-}=F`$. Thus
```math
\boxed{\displaystyle
 \mathcal E_{U^-}(H,H^2)=\tfrac12 R_0(H)-
                    V_{U^-}(H^2)-\mathcal R_{U^-}(H).}             \tag{6}
```
In particular the term on the left is an explicit combination of the nonzero reciprocal frequencies in (3) and (4).

Let $`N=e^r,\ H=e^{r/2}`$, and use the weight $`\Psi_n(r)=P(-\partial_r)\Phi_n(r)`$ of §§2 and 6 of the preceding calculation. Take the zeros prescribed there for the mean and the ray average with $`\theta=1/2`$. For the mean use the transform $`\mathcal G_U(s)=\int_0^\infty\widehat U_t(0)t^{s-1}dt`$ in place of $`\mathcal G`$. This gives
```math
\int\Psi_n(r)V_{U^-}(e^r)dr
       =-\frac A2\mu n+\kappa^-+O(e^{-\delta n}),\qquad
 \kappa^-=\left.\frac d{ds}
       \left(2s^2P(s)D_*(s)\mathcal G_{U^-}(s)\right)\right|_{s=0}.
```
Indeed $`\widehat U^-_0(0)=-\Omega_E/2`$. The same corner value is the double-pole coefficient of the Mellin transform $`\mathcal P^*_{U^-,\nu}`$ at zero. At one that transform vanishes. To see it use
$`\int_0^\infty U^-(v,t)dt=F(v)/4`$ and
```math
\int_0^\infty \widehat F(r\nu)\,dr
                      =\tfrac12\int_\mathbb R F(t\nu)\,dt=0.
```
The first equality is Fourier inversion in the transverse variable and the last is the moment condition $`\int w(r) r^{-1/2}dr=0`$. Thus (14) of the preceding calculation, with the corner coefficient multiplied by $`-1/2`$, gives
```math
\int\Psi_n(r)\mathcal R_{U^-}(e^{r/2})dr
                =-\frac{3}{32} AI\mu^2 n^2+O(n^{4/3}).
```
The proof of the ray average applies for every fixed $`\theta>0`$. The previous restriction $`\theta<1/5`$ was needed only to discard $`\mathcal E`$. Using (2) of that calculation in (6) proves
```math
\boxed{\displaystyle
   \int \Psi_n(r)\mathcal E_{U^-}(e^{r/2},e^r)dr
                   =\frac{3}{32}AI\mu^2 n^2+O(n^{4/3}).}           \tag{7}
```
This is nonzero at quadratic order irrespective of the proposed leading coefficient identity. The reciprocity determines the antisymmetric part in (5). It does not determine the symmetric part, since replacing $`U`$ by $`(U+\mathscr T U)/2`$ makes both sides of (5) vanish.

## 4. The opposite side of the first transition

Take $`U(v,t)=F(v)h(t)`$, $`N=Y=e^r,\ H=e^{(1-\theta)r}`$, $`0<\theta<1/5`$. Thus $`K=e^{\theta r}`$ and the left side of (1) is $`Y S(H,Y)/H^2`$ from the preceding calculation. Its zero term $`V_U`$ vanishes identically by $`\int F=0`$. Equation (2) is exponentially small on the support of $`\Psi_n`$. Use the ray polynomial chosen for this $`\theta`$. Define
```math
B_{F,h}=-\tfrac12\left(\int_0^\infty h(t)\frac{dt}t\right)
        \left(\int_0^\infty w(t)\log t\,dt\right)
        \int_{E(\mathbb R)}
             \frac{\sqrt{\Delta(x(P),1)}}{\|(1,x(P),y(P),x(P)^2)\|}
                    \chi(P)|\omega|.
```
The last integrand is interpreted by continuity at infinity. Then
```math
\boxed{\displaystyle
 \int\Psi_n(r)\frac{Y}{H^2} S(H,Y)\,dr
                    =\frac{3AI}{2\Omega_E}B_{F,h}+O(n^{-1/6}).}     \tag{8}
```
In the parameterization $`H=e^{\lambda t/4}, Y=e^{(\lambda-1)t}`$, the corresponding range is $`4/3<\lambda<16/11`$. The integration in (8) uses $`r=\log Y`$. With three distinct dilates of a fixed positive bump for $`w`$, the factor $`\int w\log t`$ is nonzero. Indeed the two zero moment conditions involve the powers $`r^{1/2},r`$ of the dilations, and $`r\log r`$ is linearly independent in these three evaluations by strict convexity of $`x\log x`$ for $`x>0`$, after division by $`r^{1/2}`$ and substitution $`x=\sqrt r`$. The other factors in $`B_{F,h}`$ are strictly positive.

For the proof we have
```math
\mathcal P^*_{U,\nu}(s)
    =\left(\int_0^\infty h(t)t^{s-1}dt\right)
                \int_0^\infty \widehat F(y\nu)y^{s-1}dy.
```
This again vanishes at one. It is holomorphic at zero by $`h(0)=0,\ \widehat F(0)=0`$. Its value at zero is $`B_{F,h}`$ independently of $`\nu`$. Indeed
```math
\int_0^\infty \widehat F(y\nu)\frac{dy}y
                    =-\int_{\mathbb R^2}F(v)\log|\det(v,\nu)|\,dv.
```
Insert $`e^{-\epsilon y}`$, subtract the cosine at a fixed nonzero frequency inside the Fourier integral using $`\int F=0`$, and let $`\epsilon\downarrow0`$ using local integrability of the logarithm. In coordinates $`v=b(x,1)`$ the term depending just on $`x,\nu`$ integrates to zero by $`\int w=0`$. The remaining term $`\log|b|`$, with $`t=b^2\|(1,x,y,x^2)\|`$ on each sheet, gives the displayed constant. The line at a fixed slope has measure zero and the calculation is valid also for the direction at infinity.

For a fixed rational point use the same ray contour as for (14) of the preceding calculation. The multiplier after extraction of $`M(\theta s)^n e^{-h_P s}`$ is now holomorphic near zero and equals
```math
-3cB_{F,h}/(4C_E)+b_{P}s+O(s^2)
```
with bounded coefficients and uniform remainder. In this formula the weight polynomial is included in the multiplier. Truncate again to $`h_P\le(33\theta+1)n`$, with exponentially small tail. Inverting the constant and linear terms gives
$`\theta^{-1}\Phi_n(h_P/\theta)`$ and a signed derivative of it times their coefficients. The integrated error from the quadratic remainder on the shifted segment $`1/n`$ is $`O(n^{-3/2})`$ per point by the Gaussian estimate. There are $`O(n)`$ points. The sum of the absolute derivatives is $`O(n^{-1/2})`$. In fact Fourier inversion and the same Gaussian bound give
```math
|\Phi_n'(x)|\ll n^{-1}
                 (1+|x-n\mu|/\sqrt n)^{-2}.
```
For the tail of this bound integrate twice by parts in the centered characteristic-function integral. The $`L^1`$ norm of the second derivative of $`t(e^{-it\mu}M(it))^n`$ is $`O(1)`$ by the estimates in §2 of the first calculation. Sum in intervals of length $`\sqrt n`$ using the disk count, which bounds each such interval in the truncated range by $`O(\sqrt n)`$. Finally
```math
\sum_P \theta^{-1}\Phi_n(h_P/\theta)
        =\frac{\pi d}{\sqrt R}+O(n^{-1/6})
```
by the same count and the variation of $`\Phi_n`$. Restore the factor two in $`\mathcal R_U`$. This proves (8).

The midpoint calculation and (8) each give a nonzero contribution involving $`AI`$. In particular a bound making all reciprocal frequencies negligible at the midpoint is false. The equality $`8I^2/\pi^2=\#\mathrm{Ш}(E)\,A`$ still needs an independent arithmetic comparison.
