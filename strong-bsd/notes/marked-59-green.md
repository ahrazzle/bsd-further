# Recovering the real height matrix from the same closed Eisenstein family

Let $`E:y^2=x(x-10)(x-17)`$, $`N=19040`$, $`d=59`$, and $`\chi=(\frac{-d}{\cdot})`$. We use the diagonal family of [`marked-59-closed.md`](marked-59-closed.md):
```math
\begin{aligned}
 A_t(z)&=\frac12\sum_{\substack{(a,b)\ne(0,0)\\d\mid a}}
           \frac{\chi(b)y^t}{(az+b)|az+b|^{2t}},\\
 B_t(z)&=\frac12\sum_{\substack{(c,e)\ne(0,0)\\dN\mid c,\ (e,N)=1}}
           \frac{\chi(e)y^t}{(cz+e)|cz+e|^{2t}},\\
      \eta_s&=\operatorname{Im}(A_t B_t\,dz),\qquad t=(s-1)/2,\quad
          \Phi:X_0(dN)\xrightarrow{\pi}X_0(N)\xrightarrow{\phi}E .
 \end{aligned}                                                        \tag{1}
```
Here $`z=x+iy`$, $`\pi`$ is the ordinary projection and $`\phi(\infty)=O`$ with $`\phi^*\omega=c_\phi 2\pi i f(z)\,dz,\ \omega=dx/(2y)`$ on the elliptic curve. The sum is used directly for real $`s>2`$ and continued near $`s=1`$. As in the closed-form note, continuation of the imaginary part uses the conjugate at the conjugated parameter. The form is closed on the open modular curve with zero cusp periods.

The absolute period and the relative periods below have different orders at the center. The second derivative of the absolute period gives $`L''(E,1)`$. A division limit of first derivatives of relative periods of **the same family** gives every entry of the actual canonical height matrix, including all finite corrections. A second form of the limit gives a hyperbolic sine law for the full relative matrix. These results use the fixed-level analytic and elliptic inputs of [`marked-59-closed.md`](marked-59-closed.md) and the explicit markings of [`marked-period.md`](marked-period.md). They do not need the moving-level intersection hypotheses.

## 1. The two sets of periods

Use $`P_1=(1,12), P_2=(8,12)`$, and $`T_0=(10,0)`$. Write $`B_j^{\rm pt}=P_j+T_0`$, so $`B_1^{\rm pt}=(160/9,280/27)`$, $`B_2^{\rm pt}=(45,210)`$. Define
```math
\begin{aligned}
    a&=x-8,\qquad b=x-1,\qquad c=(x-1)(x-8),\\
    (r_{ij})&=\begin{pmatrix}151&1/11\\1/11&37\end{pmatrix},\qquad
    f_j=\frac{c^2+r_{1j}a^2+r_{2j}b^2}{c^2+a^2+b^2},\\
    D_j&=[B_j^{\rm pt}]-[-B_j^{\rm pt}]+\operatorname{div}(f_j)
                 =\sum_T n_{j,T}[T].
 \end{aligned}                                                        \tag{2}
```
These are degree-zero rational divisors disjoint from $`O,P_1,P_2`$. In fact the divisors of the displayed functions have no real support. Let $`\gamma_i`$ be a path from $`O`$ to $`P_i`$ and put
```math
\Gamma_{ij}=\sum_T n_{j,T}\,(\gamma_i-T),\qquad
           C_{ij}(m,s)=\int_{\Phi^![m]^!\Gamma_{ij}}\eta_s.          \tag{3}
```
The first notation in parentheses translates the entire path by $`-T`$. The exclamation marks mean **full** lifts, summing over sheets of multiplication by $`m`$ and then of $`\Phi`$. There is no degree normalization in (3). Use even $`m\ge2`$. All cusp images under $`\Phi`$ are in $`E[2]`$, hence their images by $`[m]`$ are $`O`$. The chains have no endpoint at $`O`$ and the translated paths can be chosen to avoid it. Branch values away from cusps can be treated by continuity of the local primitives as in §2, including when an endpoint is such a value. Equivalently use the trace differential on the curve below the map. The value in (3) is independent of these path choices with the common translations as specified.

Write $`H_{ij}=H(P_i,P_j)`$ for the full canonical abscissa height pairing, $`R_E=\det(H_{ij})`$, and define
```math
A=\frac{5184\pi}{35105},\qquad
             L_m=\log\log m,\qquad
             D_{ij}(m)=
              \left.\partial_s\big(C_{ij}(m^2,s)-C_{ij}(m,s)\big)
                                                            \right|_{s=1}.
```
In this note $`A`$ is a real scalar and $`D_{ij}(m)`$ is a real entry, distinct from the families and divisors in (1)–(2).

**The relative limits.** As $`m\to\infty`$ through even integers,
```math
\boxed{\begin{aligned}
   C_{ij}(m,1+u/L_m)&\longrightarrow -2 A\sinh(u)\,H_{ij},\\
   D_{ij}(m)&=-2 A\log 2\,H_{ij}+O(1/\log m).
 \end{aligned}}                                                       \tag{4}
```
The first convergence is locally uniform for complex $`u`$, so it includes the corresponding derivative limits. In particular the first derivative at $`s=1`$ divided by $`L_m`$ tends to $`-2 A H_{ij}`$. The two-scale difference in the second line gives the sharper rate and eliminates the unknown constant term of that derivative.

Let $`\gamma^+`$ be the positive real cycle through the origin of $`E`$, of connected period $`\omega^+`$. Write $`\Omega_E=2\omega^+`$. With
```math
\mathcal P(s)=\int_{\Phi^!\gamma^+}\eta_s,\qquad
        b(s)=\int_0^\pi\sin^{s-1}\theta\,d\theta ,
```
use the absolute period of [`marked-59-closed.md`](marked-59-closed.md) (10), with its cycle moved off the finitely many exceptional values:
```math
\mathcal P(s)=-32 c_\phi\,b(s)d^{-s} L(E,s),\qquad
    \mathcal P''(1)=-\frac{32\pi c_\phi}{d} L''(E,1).                \tag{5}
```
In particular the two limits identify the missing equality $`L''(E,1)/(2\Omega_E)=R_E`$ with the single scalar relation
```math
\boxed{\displaystyle
         \lim_{\substack{m\to\infty\\2\mid m}}\det(D_{ij}(m))
               =-\frac{d A^2\log^2 2}{16\pi c_\phi\Omega_E}\,
                                                      \mathcal P''(1).}   \tag{6}
```
The left side of (6) is proved here to be $`4A^2\log^2 2\,R_E`$. An identity between the relative determinant and the absolute second derivative remains to be proved.

## 2. The unprojected potential

On $`E(\mathbb C)`$ use the elliptic logarithm coordinate $`w`$ with $`dw=\omega`$ and its flat area measure $`d^2w`$. Write $`\mathcal V`$ for the area of the torus. By (5) and the zero period on the imaginary cycle, there is a real potential $`U_s`$ for real $`s`$, normalized by zero mean, such that
```math
\Phi_*\eta_s=\lambda(s)\operatorname{Re}\omega+dU_s,\qquad
      \lambda(s)=-\frac{32c_\phi b(s)}{d^s\omega^+}L(E,s).           \tag{7}
```
Indeed all periods of the difference vanish, including cusp periods and loops around branch values by the local primitives. This time we retain the full trace. The odd projection in [`marked-59-closed.md`](marked-59-closed.md) removed the radial cusp singularities which supply (4).

We give the singularity description for $`s`$ in a small complex disk about one. For a cusp $`\mathfrak a`$ on $`X_0(dN)`$ write $`w_{\mathfrak a}`$ for the width and $`e_{\mathfrak a}`$ for the local degree of $`\Phi`$. Use a determinant-one integral cusp matrix with first column $`(\alpha,\gamma)^t`$. By the cusp calculation in [`marked-59-closed.md`](marked-59-closed.md) §3 the transformed differential has constant contribution
```math
c_{\mathfrak a}(s)y^{\varepsilon_{\mathfrak a}(s-1)}
                                                    \,dy,\qquad
       \varepsilon_{\mathfrak a}=
           \begin{cases}
             +1&d\mid\gamma,\\
             -1&d\nmid\gamma .
           \end{cases}                                              \tag{8}
```
The coefficients $`c_{\mathfrak a}`$ are real for real $`s`$. All remaining terms decrease exponentially up to powers of $`y`$. At a cusp with $`d\mid\gamma`$ the only possible constant of $`B_t`$ comes from rows with vanishing transformed first coordinate. Since $`dN\mid c`$ and the contributing $`e`$ is prime to $`dN`$ in (1), this forces $`dN\mid\gamma`$. Thus the **only** nonzero term with positive exponent sign in (8) is the cusp at infinity. There
```math
c_\infty(s)=L(\chi,s)L^{(N)}(\chi,s),\qquad
      w_\infty=e_\infty=1,                                         \tag{9}
```
where the superscript omits the Euler factors at primes of $`N`$. The ordinary projection has local degree one at infinity, and $`\phi`$ has local degree one by $`a_1(f)=1`$.

Use $`q`$ for the exponential parameter at a cusp and put $`a_{\mathfrak a}=w_{\mathfrak a}/(2\pi)`$, $`Y=\log(1/|q|)`$, so $`y=a_{\mathfrak a}Y`$. A local primitive has leading term
```math
c_{\mathfrak a}(s)
             \frac{(a_{\mathfrak a}Y)^{1+\varepsilon_{\mathfrak a}(s-1)}}
                  {1+\varepsilon_{\mathfrak a}(s-1)}.               \tag{10}
```
The error apart from a constant is $`O(|q|Y^B)`$, with the same type of bound for up to three derivatives in $`Y,\arg q`$. This follows by integrating the exponentially small Fourier terms, as in (16) of the closed-form note. At a cusp image $`R`$ use the coordinate $`w`$ based at $`R`$, and let $`L=\log(1/|w|)`$. On the $`e_{\mathfrak a}`$ inverse branches from this cusp,
```math
Y=L/e_{\mathfrak a}+b_{\mathfrak a}
                                       +O(|w|^{1/e_{\mathfrak a}}).
```
The constant is independent of the branch. This is the logarithm of the absolute value of the local inverse series in $`w^{1/e_{\mathfrak a}}`$. Define $`v_{R,s}(L)`$ by summing (10) over the cusps above $`R`$, replacing $`Y`$ by $`L/e_{\mathfrak a}+b_{\mathfrak a}`$ and multiplying by $`e_{\mathfrak a}`$. Its derivative in $`L`$ is
```math
v'_{R,s}(L)=\sum_{\mathfrak a\mapsto R}
             a_{\mathfrak a} c_{\mathfrak a}(s)
                \left(a_{\mathfrak a}(L/e_{\mathfrak a}
                                       +b_{\mathfrak a})\right)^{
                                              \varepsilon_{\mathfrak a}(s-1)} .
                                                                        \tag{11}
```
Here and in §3 primes on $`v`$ denote radial derivatives, not parameter derivatives.

After this radial primitive is removed at each cusp image, the local remainder in $`U_s`$, up to a constant, is $`O(r^\alpha)`$ with derivatives of orders $`j=1,2,3`$ bounded by $`O(r^{\alpha-j})`$, $`r=|w|`$. At all other exceptional points one has just these remainder bounds, by summing the smooth local primitives on the inverse branches. Take $`0<\alpha<1`$ smaller than the reciprocal of every local degree of $`\Phi`$. The claims follow by the chain rule on each inverse branch, absorbing any fixed powers of $`L`$ by the strict inequality on $`\alpha`$. They hold uniformly on a sufficiently small closed parameter disk, also after fixed parameter derivatives after shrinking the disk. In particular $`U_s`$ is integrable, and the local formulas and integration on compact paths justify its analytic dependence including the zero-mean normalization. At $`s=1`$, $`U_1=0`$ by the pointwise vanishing (12) of [`marked-59-closed.md`](marked-59-closed.md).

In (3) the harmonic term of (7) integrates to zero, since every translate of $`\gamma_i`$ has the same integral of $`\operatorname{Re}\omega`$ and $`\sum_T n_{j,T}=0`$. A full lift under $`[m]`$ multiplies this zero by $`m`$. Thus, writing
```math
V_m(U;X)=\sum_{[m]Z=X}U(Z),
```
we have the exact identity
```math
C_{ij}(m,s)
          =\sum_T n_{j,T}\big(V_m(U_s;P_i-T)-V_m(U_s;-T)\big).       \tag{12}
```
This also proves path independence. In particular addition of a constant to $`U_s`$ would make no change in this formula.

## 3. A division trace of a radial singularity

Let $`G`$ be the real Green function at the origin of the flat elliptic torus, with
```math
-\frac{\Delta G}{2\pi}=\delta_O-\frac{d^2w}{\mathcal V},
       \qquad \int G\,d^2w=0,\qquad
       G(w)=\log(1/|w|)+O(1).
```
Here $`\Delta=\partial_x^2+\partial_y^2`$ in the flat logarithm coordinate and the first equality uses distributions. The ordinary Archimedean Néron function for the origin differs from $`G`$ by a constant. This is the flat Green normalization of the canonical metric. Equivalently the standard sigma-function formula has this logarithmic singularity and constant Laplacian off the origin, which determines the difference up to a constant.

We use the following estimate, including its dependence on the order of the singularities. Let $`U`$ have zero mean, smooth away from a finite set, and near each exceptional point have the remainder bounds of §2 after subtracting a radial term $`v_R(L)`$ at the points $`R\in E[2]`$. Allow $`v_R=0`$. Suppose that for some fixed $`\beta<1`$
```math
|v_R''(L)|\ll L^{\beta-1},\qquad
        |v_R'''(L)|\ll L^{\beta-2}
                    \qquad (L\text{ sufficiently large}).
```
Then uniformly for $`X`$ on a compact set disjoint from $`O`$, as $`m`$ tends to infinity through even integers,
```math
\boxed{\displaystyle
         V_m(U;X)=G(X)\sum_{R\in E[2]}v_R'(\log m)
                       +O((\log m)^{\beta-1}+m^{-\alpha}).}        \tag{13}
```
All constants may be taken uniform when the local and smooth bounds used in the proof are uniform. We only need $`0\le\beta<1`$.

For the proof write $`G_m(w)=G(X-[m]w)`$, so
```math
-\frac{\Delta G_m}{2\pi}
                   =\sum_{[m]Z=X}\delta_Z-\frac{m^2}{\mathcal V}d^2w.
```
This identity accounts for every lift without a denominator. Apply Green's second identity on the complement of small disks of radius $`\epsilon`$ about the radial singularities. The mean term disappears in the limit by integrability and zero mean. The integral on the other side is $`-\int G_m\Delta U\,d^2w/(2\pi)`$ on the complement, with boundary terms
```math
\frac1{2\pi}\int_{\partial}
                    \big(G_m\partial_{\bf n}U-U\partial_{\bf n}G_m\big)\,ds .
```
Here the normal points into each deleted disk. At a radial singularity the boundary term is $`G(X)v_R'(\log(1/\epsilon))+o(1)`$ for fixed $`m`$, because $`[m]R=O`$. Singularities of $`G_m`$ give the values of $`U`$ on the left. If such a point is a nonradial exceptional point of $`U`$, one takes a small circle there as well. Its constant term gives the value of $`U`$, and the error is $`O(\epsilon^\alpha(1+|\log\epsilon|))`$ for fixed $`m`$. The same argument handles nonradial exceptional points away from the division fiber. Thus this use of Green's identity needs no smoothness at the branch values themselves.

In a small fixed disk about $`R`$, the radial part of $`\Delta U`$ is $`r^{-2}v_R''(L)`$. Choose $`a>0`$ small enough that $`G_m(w)=G(X)+O(mr)`$ for $`r<a/m`$, uniformly on the specified compact set. For the radial contribution from $`\epsilon<r<a/m`$ the constant $`G(X)`$ gives
```math
G(X)\big(v_R'(\log(m/a))-v_R'(\log(1/\epsilon))\big).
```
The boundary term cancels the second value exactly in the limit. The error from $`O(mr)`$ is bounded by
$`O(m\int_0^{a/m} L^{\beta-1}\,dr)=O((\log m)^{\beta-1})`$.
Replacing $`\log(m/a)`$ by $`\log m`$ costs the same error.

For the outer part we use cancellation of the mean of $`G`$. There is a bounded continuous periodic vector field $`W`$ of divergence $`G`$. Indeed on the dual lattice the nonzero coefficients of $`G`$ are $`O(|n|^{-2})`$, and the inverse divergence obtained by multiplying by $`n/(2\pi i|n|^2)`$ has absolutely summable coefficients. In these coordinates
$`\operatorname{div}_w W(X-[m]w)=-m G_m(w)`$.
Thus on the annulus $`a/m\le r\le r_0`$, with fixed sufficiently small $`r_0`$, integrate by parts against $`r^{-2}v_R''(L)`$. One can first smooth $`W`$ periodically and use convergence in $`L^1`$ for its divergence. The two boundary integrals and the gradient integral together are bounded by
```math
O\left(\frac1m\left(1+m(\log m)^{\beta-1}
                      +\int_{a/m}^{r_0}r^{-2}L^{\beta-1}\,dr\right)\right)
                     =O((\log m)^{\beta-1}).
```
For example split at $`m^{-1/2}`$ for the last bound. The same argument with a smooth weight away from the exceptional disks costs $`O(1/m)`$.

For the nonradial errors of $`\Delta U`$ the bounds on the weight and its gradient are $`O(r^{\alpha-2}),O(r^{\alpha-3})`$. The outer annuli then cost $`O(m^{-\alpha})`$ by the same integration by parts. On the inner disks scale by $`m`$. The remaining integral is bounded by a constant times $`m^{-\alpha}`$ uniformly in the translate of $`G`$, by Hölder's inequality with $`1<p<2/(2-\alpha)`$ for the power $`r^{\alpha-2}`$ and local integrability of every finite power of $`|G|`$. This proves (13).

## 4. Two exponents, opposite central coefficients

Set
```math
K_\pm(s)=\sum_{\varepsilon_{\mathfrak a}=\pm1}
          a_{\mathfrak a} c_{\mathfrak a}(s)
             (a_{\mathfrak a}/e_{\mathfrak a})^{\pm(s-1)} .
```
Applying (13) to (11) on $`|s-1|\le\delta`$ for small $`0<\delta<1/2`$ gives
```math
V_m(U_s;X)=G(X)
       \left(K_+(s)(\log m)^{s-1}+K_-(s)(\log m)^{1-s}\right)
                                         +O((\log m)^{\delta-1}).   \tag{14}
```
Indeed the second and third radial derivatives satisfy the lemma with $`\beta=\delta`$. Omitting the constants $`b_{\mathfrak a}`$ from (11) costs $`O((\log m)^{\delta-1})`$. The width and inverse-branch factors in $`K_\pm`$ are retained. In particular the local degree does not multiply the central value of either coefficient.

At the center the sum $`K_+(1)+K_-(1)=0`$. This follows either from $`U_1=0`$, or by summing the residues of $`A_0 B_0\,dz`$, since at a cusp the residue is the constant times $`w_{\mathfrak a}/(2\pi i)`$. By (9),
```math
K_+(1)=\frac{L(\chi,1)^2}{2\pi}
                      \prod_{p\mid N}\left(1-\frac{\chi(p)}p\right)
       =\frac{9\pi}{118}\frac32\frac45\frac67\frac{16}{17}
       =\frac{2592\pi}{35105}=\frac A2 .
```
Here the imaginary quadratic class number formula uses class number three and two units, so $`L(\chi,1)=3\pi/\sqrt{59}`$. This is also the constant calculation for the theta series of [`marked-59.md`](marked-59.md). As a local check on the signs, the cancellation of the undifferentiated radial terms holds in every fiber over $`E`$ by (12) of [`marked-59-closed.md`](marked-59-closed.md). The only positive-exponent contribution is at $`O`$. Hence $`\partial_s U_s|_{s=1}`$ has leading term $`A L\log L`$ there, with only $`O(L)`$ growth at the other cusp images.

Substitution of $`s=1+u/L_m`$ into (14) now gives
```math
V_m(U_{1+u/L_m};X)\longrightarrow
                                      A\sinh(u)\,G(X).              \tag{15}
```
The convergence is uniform for $`u`$ in compact sets and $`X`$ in compact subsets off the origin. For a sharper statement about the first derivative apply (13) directly to $`\partial_s U_s|_1`$. By differentiating (11) the derivative of its radial primitive in $`L`$ is a constant plus a sum of constant multiples of $`\log(L/e_{\mathfrak a}+b_{\mathfrak a})`$. Its next two derivatives are $`O(1/L)`$ and $`O(1/L^2)`$. Thus $`\beta=0`$ is valid, and omitting the shifts $`b_{\mathfrak a}`$ costs $`O(1/\log m)`$. The result is
```math
V_m(\partial_s U_s|_1;X)=
          \left(A L_m+K_+'(1)+K_-'(1)\right)G(X)
                                              +O(1/\log m).        \tag{16}
```
Now the primes on $`K_\pm`$ mean parameter derivatives. The constant in (16) need not be evaluated. Since $`L_{m^2}=L_m+\log 2`$, the difference of the two traces is
```math
V_{m^2}(\partial_s U_s|_1;X)-V_m(\partial_s U_s|_1;X)
                    = A\log 2\,G(X)+O(1/\log m).                    \tag{17}
```

## 5. From the Green function to the fully corrected matrix

The finite correction of (2) is important in the two limits. For the local Néron pairing on disjoint degree-zero divisors use
```math
g_v([P_i]-[O],\operatorname{div} f)
                     =-\log|f(P_i)/f(O)|_v .
```
Thus at infinity the expression needed in (12), after (15) or (17), is
```math
\sum_T n_{j,T}\big(G(P_i-T)-G(-T)\big)
                             =g_\infty([P_i]-[O],D_j).
```
For clarity the correction can be checked using just the rational group law and the local height convention of [`marked-period.md`](marked-period.md). If $`d_X`$ is the positive square root of the reduced denominator of $`x(X)`$, then
```math
(d_{P_i-B_j^{\rm pt}})=\begin{pmatrix}1&22\\22&1\end{pmatrix},
      \qquad
      (d_{P_i+B_j^{\rm pt}})=\begin{pmatrix}151&2\\2&37\end{pmatrix}.
```
The two points in each entry have the same component at every finite place by the exponent-two component calculation there. Consequently the finite pairings of $`[P_i]-[O]`$ with $`[B_j^{\rm pt}]-[-B_j^{\rm pt}]`$, at a prime $`l`$, are
```math
\big(v_l(d_{P_i-B_j^{\rm pt}})-v_l(d_{P_i+B_j^{\rm pt}})\big)\log l
                            =-v_l(r_{ij})\log l .
```
The function in (2) has $`f_j(P_i)=r_{ij}`$ and $`f_j(O)=1`$, so its contribution is $`+v_l(r_{ij})\log l`$. The finite pairings therefore vanish after correction. Globally the principal part contributes zero by the product formula. With the full abscissa height, the sum of the local Néron functions at a rational point is half its quadratic height. It follows that
```math
g_\infty([P_i]-[O],D_j)=
     \frac{H(P_i-B_j^{\rm pt})-H(P_i+B_j^{\rm pt})}{2}
                       =-2 H(P_i,P_j).                              \tag{18}
```
The last step uses torsion invariance and $`H(X)=H(X,X)`$. Combining (12), (15), (17) and (18) proves (4) with the stated sign and factor two.

The division traces recover the Green function from the constant terms at the cusps. The harmonic term of (7) cancels identically in all of (3). Thus the relative calculation alone cannot infer (6) by passing to a limit in the harmonic projection. An argument for (6) must connect that projection to these radial terms on the specified algebraic divisors.
