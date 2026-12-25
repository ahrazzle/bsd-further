# Positive determinants, the scalar Eisenstein series and the singular term at one

Keep $`N=19040,\ d=59,\ \chi=(\frac{-d}{\cdot})`$ and the family
$`\eta_s=\operatorname{Im}(A_t B_t\,dz)`$, $`t=(s-1)/2`$, of [`marked-59-closed.md`](marked-59-closed.md). We work first on $`X=X_0(N)`$, taking the trace by $`\pi:X_0(dN)\to X`$, and then on $`E:y^2=x(x-10)(x-17)`$ by $`\phi:X\to E`$.

Resolving the product by determinants gives a common family for two calculations. Its absolute second derivative on the real elliptic cycle gives $`L''(E,1)`$, and its relative **central values** on division lifts give the corrected real height matrix. There is a singularity in this comparison. Every individual positive-determinant term has zero relative period at the center. We identify the pole encountered when summing their nonharmonic parts. We also give Hecke operators separating the two calculations.

Use the analytic and elliptic inputs of [`marked-59-closed.md`](marked-59-closed.md) and the Green function and division estimate of [`marked-59-green.md`](marked-59-green.md). The spectral argument below uses only the scalar Poincaré inequality on a fixed finite-area modular curve, the closed-form decomposition and elementary elliptic regularity. No uniform spectral gap in the level or moving-level height theorem is used.

## 1. The zero determinant

Use $`z=x+iy`$ and write
```math
E_N(z,s)=
          \sum_{\gamma\in\Gamma_\infty\backslash\Gamma_0(N)}
                                      (\operatorname{Im}\gamma z)^s,\qquad
       K(s)=L(\chi,s)L^{(N)}(\chi,s).
```
Here $`\Gamma_\infty`$ is the stabilizer of infinity including the center, and the superscript omits the Euler factors of $`N`$. Write $`\mathrm d`$ for exterior differentiation. On $`X`$ put
```math
\xi_s=\pi_*\eta_s-\frac{K(s)}s\,\mathrm d E_N(z,s).          \tag{1}
```
This is precisely the contribution of **nonparallel** pairs of rows for real $`s>2`$.

Indeed let $`u=az+b,\ v=cz+e`$ be a contributing pair. If $`D=ae-bc=0`$, write $`u=\lambda w,\ v=\mu w`$ for a primitive row $`w=c_0z+e_0`$ modulo sign. Necessarily $`dN\mid c_0`$. The two sign choices for each multiplier allow us to take both multipliers positive and omit $`1/4`$ from the product. We have $`(\mu,N)=1`$ and the weight is $`\chi(\lambda)\chi(\mu)`$, since $`e_0`$ is prime to $`d`$. The primitive for the row pair in [`marked-59-closed.md`](marked-59-closed.md) §2 is
```math
(\lambda\mu)^{-s}(y/|w|^2)^s/s .
```
Thus the primitive sum before the trace is $`K(s) E_{dN}(z,s)/s`$. Tracing the cosets gives $`E_N`$ because the width at infinity is one at both levels. This proves (1). In particular the subtracted term is exact and changes no absolute period.

Write $`I_N=[\operatorname{SL}_2(\mathbb Z):\Gamma_0(N)]=41472`$ and $`r_N=3/(\pi I_N)`$. Near $`s=1`$,
```math
E_N(z,s)=\frac{r_N}{s-1}+E_N^*(z)+O_z(s-1),\qquad
      E_N^*(\sigma z)=\mathbf 1_{\mathfrak a=\infty}\,y-r_N\log y+
                             b_{\mathfrak a}+O(e^{-c_{\mathfrak a}y})     \tag{2}
```
at the cusp $`\mathfrak a=\sigma\infty`$, with $`\sigma\in\operatorname{SL}_2(\mathbb Z)`$ and $`c_{\mathfrak a}>0`$. The exponential estimate holds with fixed coordinate derivatives after decreasing $`c_{\mathfrak a}`$ if necessary.

For a verification, inclusion-exclusion gives
```math
E_N(z,s)=\frac{N^{-s}}{\prod_{p\mid N}(1-p^{-2s})}
                     \sum_{r\mid N}\mu(r)r^{-s} E_1((N/r)z,s).
```
In the row sum with first entry divisible by $`N`$, first require the second to be prime to $`N`$, then divide out the common divisor prime to $`N`$. This is the displayed identity. The two constants of $`E_1`$ are
```math
y^s+\frac{\sqrt\pi\,\Gamma(s-1/2)\zeta(2s-1)}
                             {\Gamma(s)\zeta(2s)}y^{1-s}.
```
They follow by integrating the periodized row kernel in the second entry, after removing the common divisor. For nonzero first entry $`a`$ the kernel in the real translation variable is proportional to $`(x^2+a^2y^2)^{-s}`$. Shifting by half the distance to its nearest singularity in the appropriate direction gives exponential decay in $`|a|y`$ for nonzero Fourier frequencies, locally uniformly near $`s=1`$, with fixed derivatives. This also proves continuation there, with residue $`3/\pi`$ for $`E_1`$. At a cusp of denominator parameter $`c\mid N`$, the dilation $`m=N/r`$ changes the imaginary part after reducing to infinity by the factor $`(m,c)^2/m`$. The $`y^s`$ coefficients in the inclusion-exclusion formula therefore cancel unless $`c=N`$, when they sum to one. The pole of the second term is constant in $`z`$ with residue $`r_N`$. Its finite part has logarithmic term $`-r_N\log y`$. This proves (2), including the continuation of $`\mathrm d E_N`$ at one.

## 2. Geodesic representatives at fixed positive determinant

Use $`b(s)=\int_0^\pi\sin^{s-1}\theta\,d\theta`$ and the integral cycle
$`\Delta_\chi=\sum_{a\bmod d}\chi(a)\{\infty,a/d\}`$ on $`X`$. For an oriented geodesic $`J`$ between distinct rational cusps in the upper half-plane, take a positive determinant real Möbius map sending its initial and final cusps to $`0,\infty`$ respectively. Let $`\theta_J\in(0,\pi)`$ be the argument in this coordinate. It is independent of the positive dilation left undetermined. Define the kernel
```math
\alpha_{J,s}=\sin^{s-1}\theta_J\,\mathrm d\theta_J .
```
Reversing the geodesic changes its sign. For a finite sum $`D_0`$ of such geodesics use the linear extension of the orbit sum
```math
\omega(D_0,s)=\sum_{\gamma\in\Gamma}\alpha_{\gamma D_0,s},
                   \qquad \Gamma=\Gamma_0(N)/\{\pm1\}.
```
The orbit construction uses the actual paths with these cusp endpoints, before taking homology. Put
```math
\omega_n(s)=\omega(T_n\Delta_\chi,s).
```
In this definition take the geodesic representatives given by the upper triangular matrices of [`marked-59-closed.md`](marked-59-closed.md) §1. For $`s>2`$, (1) has the differential expansion
```math
\xi_s=d^{-s}\sum_{n\ge1} n^{-s}\omega_n(s).     \tag{3}
```
In fact (5)–(8) of the closed-form note work at the level of kernels. The angle of $`u/v`$ gives $`D^{-s}\alpha_{J,s}`$ for $`D>0`$, where $`J`$ runs from the zero of $`u`$ to that of $`v`$. Passing from the level $`dN`$ orbit to its trace at $`N`$ gives the whole $`\Gamma`$-orbit. The parallel cases have already been removed. The determinant $`dn`$ contributes the signed geodesics in (8) there. The congruence count uses only translations and reversals of the vertical paths, so it is valid for these kernels as well as for the relative homology classes. Absolute convergence on compact sets for $`s>2`$ is inherited from the row product.

For each fixed $`n`$ the sum defining $`\omega_n(s)`$ is locally smoothly convergent for $`\operatorname{Re}s>1`$, and the result is a closed square-integrable one-form in the hyperbolic metric. Here is the cusp estimate which uses the absolute cycle condition.

* The pointwise hyperbolic norm of the kernel is $`\sin^{\operatorname{Re}s}\theta_J`$. For finite endpoints $`u,v`$ in reduced fractions of positive denominators $`q,q'`$, the determinant of the primitive endpoints is a fixed nonzero integer up to sign along the orbit, of absolute value $`D_0'`$. Thus $`|u-v|=D_0'/(q q')`$ and
```math
\sin\theta_J=\frac{|u-v|y}{|z-u||z-v|}.
```
For each $`q,q'`$ the primitive numerator equation has $`O_{D_0'}(1)`$ solutions modulo simultaneous integral translation, since $`(q,q')\mid D_0'`$. We may bound by all such solutions and translations. Each oriented pair occurs at most once per initial geodesic, since a determinant-one integral Möbius map fixing two distinct rational points individually is the identity modulo sign. On compact sets the two denominator sums converge for $`\operatorname{Re}s>1`$. High in a fixed cusp, after an integral change of coordinates, the sum is $`O_{s,D_0'}(y^{1-\operatorname{Re}s})`$, by bounding the translation sum by a constant times the integral of $`y^{\operatorname{Re}s}/(x^2+y^2)^{\operatorname{Re}s}`$. The same argument works for fixed hyperbolic derivatives, since in the angle coordinate each such derivative of the kernel is bounded by a constant times $`\sin^{\operatorname{Re}s}\theta_J`$.
* For vertical endpoints, one occurrence of the specified cusp as a terminal endpoint gives one family of vertical paths from $`u+jw`$ to infinity, $`j\in\mathbb Z`$, with $`w`$ the cusp width. Each occurrence as initial endpoint gives the reverse family, possibly with a different shift. At each cusp the signed number of families vanishes. Indeed $`T_n\Delta_\chi`$ has boundary zero on the compact curve. Pair the families with opposite signs. The explicit differential
```math
\mathrm d\arg(z-u)=\frac{(x-u)\,dy-y\,dx}{(x-u)^2+y^2}
```
shows that a derivative of the kernel with respect to the shift costs at most a constant times $`y^{-1}\sin^{\operatorname{Re}s}\theta_J`$ in hyperbolic norm. The summed differences are $`O(1)`$ at the cusp because the sum of the sine powers over the translations is $`O(y)`$. The shift representatives can be kept in a bounded interval. Thus this part too is in $`L^2`$, as the hyperbolic area of the cusp is finite.

These arguments apply locally uniformly in the open half-plane, with a small loss in the real exponent for parameter derivatives. Slicing by the angle as in [`marked-59-closed.md`](marked-59-closed.md) §3 gives for every compact loop $`C`$
```math
\int_C\omega_n(s)=b(s) I(T_n\Delta_\chi,C).             \tag{4}
```

## 3. The individual limits are harmonic

Write $`\mathcal H_n`$ for the harmonic real one-form of the compactified modular curve with periods $`I(T_n\Delta_\chi,C)`$. Let $`\Delta_1`$ be the nonnegative Hodge Laplacian on one-forms in the hyperbolic metric. In the coordinate $`z=re^{i\theta}`$ for the kernel, $`|\mathrm d\theta|_{\rm hyp}^2=\sin^2\theta`$ and $`\theta`$ is harmonic. Hence the codifferential of $`\alpha_{J,s}`$ is $`-(s-1)\sin^s\theta\cos\theta`$. Differentiating once more gives
```math
(\Delta_1+s(s-1))\omega_n(s)=(s^2-1)\omega_n(s+2).          \tag{5}
```
The cusp bounds justify this calculation in the open half-plane of §2. Also $`b(s+2)=s\,b(s)/(s+1)`$, the recursion obtained by integrating the sine power.

We recall why a positive gap on the exact part suffices here. On the finite-area surface the mean-zero scalar Poincaré inequality follows by cutting off the cusps at a fixed height $`Y`$. For a function $`v`$ on a vertical ray vanishing at $`Y`$ the one-dimensional estimate $`\int_Y^\infty |v|^2 y^{-2}dy\le4\int_Y^\infty |v'|^2dy`$ follows by integration by parts and Cauchy–Schwarz. Apply this after subtracting the trace at $`Y`$ on each ray. The ordinary compact Poincaré and boundary trace estimates bound those traces after subtracting the mean on the compact core. The global mean minimizes the total squared distance to constants. This gives the stated inequality, also by completion in the first Sobolev norm. Consequently gradients of mean-zero functions in that space form a closed subspace of $`L^2`$ with a positive lower spectral bound for the exact one-form Laplacian. Equivalently scalar eigenvalues away from zero are retained under $`\mathrm d`$, by the polar decomposition of the scalar gradient, including the continuous spectrum.

Subtract the orthogonal projection onto these gradients from a smooth closed $`L^2`$ form. The remainder is weakly closed and co-closed, hence harmonic and smooth by interior regularity. Such $`L^2`$ harmonic forms extend to the compactification, by the Laurent series of the holomorphic differentials in a punctured disk and conformal invariance of the one-form norm. The gradient part has zero periods because its weak potential is smooth locally. Thus (4) identifies the harmonic projection as $`b(s)\mathcal H_n`$. The same arguments apply over complex scalars. In (5) the $`L^2`$ identity may be used for the self-adjoint Laplacian on the complete surface. For instance the kernel estimates also give $`L^2`$ first covariant derivatives by the same cancellation of opposite shifts. Integration against compactly supported forms and completion by standard cusp cutoffs then give the weak Laplacian identity in its energy domain.

Let $`\Delta_{\rm ex}`$ be the restriction to the gradient space. For real $`s>1`$ and by continuation near one, set
```math
\begin{aligned}
      R_n(s)&=(\Delta_{\rm ex}+s(s-1))^{-1}
                      \big(\omega_n(s+2)-b(s+2)\mathcal H_n\big),\\
      \omega_n(s)&=b(s)\mathcal H_n+(s^2-1)R_n(s).
 \end{aligned}                                                       \tag{6}
```
The second line follows from (5) on the two parts. The gap makes $`R_n`$ analytic near one in $`L^2`$, and then in smooth topology on compact sets by (5) and interior elliptic estimates. In particular
```math
\omega_n(1)=\pi\mathcal H_n .           \tag{7}
```
The harmonic representative here is intrinsic to the compact curve and the homology class.

## 4. The pole in the sum

Let $`h_s`$ be the smooth harmonic representative on the compact curve of the class of $`\xi_s`$. It is determined by the periods in (2) of [`marked-59-closed.md`](marked-59-closed.md) since (1) removes an exact form. Thus it continues near one, and
```math
h_s=d^{-s}b(s)\sum_{n\ge1}n^{-s}\mathcal H_n
```
with ordinary convergence there, also for the first two derivatives. For $`s>2`$ consider the exact part divided by $`s^2-1`$:
```math
\mathcal R(s)=d^{-s}\sum_{n\ge1} n^{-s} R_n(s)
                         =\frac{\xi_s-h_s}{s^2-1}.                  \tag{8}
```
The equality follows on compact sets from (3) and (6). The right side continues meromorphically near one in smooth topology off the cusps.

Write $`Z=\phi_* E_N^*`$ for the scalar trace, summing the values on all sheets. Then
```math
\boxed{\displaystyle
          \operatorname{Res}_{s=1}\phi_*\mathcal R(s)
                        =-\frac{K(1)}2\,\mathrm d Z.}               \tag{9}
```
Indeed $`\phi_*h_1=0`$, since the harmonic pushforward has zero periods by the elliptic central zero. The pushforward of a compact harmonic differential is harmonic, as seen on the holomorphic and antiholomorphic parts by the local trace. Also $`\phi_*\pi_*\eta_1=0`$ pointwise by [`marked-59-closed.md`](marked-59-closed.md) (12). Taking the derivative in the curve variable of the finite part in (2) now proves (9). This equality is pointwise away from the branch values and cusp images, or in local potentials with the singularities described in §5. The pole is genuine because $`Z`$ has a nonzero logarithmic term at the origin. For comparison, the individual $`R_n(s)`$ in (8) are regular at one.

On an absolute cycle the contribution of (9) vanishes. In particular on the connected real elliptic cycle $`\gamma^+`$, using a representative away from exceptional points,
```math
\int_{\phi^!\gamma^+}\xi_s=-32c_\phi\,b(s)d^{-s}L(E,s).
```
This equality, and its central second derivative, use the same conventions as (5) of [`marked-59-green.md`](marked-59-green.md).

For the relative cycles $`\Gamma_{ij}`$ of that note set
```math
C^*_{ij}(m,s)=\int_{\phi^![m]^!\Gamma_{ij}}\xi_s ,
                            \qquad m\text{ even}.
```
The operation of lifting a path and integrating through branch values can equivalently use the continuous local primitives on the target. Every compact harmonic form on $`X`$ has zero integral over these chains. Indeed its trace is harmonic on $`E`$, hence translation invariant, and the translated paths in $`\Gamma_{ij}`$ have coefficients summing to zero. This still holds after full division transfer, which multiplies the integral of a harmonic form by $`m`$. By (7), the relative period of each individual $`\omega_n(1)`$ is therefore zero. In contrast, by (9) the relative period of the continued differential in (3) is
```math
C^*_{ij}(m,1)=-K(1)\sum_T n_{j,T}
                    \big(V_m(Z;P_i-T)-V_m(Z;-T)\big),               \tag{10}
```
where $`D_j=\sum_T n_{j,T}[T]`$ and $`V_m(Z;B)=\sum_{[m]Y=B}Z(Y)`$ as in [`marked-59-green.md`](marked-59-green.md). The endpoints do not lie over cusp images. Thus even for fixed $`m`$ a nonzero value of (10) cannot come from a termwise substitution of one in (3).

## 5. The cusp logarithms and the first error term

We show that for the full abscissa height matrix $`H_{ij}`$ of $`P_1=(1,12),P_2=(8,12)`$,
```math
\boxed{\displaystyle
         C^*_{ij}(m,1)
           =A\,H_{ij}\left(1-\frac{1}{108\log m}\right)
                                  +O((\log m)^{-2}),\qquad
                          A=\frac{5184\pi}{35105}.}                \tag{11}
```
We first check all cusp degrees of $`\phi`$. The order of the first nonzero Fourier term at a cusp in its width parameter is the local degree, by $`\phi^*\omega=c_\phi\,2\pi i f(z)\,dz`$. The full Fricke and the odd Atkin–Lehner involutions preserve cusp degrees, by their scalar action on $`f`$. The odd involutions allow us to prescribe the odd denominator as $`M=N/32`$, since each switches precisely the corresponding odd prime in the denominator. Full Fricke reverses the dyadic exponent $`j\mapsto5-j`$. Thus it suffices to check all cusps with denominators $`M2^j`$, $`j=3,4,5`$. For these parameters the respective cusp counts are $`2,1,1`$ by the cusp classification. The last case is infinity.

For $`S:z\mapsto z+1/4`$, the matrix $`S`$ normalizes $`\Gamma_0(B)`$ whenever $`16\mid B`$. In the conjugation formula the lower-left entry is unchanged, the diagonal shifts are integral and the upper-right correction is integral since the two original diagonal entries are equal modulo four. The same holds for $`S^{-1}`$. In particular slashing by $`S`$ preserves every pair of old spaces from $`N/p`$, $`p\mid N`$, because $`16\mid N/p`$, and on $`g(pz)`$ it amounts to slashing $`g`$ by $`S^p`$. It preserves the new space by the Petersson isometry. Since all even coefficients vanish,
```math
f|S=i(f\otimes\chi_{-4}),\qquad f|S^2=-f .
```
The normalized form $`f\otimes\chi_{-4}`$ here is a new eigenform of level $`N`$. Indeed the Fourier twist is an eigenform away from $`N`$ by the coefficient formula and is in the new space by the preceding normalizer argument. Newform multiplicity one proves the assertion, in particular its scalar Fricke action. The same applies up to scalar to $`f|S^{-1}`$. Consequently $`f|W_N^{-1}S^a W_N`$ has first Fourier order one at infinity for $`a=1,-1,2`$. These three normalizers have matrices
$`\left(\begin{smallmatrix}1&0\\-aN/4&1\end{smallmatrix}\right)`$.
Their images of infinity are the two distinct cusps with denominator $`N/4`$ and the cusp with denominator $`N/2`$, all of width one. This proves the degree-one claim. The total number of cusps is
```math
2^3(1+1+2+2+1+1)=64.
```

All these cusps map to $`E[2]`$ by [`marked-59-closed.md`](marked-59-closed.md) §6. At a cusp image use $`L=\log(1/|w|)`$ with $`w`$ the local elliptic logarithm. Let $`v_R`$ denote the sum of the radial terms of $`Z`$ there, using the convention of [`marked-59-green.md`](marked-59-green.md) §2. By (2), the local degree just proved and the width one of infinity,
```math
\sum_{R\in E[2]} v_R'(L)
                         =\frac1{2\pi}-\frac{64r_N}{L}+O(L^{-2}).    \tag{12}
```
In detail each logarithmic term is $`-r_N\log((w_{\mathfrak a}/(2\pi))(L+b_{\mathfrak a}))`$ up to the branch remainder, for a real constant $`b_{\mathfrak a}`$ and cusp width $`w_{\mathfrak a}`$. Its derivative is $`-r_N/L+O(L^{-2})`$. The linear term comes only from infinity. The second and third radial derivatives are $`O(L^{-2}),O(L^{-3})`$, and the nonradial error satisfies the estimates of the division lemma, by (2) and the local inverse expansions. Shrink the positive Hölder exponent if needed for the finitely many exponential rates in (2).

Subtract the scalar mean from $`Z`$, which has no effect in (10). Apply (13) of [`marked-59-green.md`](marked-59-green.md) with $`\beta=-1`$. Its proof uses the bound on the gradient integral $`\int_{a/m}^{r_0}r^{-2}(\log(1/r))^{-2}\,dr=O(m/(\log m)^2)`$ in this case. Thus the Green coefficient in (10) is (12) evaluated at $`L=\log m`$ up to the indicated $`O((\log m)^{-2})`$. Finally (18) of that note gives $`-2H_{ij}`$ for the signed sum of the Green functions at the endpoints, including the finite-place corrections in the divisors $`D_j`$. The two numerical factors are
```math
K(1)/\pi=A,\qquad
           2\pi\cdot64r_N=\frac{6\cdot64}{41472}=\frac1{108}.
```
This proves (11). In particular the pole in (9) is visible on the relative periods of either diagonal entry for all sufficiently large even $`m`$.

## 6. A separation by the good Hecke operator at 13

There is an exact way to distinguish the two period calculations, even within the positive-determinant formulation. Take the good Hecke operator $`T_{13}`$ on real one-forms with the unnormalized pullback and trace convention. For an odd good prime $`p`$, this convention for $`T_p`$ is self-adjoint under intersection. Indeed the adjugation of the integral matrices of determinant $`p`$ and lower-left entry divisible by $`N`$ interchanges the two projections of the correspondence. At $`p=13`$ the eigenvalue on $`f`$ is $`-2`$. Thus any absolute period on $`\phi^!\gamma^+`$ of $`T_{13}\xi_s`$ is $`-2`$ times the original. This follows also from the action on homology by testing against all harmonic forms. In detail, the real and imaginary harmonic forms pulled back from $`E`$ are eigenvectors, and the Poincaré dual of $`\phi^!\gamma^+`$ lies in their span.

At the center the relative periods in (10) instead multiply by $`14`$, exactly for every $`m`$. To see this, first $`(T_{13}-14)\,\mathrm d E_N^*=0`$. The usual eigenvalue on $`E_N(z,s)`$ is $`13^s+13^{1-s}`$, as follows by classifying primitive bottom rows after applying the determinant-13 matrices. Equivalently on the row sum over nonprimitive rows the two classes arise from rows divisible by 13 and rows nonzero modulo 13. For clarity that row sum, up to the common scalar, uses all nonzero pairs with first coordinate divisible by $`N`$. The sum after the determinant-13 matrices uses their transformed row lattices of index 13, giving multiplicity one for a nonzero row modulo 13 and multiplicity 14 for a zero row modulo 13. Removing the common factor 13 from the latter excess contributes $`13\cdot13^{-2s}`$ before the determinant factor $`13^s`$. Differentiating in the curve variable and taking $`s=1`$ gives the claim.

Next $`(T_{13}-14)\pi_*(A_0 B_0\,dz)`$ is holomorphic. Each of the fourteen cusp terms has the same cusp label because $`13\equiv1\bmod4`$ and every cusp parameter modulus divides four. In local coordinates the one branch of slope 13 and thirteen of slope $`1/13`$ in total multiply the residue by 14. More intrinsically, pullback of a simple pole multiplies its residue by the local degree, and trace sums the residues. With both projections preserving the cusp label the sum of local degrees is 14. All poles are simple, proving holomorphy of the difference. Its imaginary part is compact harmonic, so has zero period on every lifted translated chain in (10). By (1) this proves the asserted relative multiplier.

Consequently $`(T_{13}+2)\xi_s`$ has identically zero absolute period here and sixteen times the relative central values. The family $`(T_{13}-14)\xi_s`$ has identically zero relative central values and minus sixteen times the absolute period. This obstruction concerns recovery from a linear Hecke projection of the given comparison. It leaves open an arithmetic identity for the specific unmodified family. In the present convention the missing comparison would be
```math
\lim_{\substack{m\to\infty\\2\mid m}}\det(C^*_{ij}(m,1))
         =-\frac{d A^2}{64\pi c_\phi\Omega_E}
             \left.\partial_s^2\int_{\phi^!\gamma^+}\xi_s\right|_{s=1}.
```
The harmonic calculation and the residue calculation determine its two sides separately, without proving their equality.
