# A fixed contraction for the primitive dyadic means

**Research draft, 20 December 2026.** The argument expresses the off-diagonal contribution to a mean height by powers of one operator. It supplies the starting identity for the [finite bounds](dyadic-effective.md). The note has no Lean verification or external review.

For $`E:y^2+y=x^3+x^2-2x,\ N=389,\ K=\mathbb Q(i)`$, take $`a\ge3,\ D=2^{a-1}`$ and $`R=\sigma^{D/4}(1-\epsilon)Y_a`$ as in [`dyadic-seventh.md`](dyadic-seventh.md). Let $`M(D)`$ be the arithmetic mean of $`L'(E/K,\chi,1)`$ over primitive characters of $`\Gamma_a`$, and $`H`$ the absolute canonical height of the abscissa. Put $`\mathcal A_E=\int_{E(\mathbb C)}|\omega_E\wedge\bar\omega_E|`$. We prove
```math
\boxed{\displaystyle
     M(D)=\frac{5\deg\phi}{N+1}\mathcal A_E\log D+O(1),
       \qquad H(R)=\frac{80}{39}\log D+O(1).}                    \tag{1}
```
In particular $`H(R)/(a-1)\to(80/39)\log 2`$. The off-diagonal is a fixed bounded functional of successive powers of one $`L^2`$ contraction. No Ramanujan estimate at two, half-integral weight correspondence or decay of this operator is assumed. We give a separate constant term for the diagonal. The argument does not identify the bounded term in the full mean.

Use the Gross–Zagier normalization of [`dyadic-reflection.md`](dyadic-reflection.md) (8), the degree $`40`$ in [`dyadic-functions.md`](dyadic-functions.md) §2 and the Bessel expansion of [`dyadic-octic.md`](dyadic-octic.md). The classical analytic inputs here are the theta transformation formula, the Kronecker limit residue of the full level Eisenstein series, and elementary Mellin and Fourier analysis. We specify the analytic estimates in §4.

## 1. The operator

Put $`e(z)=\exp(2\pi i z)`$, $`\theta(z)=\sum_{x\in\mathbb Z}e(x^2z)`$, $`z=X+iy`$. For $`\gamma\in\Gamma_0(4)`$ with bottom row $`c,d`$, write
```math
\theta(\gamma z)=v_\theta(\gamma)(cz+d)^{1/2}\theta(z),\qquad
     v_\theta(\gamma)=\left(\frac c d\right)\varepsilon_d^{-1},
```
using the usual theta square root and $`\varepsilon_d=1,i`$ according as $`d\equiv1,3\bmod4`$. It suffices to use $`c>0`$ and translations. On $`\Gamma=\Gamma_0(4N)`$ use the Hilbert space of measurable functions with law
```math
F(\gamma z)=\overline{v_\theta(\gamma)}
          \frac{(cz+d)^{3/2}}{|cz+d|^{3/2}}F(z)
```
and finite squared norm on $`\Gamma\backslash\mathbb H`$ for $`d\mu=dX\,dy/y^2`$. Let
```math
U F(z)=\frac14\sum_{j=0}^3 F((z+j)/4),
                       \qquad V=\sqrt2\,U .
```
Then
```math
\|V F\|_2\le\|F\|_2 .                     \tag{2}
```

First $`U`$ preserves the law. Write $`g_jz=(z+j)/4`$. For $`\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$ we have $`g_j\gamma=\gamma' g_{j'}`$, with $`j'\bmod4`$ determined by $`b+jd\equiv(a+jc)j'\bmod4`$. The $`j'`$ permute the residues. The bottom row of $`\gamma'\in\Gamma`$ is $`4c,d-cj'`$, so the archimedean factors agree and
```math
v_\theta(\gamma')=v_\theta(\gamma)
```
since $`d-cj'\equiv d\bmod4`$ and the quadratic symbol of $`c`$ has conductor dividing $`c`$ when $`4\mid c,\ c>0`$.

Next $`F(z)`$ and $`F(z+1/2)`$ are orthogonal on a common finite cover. Indeed $`t:z\mapsto z+1/2`$ normalizes $`\Gamma`$ by the congruences on $`a,c,d`$. The product $`F(z)\overline{F(tz)}`$ transforms by a finite character on $`\Gamma`$, since the denominators of $`\gamma`$ at $`z`$ and $`t\gamma t^{-1}`$ at $`tz`$ agree. For $`\gamma=\left(\begin{smallmatrix}1&0\\4N&1\end{smallmatrix}\right)`$ the new bottom row is $`4N,1-2N`$, so the two theta multipliers are respectively $`1`$ and a purely imaginary number. The character is nontrivial. Its average on a cover killing the character is zero, by partitioning into translates of a fundamental domain.

Use normalized integrals on a common finite cover of $`\Gamma`$ by intersecting with the inverse images under the $`g_j`$ of the required finite-index subgroups. The matrices are rational, so this is possible. Under $`g_j`$ the domains map to fundamental domains of conjugate subgroups and hyperbolic area is preserved. Thus each $`F(g_j z)`$ has the same mean square as $`F`$, and the two pairs $`j,j+2`$, $`j=0,1`$, are orthogonal within each pair. Add the two pair sums by the triangle inequality and multiply by $`\sqrt2/4`$. This proves (2) after returning to the original norm.

The inequality holds for the whole stated Hilbert space. In particular
```math
\|F\|_2^2-\|V F\|_2^2
       =\frac18\left\|\sum_{j=0}^3(-1)^j F(g_jz)\right\|_2^2 ,
```
where the last squared modulus descends to the original quotient since $`j'`$ preserves parity up to a fixed flip. Equality holds exactly when the coefficients of $`F`$ at frequencies $`2\bmod4`$ vanish almost everywhere in $`y`$. This identity does not assert strict contraction on iterating.

## 2. All nonzero rows from one vector

Let $`f(z)=\sum_{n\ge1}a_n e(nz)`$ be the normalized newform of $`E`$. Put
```math
\begin{split}
    f_{\rm odd}(z)&=\sum_{n\ \mathrm{odd}}a_n e(nz)
                 = f(z)-a_2 f(2z)+2f(4z),\\
    F(z)&=y^{5/4} f_{\rm odd}(z)\overline{\theta(z)}.
 \end{split}
```
The Hecke recursion gives the first identity. This is a cusp form of weight two and level $`4N`$, so the displayed $`F`$ belongs to the space of §1 and decays at all cusps. Write $`\widehat G_n(y)=\int_0^1G(X+iy)e(-nX)\,dX`$. Then
```math
\widehat{V^{a-1} F}_n(y)=\sqrt D\,\widehat F_{D^2n}(y/D^2).
                                                                    \tag{3}
```

With $`\chi=\chi_{-4}`$ put
```math
E_1(t)=\int_t^\infty e^{-w}\frac{dw}{w},\qquad
    B(y)=\sum_{\substack{d>0\\(d,2N)=1}}
          \frac{\chi(d)}d E_1\left(\frac{\pi d^2}{16Ny}\right).
```
Here and below an exponential with negative real exponent uses the ordinary real exponential. Define
```math
\mathcal T(G)=8\pi\int_0^\infty B(y)y^{-5/4}
           \sum_{v\ge1}(-1)^v e^{-2\pi v^2 y}\widehat G_{v^2}(y)\,dy .
```
We claim the identity
```math
\begin{split}
 M(D)&=M_0(D)+\mathcal T(V^{a-1} F),\\
 M_0(D)&=4\sum_{\substack{x>0\ \mathrm{odd}\\ d>0,\ (d,2N)=1}}
   \frac{\chi(d)a_{x^2}}{d x^2}\,
            K_0\left(\frac{\pi d x}{D\sqrt N}\right).              \tag{4}
\end{split}
```

Indeed the primitive mean in [`dyadic-seventh.md`](dyadic-seventh.md) (2) at $`h=0`$ retains the signed second coordinates $`Dv`$, $`v\in\mathbb Z`$, with sign $`(-1)^v`$. For $`u=x^2+D^2v^2`$ its summand is
```math
4(-1)^v\frac{\chi(d)a_u}{d u}
                K_0\left(\frac{\pi d\sqrt u}{D\sqrt N}\right).
```
The row $`v=0`$ is $`M_0(D)`$. For the others apply
```math
\frac4u K_0(2\sqrt{Au})=
              2\int_0^\infty e^{-t u} E_1(A/t)\,dt ,
        \qquad A=\frac{\pi^2 d^2}{4D^2N}.
```
This follows by integrating the usual exponential integral for $`K_0`$. For $`n=D^2v^2`$, extracting a Fourier coefficient gives
```math
\sum_{x>0\ \mathrm{odd}} a_{x^2+n}e^{-t(x^2+n)}
     =\frac12 e^{-tn/2}(t/(4\pi))^{-5/4}\widehat F_n(t/(4\pi)).
```
The restriction to odd $`x`$ follows since $`n`$ is even, and the half comes from the two signs of $`x`$. Now put $`t=4\pi y/D^2`$ and use (3). The scale $`D^{1/2}`$ from the Jacobian and weight is exactly the factor in (3). Combining $`v,-v`$ gives (4). For fixed $`D`$ all these substitutions are justified by absolute convergence using the exponential tail of $`K_0`$ and $`|a_u|\le d_2(u)\sqrt u`$.

## 3. Boundedness of the fixed functional

We give a bound with an explicit integral constant, useful also after any fixed number of applications of $`V`$. For $`Y>0`$ the multiplicity of the strip $`0\le X<1,\ y\ge Y`$ over $`\Gamma\backslash\mathbb H`$ is at most
```math
M_Y=\max(1,\pi/(4N Y)).
```
It is one or less if $`Y>1/(4N)`$. In fact the contributing bottom rows $`(c,d)`$ are primitive up to sign with $`4N\mid c`$, and the vectors $`(cz+d)/\sqrt y`$ at a fixed $`z`$ have length at most $`Y^{-1/2}`$. The absolute determinant of two distinct vectors is at least $`4N`$. Thus distinct lines have angular separation at least $`4NY`$ on a circle of length $`\pi`$, and cannot occur together when $`4NY>1`$.

Define $`Y_0=1/(4N)`$, $`I_*=(Y_0,\infty)`$, $`I_j=(2^{-j-1}Y_0,2^{-j}Y_0]`$ for $`j\ge0`$, and
```math
J(I)=\int_I y^{-1/2} E_1\left(\frac{\pi}{16Ny}\right)^2
                                   \sum_{v\ge1} e^{-4\pi v^2y}\,dy .
```
The alternating sum defining $`B`$ before omitting multiples of $`N`$ lies between zero and its first term. The omitted sum is $`1/N`$ times the same function at $`y/N^2`$, since $`\chi(N)=1`$. In particular $`|B(y)|\le E_1(\pi/(16Ny))`$. Bessel's inequality for the distinct frequencies $`v^2`$, followed by Cauchy–Schwarz on each strip with $`dy/y^2`$, proves
```math
\begin{split}
   |\mathcal T(G)|&\le C_N\|G\|_2,\\
   C_N&=8\pi\left(\sqrt{J(I_*)}
           +\sum_{j\ge0}\sqrt{\pi 2^{j+1}J(I_j)}\right)<\infty.     \tag{5}
 \end{split}
```
Indeed $`\sum_{v\ge1}e^{-4\pi v^2y}\le1/(4\sqrt y)`$ and $`E_1(u)\le e^{-u}/u`$ give exponential decay in $`2^j`$ in the sum. At infinity the Gaussian sum decays exponentially while $`E_1(\pi/(16Ny))=O(1+\log y)`$. This proves the uniform bound for the off-diagonal in (4).

More generally, for $`i,j\ge0,\ i+j\le a-1`$, its absolute value is at most
```math
\|\mathcal T V^j\|\ \|V^i F\|_2 .                \tag{6}
```
This bound permits one to work at fixed small exponents. It does not require that either norm tend to zero.

## 4. The diagonal

For $`\Re s>1`$ put
```math
A(s)=\sum_{x>0\ {\rm odd}}a_{x^2}x^{-2s},\qquad
 R_f(s)=\sum_{n\ge1}|a_n|^2 n^{-s-1},\qquad
 L_N(s)=(1-N^{-s})L(s,\chi).
```
With $`u=2s-1`$, the Euler identity we need is
```math
A(s)=
     \frac{R_f(u)}{\zeta(u)(1-N^{-u})}
                  \frac{1+2^{-2u}}{1+2^{-u}} .                    \tag{7}
```
At a good prime $`p`$, let $`\alpha,\beta`$ be the roots for trace $`a_p/\sqrt p`$ and product 1. The generating function of $`a_{p^{2j}}/p^j`$ is $`(1+t)/((1-\alpha^2 t)(1-\beta^2 t))`$, and that of $`a_{p^j}^2/p^j`$ has one extra factor $`1/(1-t)`$. For $`A(s)`$ the local variable is $`t=p^{1-2s}=p^{-u}`$, since its term is $`(a_{p^{2j}}/p^j)p^{j-2js}`$. At $`p=N`$ the two series agree since $`a_N=1`$. At two the first is $`(1+t)/(1+t^2)`$, removed since $`x`$ is odd. These are identities from the Hecke recursion.

Here are details giving the required boundary control without a zero-free region theorem. Let $`\mathcal E(z,s)`$ be the level-one Eisenstein series, the sum of $`y^s/|cz+d|^{2s}`$ over primitive pairs modulo simultaneous sign. Its level-$`N`$ analogue at infinity, restricting to $`N\mid c`$, is
```math
\mathcal E_N(z,s)=
            \frac{N^s\mathcal E(Nz,s)-\mathcal E(z,s)}
                       {N^{2s}-1}.
```
This follows by splitting according to $`N\mid d`$ in the first sum on the right. Unfolding for $`\Re s>1`$ gives
```math
\frac{\Gamma(s+1)}{(4\pi)^{s+1}} R_f(s)
          =\int_{\Gamma_0(N)\backslash\mathbb H}
                    y^2|f(z)|^2\mathcal E_N(z,s)\,d\mu(z).        \tag{8}
```

For clarity, $`2\zeta(2s)\mathcal E(z,s)`$ is the sum over all nonzero vectors of the covolume-one lattice $`(\mathbb Z z+\mathbb Z)/\sqrt y`$ of their squared lengths to power $`-s`$. The number of vectors of squared length at most $`T\ge1`$ is $`\pi T+O_z(\sqrt T+1)`$, by tiling with fundamental parallelograms. The constant grows at most polynomially in $`1+|z|+1/y`$, by bounding the diameter by $`(1+|z|)/\sqrt y`$. The smallest squared length is at least $`\min(y,1/y)`$ by separating the two cases $`c=0,\ c\ne0`$. Partial summation from $`T=1`$ therefore gives a continuation past $`\Re s=1`$, with pole term $`\pi s/(s-1)`$ for this lattice series and polynomial growth on $`1\le\Re s\le2,\ |\Im s|\ge1`$, retaining polynomial dependence on $`z`$. Apply the estimates also at $`Nz`$. On finitely many translates of the usual level-one domain, the polynomial factors in the two arguments have at most polynomial growth in the original height, and the cusp form decays exponentially after the weight is included.

Thus the right side of (8) has polynomial growth on the same strip away from the pole, and its residue at one is $`3(f,f)/(\pi(N+1))`$ since $`\pi/(2\zeta(2))=3/\pi`$. Here $`(f,f)`$ is the unnormalized Petersson integral at level $`N`$. Consequently
```math
\operatorname{res}_{s=1}R_f(s)=\frac{48\pi}{N+1}(f,f),
               \qquad 8\pi^2(f,f)=\deg\phi\,\mathcal A_E.           \tag{9}
```
The latter equality is from the pullback of the minimal differential, as in [`dyadic-reflection.md`](dyadic-reflection.md).

For $`\sigma>1`$,
```math
|\zeta(\sigma)|^3 |\zeta(\sigma+it)|^4
                               |\zeta(\sigma+2it)|\ge1
```
by $`3+4\cos u+\cos(2u)\ge0`$ in the logarithmic Euler product. In particular $`\zeta(1+it)\ne0`$ for $`t\ne0`$, since any zero would give a vanishing limit of the product. For $`1\le\sigma\le2,\ |t|\ge1`$ put $`X=\lfloor |t|\rfloor`$, $`L=\log(2+|t|)`$. Partial summation from $`X`$ using the bounded floor-function error gives
```math
\zeta(s)=\sum_{n\le X}n^{-s}+\frac{X^{1-s}}{s-1}
                                  +O(|s|X^{-\sigma}).
```
The error after a derivative is $`O(|s|X^{-\sigma}L)`$ by the same integral. Consequently $`\zeta=O(L),\ \zeta'=O(L^2)`$. The same bounds hold for $`L(s,\chi)`$ and its derivative by using the bounded partial character sums, without the pole term. Put $`v=L^{-12}`$. For $`\sigma\ge1+v`$ in the strip the product inequality gives
```math
|\zeta(\sigma+it)|\gg v^{3/4} L^{-1/4}.
```
The remaining horizontal segment costs $`O(vL^2)`$ by the derivative bound, smaller than the displayed lower bound for sufficiently large $`|t|`$. Thus $`1/\zeta`$ and its derivative are bounded by fixed powers of $`L`$ in this strip.

Now write $`B_0(w)=A(1+w)L_N(1+2w)`$, analytic at $`w=0`$ by (7)–(9). Mellin inversion of the Bessel function gives
```math
M_0(D)=\frac1{2\pi i}\int_{\Re w=1/2}
          2\Gamma(w)^2 B_0(w)
                    \left(\frac{2D\sqrt N}{\pi}\right)^{2w}dw .
```
For $`0\le\Re w\le1/2,\ |t|=|\Im w|\ge1`$ we have
```math
\left|\frac{\Gamma(w)^2}{\Gamma(2w+2)}\right|\ll |t|^{-5/2}
```
by Stirling's formula. The integral in (8) at $`s=1+2w`$ is $`O(1+|t|)`$ by the disk estimate above, since the integral of the counting error carries a single factor $`s`$, and $`1/\zeta(2s)`$ is bounded by absolute convergence. Thus (7) and (8) give $`2\Gamma(w)^2 B_0(w)\ll |t|^{-3/2}\log^C(2+|t|)`$ for some constant $`C`$. To pass to the boundary line, subtract
```math
e^{w^2}\left(\frac{2 B_0(0)}{w^2}
            +\frac{2B_0'(0)-4\gamma B_0(0)}w\right)
```
from $`2\Gamma(w)^2 B_0(w)`$, with $`\gamma`$ Euler's constant. The remainder has an integrable boundary value and its integral with the last power tends to zero by the Riemann–Lebesgue lemma. For the subtracted function move the contour to $`\Re w=-1/2`$ and take the residue. The result is
```math
M_0(D)= 4 B_0(0)\log\!\left(\frac{2D\sqrt N}{\pi}\right)
            +2 B_0'(0)-4\gamma B_0(0)+o(1).
```
Finally $`L(1,\chi)=\pi/4`$, and (7)–(9) give $`B_0(0)=5\deg\phi\,\mathcal A_E/(4(N+1))`$. This proves the first part of (1) by (4)–(5). The second follows from $`H(R)=4M(D)/\mathcal A_E`$.

## 5. Transfer for rotations of growing order

For $`r\bmod D`$ odd write $`L_r=L'(E/K,\chi_r,1)`$ with $`\chi_r(\sigma)=e(r/D)`$. Put
```math
A_D(u)=\frac{2}{D}\sum_{r\ \mathrm{odd}\bmod D}
                                  L_r \cos(2\pi ru/D).
```
For $`b=2^e\ge8,\ b^2\le2D`$, we claim
```math
\begin{split}
   \max_{w\ \mathrm{odd}\bmod b} |A_D(wD/b)| &\ll b^{5/4},\\
   \frac1{\varphi(b)}
      \sum_{w\ \mathrm{odd}\bmod b}|A_D(wD/b)|^2 &\ll b^{3/2}.
 \end{split}                                                       \tag{10}
```
All implied constants are independent of $`b,D`$. At $`b=4`$ the cosine is zero.

Put $`Q=2D/b,\ P=D/b`$. Then $`Q`$ is divisible by $`b`$. For the CM slope law $`(s+t)/(1-st)\bmod 2D`$ in [`dyadic-tower.md`](dyadic-tower.md) §1, the order-$`b`$ subgroup consists exactly of slopes divisible by $`Q`$, by the valuation on doubling. On these slopes the law is addition since $`Q^3`$ is divisible by $`2D`$. Let $`Q\rho`$ be the slope of $`\sigma^P`$, with $`\rho`$ odd modulo $`b`$.

Consider a Gaussian generator $`x+iy'`$ with $`x>0`$ odd and $`y'`$ even of either sign. The primitive projection with cosine for $`u=wP`$ retains just $`y'=Qv`$ with $`v`$ odd. Indeed for the exponent $`j`$ of the corresponding ideal the projection is half the sum of the ordinary primitive averages at $`j\pm wP`$. These are supported at $`0,D/2\bmod D`$, with signs $`+,-`$ respectively. When $`Q\mid y'`$ we have $`j/P\equiv v/(\rho x)\bmod b`$, up to inversion convention. Thus the weight in the sum for $`A_D(wP)`$ is
```math
\frac12\sum_{\delta=\pm1}
       \left(\mathbf1_{v/(\rho x)=\delta w}
                 -\mathbf1_{v/(\rho x)=\delta w+b/2}\right)
      =\frac2{\varphi(b)}
          \sum_{\substack{\eta\bmod b\\\mathrm{even,\ primitive}}}
             \eta(v)\overline{\eta(\rho w)}\,\overline{\eta(x)},     \tag{11}
```
where congruences are modulo $`b`$. This is finite character orthogonality, since primitivity here means $`\eta(1+b/2)=-1`$. There is no $`v=0`$ contribution.

For each character in (11) define
```math
\theta_\eta(z)=\sum_{x\in\mathbb Z}\eta(x)e(x^2 z),\qquad
      F_\eta(z)=y^{5/4} f_{\rm odd}(z)\overline{\theta_\eta(z)} .
```
Repeat §2 with $`t=4\pi y/Q^2`$. Writing $`m=\log_2 Q`$, this gives
```math
A_D(wP)=\frac{2}{\varphi(b)}
           \sum_\eta\overline{\eta(\rho w)}\
                         \mathcal T_\eta(V^m F_\eta),               \tag{12}
```
where $`\mathcal T_\eta`$ is $`\mathcal T`$ of §2 with $`(-1)^v`$ replaced by $`\eta(v)`$, and $`\pi d^2/(16Ny)`$ in $`B(y)`$ replaced by $`\pi d^2/(4Nb^2y)`$. We next prove
```math
|\mathcal T_\eta(V^m F_\eta)|\ll b^{5/4}.  \tag{13}
```
This implies (10) by the triangle inequality and orthogonality in $`w`$, respectively.

### 5.1. A bounded normalized starting norm

Use the law of §1 with the extra multiplier $`\overline{\eta(d)}`$ on $`\Gamma_0(L)`$, initially $`L=4Nb^2`$. This is the law of $`F_\eta`$. For the theta transformation, when $`4b^2\mid c>0`$ group the series at $`\gamma z`$ by $`x\bmod c`$ and use Poisson summation. The Gauss sum at frequency $`l`$ has terms
```math
\eta(x)e((a x^2+l x)/c).
```
Odd $`l`$ give zero by translation by $`c/2`$. For $`l=2n`$, complete the square by $`s=x+dn`$. Average over translations of $`s`$ by multiples of $`c/(2b)`$. These preserve $`\eta(s-dn)`$, and the phases average to zero unless $`b\mid s`$, since $`4b^2\mid c`$ and $`a`$ is odd. On the remaining terms the character is $`\eta(d)\eta(n)`$ by evenness. The same averaging without the character gives the original Gauss sum for $`\theta`$. Thus the result is the theta law with the extra multiplier $`\eta(d)`$, as asserted.

Write $`\|\cdot\|_{\rm av}`$ for the square root of the mean square on the indicated quotient. Then
```math
\|F_\eta\|_{\rm av}
                        \le 2^{-1/2}\sup_{z\in\mathbb H} y |f_{\rm odd}(z)|.
                                                                    \tag{14}
```
The supremum is finite by cuspidality. To see (14), unfold $`y^{1/2}|\theta_\eta|^2`$ against the ordinary Eisenstein series at infinity of $`\Gamma_0(L)`$ for real $`s>1`$. The integral is
```math
\frac{4\Gamma(s-1/2)}{(4\pi)^{s-1/2}}
                       (1-2^{1-2s})\zeta(2s-1).
```
Both signs of each odd $`x`$ are included. The residue at $`s=1`$ is $`1/2`$. The Eisenstein series has pointwise residue the reciprocal area. Indeed primitive bottom rows with $`L\mid c`$ have density
```math
\frac1L\sum_{j\ge1}\frac{\mu(j)(L,j)}{j^2}
         =\frac{1}{\zeta(2)L\prod_{p\mid L}(1+1/p)}
```
among lattice vectors by Möbius inversion of the disk count in §4. Here $`\mu(j)`$ denotes the Möbius function. The disk count error is $`O_{z,L}(\sqrt T\log(2T))`$, by summing the individual errors up to $`j=O_z(\sqrt T)`$. Divide by two for sign, as in §4. Fatou's lemma after multiplying the positive integrand by $`s-1`$ now gives (14).

### 5.2. Lowering the level

If $`4N\mid L',\ b\mid L'`$, and $`L\mid4L'`$, then $`U`$ maps the law at level $`L`$ to the law at $`L'`$. In the calculation of §1 the new lower row is $`4c,d-cj'`$, and the character of the new second entry equals $`\eta(d)`$. During this step the normalized norm does not increase under $`U`$, by the triangle inequality on a common cover. Use
```math
j_0=\lceil\log_4(4b)\rceil
```
steps to reach level $`bN`$, dividing the power of two in the level by four at each step down to that minimum. These applications of $`V`$ cost at most $`2^{j_0/2}\ll b^{1/4}`$ in normalized norm. We have $`m\ge e\ge j_0`$.

If $`b\ge16`$, $`V`$ is a contraction at level $`bN`$. Use the half-shift proof of §1 with $`c=bN,\ d=1`$. The theta multiplier is unchanged when the lower row becomes $`bN,1-bN/2`$, since the second entry is $`1\bmod8`$ and $`1\bmod N`$. The primitive character contributes $`-1`$. Thus the same orthogonality applies.

If $`b=8`$ the even primitive character is $`\eta(d)=(2/d)`$, and the preceding argument at level $`8N`$ cannot be used. Put $`S G(z)=(G(z/2)+G((z+1)/2))/2`$. This maps the law at level $`8N`$ with $`\overline\eta`$ to the law at level $`4N`$ without the extra character, and conversely from the latter to the former. Indeed the denominator change now gives $`2c,d-cj'`$, so the extra factor in the theta symbol is $`(2/(d-cj'))`$. It either cancels the input character or equals $`(2/d)`$ when $`8N\mid c`$. The normalized norms for $`S`$ are at most one. As $`V=\sqrt2 S^2`$, for $`k\ge1`$ write $`V^k=\sqrt2 S V^{k-1}S`$ and use (2) between the two applications of $`S`$. This costs only the fixed factor $`\sqrt2`$.

In all cases $`\|V^m F_\eta\|_{\rm av}\ll b^{1/4}`$ at level $`bN`$.

### 5.3. The varying functional

The ordinary norm of $`\mathcal T_\eta`$ as a functional at level $`bN`$ is $`O(\sqrt b)`$. Indeed in (5) take $`Y_0=1/(bN)`$, replacing the $`E_1`$ argument by $`\pi/(4Nb^2 y)`$. On $`I_*`$ the integral is $`O(1+\log^3 b)`$. From $`Y_0`$ to 1 use $`\sum_{v\ge1}e^{-4\pi v^2 y}\le1/(4\sqrt y)`$ and $`E_1(t)=O(1+|\log t|)`$ near zero. Above 1 use the exponential Gaussian bound. On $`I_j`$ the integral is $`O(E_1(\pi 2^j/(4b))^2)`$. Thus the remaining sum in (5) is
```math
\ll \sum_{j\ge0}2^{j/2} E_1(\pi 2^j/(4b))
            \ll \sqrt b
```
by taking $`j=e+s`$ and using the logarithmic and exponential bounds in the two directions. Since the quotient has area $`O(b)`$, the functional is $`O(b)`$ on the normalized unit ball. This proves (13), hence (10).

## 6. Simultaneous character blocks

Let $`b=4g`$ be a power of two with $`b^2\le 2D`$. Average $`L_r`$ over each fixed odd class $`r\bmod b`$, writing $`m_r`$ for the resulting class average. Because $`L_{-r}=L_r`$, each pair gives the same average and their geometric mean $`M_g`$ is as in [`dyadic-eighth.md`](dyadic-eighth.md) §3. By inversion on the $`b/2`$ odd residues,
```math
m_r=M(D)+\sum_{j=1}^{b/2-1} A_D(jD/b)e(-rj/b).
```
Here the complex Fourier coefficients are real by inverse symmetry. Group the terms by order $`b'\mid b`$ of the rotation. For $`b'\ge8`$, (10) bounds the sum of squares at this order by $`O((b')^{5/2})`$. The order-four terms vanish and the order-two term is outside the sum. Parseval and then Cauchy–Schwarz give
```math
\frac{2}{b}\sum_{r\ {\rm odd}\bmod b}|m_r-M(D)|^2\ll b^{5/2},
         \qquad \max_r|m_r-M(D)|\ll b^{7/4}.                       \tag{15}
```
Consequently for $`b=o(a^{4/7})`$,
```math
0\le M(D)-M_g\ll \frac{b^{5/2}}{a},\qquad
             \left(\frac{M_g}{M(D)}\right)^g=1+o(1).               \tag{16}
```
Indeed $`M(D)\asymp a`$ by (1). For all sufficiently large $`a`$ the relative deviations are at most $`1/2`$, so expand the logarithm with quadratic error. The linear terms sum to zero. The logarithm of the last ratio to power $`g`$ is $`O(b^{7/2}/a^2)`$. Thus in this range the determinant of the rank-$`g`$ orbit in [`dyadic-eighth.md`](dyadic-eighth.md) §4 is asymptotic to
```math
2^{g-1}\left(\frac{4M(D)}{\mathcal A_E}\right)^g
```
for the corresponding orbit of $`R`$ under $`\mathbb Z[\sigma^{D/b}+\sigma^{-D/b}]`$. This is a Gram determinant. In particular replacing $`M(D)`$ by its leading term of (1) is also allowed, as $`g=o(a)`$. The argument gives no such replacement for the entire primitive rank $`D/4`$.

## 7. The height kernel of two tower points

Write $`D_j=2^{j-1},\ R_j=\sigma_j^{D_j/4}(1-\epsilon_j)Y_j`$ for $`j\ge3`$. Use the absolute height pairing $`B_{\rm abs}`$ as in [`dyadic-minimum.md`](dyadic-minimum.md). Define
```math
F_0=1,\qquad F_1=-2/3,\qquad
                     2F_{j+2}=-2F_{j+1}-F_j.
```
These are precisely the normalized spherical coefficients at two in the local calculation of [`dyadic-reflection.md`](dyadic-reflection.md). For $`n\ge3,\ s\ge0`$, let $`\gamma`$ be a rotation of order $`2^k`$ at layer $`n`$, with $`2^{2k}\le2D_n`$. Then
```math
\boxed{\displaystyle
     B_{\rm abs}(Y_{n+s},\gamma Y_n)=
          \frac{16}{13} F_{s+2k}\log D_n
              + O\!\left(2^{-s/2}2^{5k/4}\right).}                 \tag{17}
```
The constant is independent of $`n,s,k`$. In particular $`H(Y_n)=(16/13)\log D_n+O(1)`$, and the limiting normalized correlation at fixed $`s,k`$ is $`F_{s+2k}`$.

To prove the formula put $`Z_j=(1-\epsilon_j)Y_j/2`$ for $`j\ge3`$, working in the rational point space. By orthogonality, (8) of [`dyadic-reflection.md`](dyadic-reflection.md) gives
```math
B_{\rm abs}(Z_j,\sigma_j^u Z_j)=A_{D_j}(u)/\mathcal A_E .
```
In particular this is $`H(R_j)/4`$ at the identity and its negative at the order-two element. At order four it is zero. Define
```math
t_0=1,\quad t_1=-1,\qquad t_{i+2}=-t_{i+1}-t_i/2 .
```
The Hecke norm relation of [`dyadic-tower.md`](dyadic-tower.md) gives $`Y_j=Z_j-Y_{j-1}-Y_{j-2}/2`$ for $`j\ge3`$. Consequently
```math
Y_n=\sum_{i=0}^{n-3}t_i Z_{n-i}+E_n ,
                 \qquad E_n\in E(H_2)\otimes\mathbb Q,\qquad
                 H(E_n)=O(2^{-n}).
```
Indeed the first four $`t_i`$ are $`1,-1,1/2,0`$ and $`t_{i+4}=-t_i/4`$. The contributions from the two fixed initial levels obey the same recurrence. The distinct summands, also after any rotations, are orthogonal by their disjoint character orders.

On the term $`Z_{n-i}`$ the rotation has order $`2^{\max(0,k-i)}`$. The size condition of (10) persists whenever the order is at least eight. Use (10) on these terms and (1) on the identity and order-two terms, replacing $`\log D_{n-i}`$ by $`\log D_n`$ at cost $`O(i)`$. The error after summing is $`O(2^{-s/2}2^{5k/4})`$ since $`|t_{s+i}t_i|\ll 2^{-s/2-i}`$. Extending the main sum to infinity costs at most $`O(2^{-s/2}2^{-n}\log D_n)`$. Putting $`t_{-1}=0`$, we obtain the main term
```math
\frac{20}{39}\log D_n
           \left(\sum_{i\ge k}t_{s+i}t_i-t_{s+k-1}t_{k-1}\right),
```
where the last product is taken as zero when $`k=0`$.

The parenthesis equals $`(12/5)F_{s+2k}`$. To check this divide by $`\sum_{i\ge0}t_i^2=12/5`$. At $`s=0,1`$ and $`k=0,1,2,3`$ the two rows are respectively
```math
(1,1/6,-1/4,-1/24),\qquad
         (-2/3,1/6,1/6,-1/24).
```
These follow by summing a geometric series of ratio $`1/16`$. Increasing $`k`$ by four multiplies both sides by $`1/16`$, including the step from $`k=0`$ because $`t_3=0`$. For fixed $`k`$ both sides obey the same recurrence in $`s`$. This proves (17).

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
