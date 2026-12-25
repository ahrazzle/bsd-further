# A cuspidal logarithmic expansion for the real rank-two coefficient

Consider
```math
E:y^2=x(x-10)(x-17),\qquad N=19040,\qquad
      P=(1,12),\quad Q=(8,12).
```
Write $`f(z)=\sum a_n e^{2\pi i n z}`$ for the normalized newform and $`\Omega_E`$ for the full real period. Let $`R_E`$ be the regulator in the basis $`P,Q`$ with the full abscissa height. This note gives a direct analytic expression for $`L''(E,1)/(2\Omega_E)`$ in terms of logarithms of **positive rational numbers**. It also gives an exact comparison test against the determinant of rational point heights.

The starting two-parameter Eisenstein integral is the one considered in [the earlier Eisenstein calculation](../earlier/eisenstein.md). We give the normalization below. The main changes are to remove all cusp growth before projecting, to express the projection by ordinary convergent integrals with a quantitative remainder, and to determine the rational scale on this curve.

Use $`\chi=(\frac{-3}{\cdot})`$, $`M=3,\ p=13,\ q=19,\ L=MNpq`$. There is a rational linear functional $`\mathcal T`$ on weight-two cusp forms of level $`L`$, specified in §5, and a cusp form $`h`$ with coefficients given by (12) below such that
```math
\mathcal T(h)
                       =\frac43\,\frac{L''(E,1)}{2\Omega_E}.          \tag{1}
```
In particular the proposed real comparison $`L''(E,1)/2=\Omega_E R_E`$ is equivalent to $`\mathcal T(h)=4R_E/3`$. Each coefficient of $`h`$ is a limit of finite quadratic expressions in logarithms of rationals. At cutoff $`U`$ the arguments have numerators and denominators of polynomial size in $`U`$, and the error for a fixed coefficient is $`O_\epsilon(U^{-1/4+\epsilon})`$. No period or gamma constant occurs in those expressions. The proof does not derive the missing equality with $`R_E`$.

The external elliptic inputs are modularity, the rank and period facts specified in §§5–6, and the order at least two at the center as in [`cassels-full-analytic.md`](cassels-full-analytic.md). The analytic argument uses the classical prime-to-level Hecke identities, the Weil bound for ordinary Kloosterman sums, and the standard rational structure, multiplicity one and Sturm bound for holomorphic cusp forms. The computation of the scale is replayable with [`marked-eisenstein.py`](../checks/marked-eisenstein.py).

## 1. Two weight-one families

The construction through §5 works also with an odd primitive quadratic character of negative fundamental discriminant $`-M`$, $`M>1,\ (M,N)=1`$, and distinct auxiliary primes $`p,q\nmid MN`$ with $`\chi(p)=\chi(q)=1`$. Use $`z=x+iy`$, $`\mathrm e(z)=e^{2\pi i z}`$, $`V_d F(z)=F(dz)`$. Write
```math
\begin{aligned}
 A_t(z)&=\frac12\sum_{\substack{(m,n)\ne(0,0)\\ M\mid m}}
           \frac{\chi(n)y^t}{(mz+n)|mz+n|^{2t}},\\
 B_s(z)&=\frac12\sum_{\substack{(m,n)\ne(0,0)\\ MN\mid m,\ (n,N)=1}}
           \frac{\chi(n)y^s}{(mz+n)|mz+n|^{2s}}\\
       &= N^{-s}\sum_{d\mid N}\mu(d)\chi(d)d^{-1-s}V_{N/d}A_s(z).
 \end{aligned}                                                       \tag{2}
```
Both have weight one and character $`\chi`$, first in the half-plane of absolute convergence and then by continuation. The last formula follows by removing multiples of divisors of $`N`$.

Use unnormalized integration over the level quotient. The weight-two pairing is linear in its first entry and uses $`dx\,dy`$. Then
```math
\begin{aligned}
 I(s,t)&=\langle A_t B_s,f\rangle_{MN}\\
 &=\frac{(4\pi)^{-s}}{2\sqrt M}
         \left(\frac{\pi}{M^2}\right)^t
         \frac{\Gamma(1+s+t)\Gamma(1+s-t)}
              {\Gamma(1+s)\Gamma(1+t)}
        L(E,1+s+t)L(E\otimes\chi,1+s-t).                             \tag{3}
 \end{aligned}
```
For the computation, write $`C=2\pi/\sqrt M`$. Poisson summation on the $`n`$-variable gives the positive Fourier mode of $`A_t`$ at index $`j>0`$, with the factor $`\mathrm e(jz)`$ suppressed,
```math
\frac{C(2\pi/M)^{2t} y^t}{\Gamma(1+t)\Gamma(t)}
       \sum_{\ell\mid j}\ell^{-2t}\chi(j/\ell)
       \int_0^\infty(v+j)^t v^{t-1}e^{-4\pi vy}\,dv .                 \tag{4}
```
Indeed the transform uses
$`(x+iy)^{-1}|x+iy|^{-2t}=-i(y-ix)^{-1-t}(y+ix)^{-t}`$,
the two Laplace integrals for the powers, and the Gauss sum $`i\sqrt M`$. The opposite mode has the opposite sign, the exponents inside the integral interchanged, and the factor $`e^{-2\pi j y}\mathrm e(-jx)`$. The constant is $`L(\chi,1+2t)y^t`$. Splitting off the value at $`v=0`$ of $`(v+j)^t`$ in (4) continues the integral after division by $`\Gamma(t)`$ to a neighborhood of zero. At other cusps the same Fourier transform applies to periodic residue coefficients, with nonzero frequencies in a fixed rational lattice. The zero modes are described in §2. The nonzero modes and their parameter derivatives decay exponentially at the cusps, locally uniformly near zero. This follows from the exponential factor in the transform and polynomial bounds on the divisor sums and on the subtracted integrals. In particular the pairing against a cusp form allows differentiation.

Unfold $`B_s`$ after extracting $`L^{(N)}(\chi,1+2s)`$ from the common divisor of its two indices, where the superscript removes the Euler factors at $`N`$. Integrating in $`y`$ first gives
$`\Gamma(1+s+t)(4\pi)^{-1-s-t}(v+j)^{-1-s-t}`$.
The remaining integral is $`j^{-1-s+t}\Gamma(t)\Gamma(1+s-t)/\Gamma(1+s)`$. The Fourier Dirichlet sum is
```math
\sum_{a,b\ge1}\frac{a_{ab}\chi(a)}
                           {a^{1+s-t}b^{1+s+t}}
        =\frac{L(E,1+s+t)L(E\otimes\chi,1+s-t)}
                   {L^{(N)}(\chi,1+2s)}
```
by the Hecke recurrences including the degree at most one factors at the bad primes. This proves (3), initially with $`\Re t>1/2`$ and $`\Re s`$ sufficiently large and then by continuation. When $`L(E,1)=L'(E,1)=0`$, the mixed derivative at the origin is
```math
I_{st}(0,0)=
                       \frac{L''(E,1)L(E\otimes\chi,1)}{2\sqrt M}.    \tag{5}
```

## 2. Separating the two cusp supports

Define
```math
\begin{aligned}
       \widetilde A_t&=(1-p^{1+t}V_p)(1-q^tV_q) A_t,\\
       \widetilde B_s&=(1-p^{-s}V_p)(1-q^{1-s}V_q) B_s .
  \end{aligned}                                                       \tag{6}
```
At each cusp one of these families has identically zero constant term as a function of its parameter.

Here are the details. At a cusp represented by $`\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\operatorname{SL}_2(\mathbb Z)`$, the constant term of $`A_t|_1\gamma`$ has a possible $`y^t`$ term only for $`M\mid c`$, and a possible $`y^{-t}`$ term only for $`(c,M)=1`$. For the first term use $`u=ma+nc=0`$ in (2). The coefficient is $`\chi(a)L(\chi,1+2t)`$ in the indicated case. For $`u\ne0`$, averaging the other coordinate $`v=mb+nd`$ modulo $`M`$ gives $`M^{-1}\sum_{nc\equiv u\bmod M}\chi(n)`$. If $`(c,M)>1`$ it vanishes by primitivity, by summing over the kernel of reduction of units modulo $`M/(c,M)`$. For $`(c,M)=1`$ the result is $`M^{-1}\chi(u)\chi(c)`$. Integration on the real line then gives the coefficient
```math
-\frac{i\sqrt\pi}{M}\,
             \frac{\Gamma(t+1/2)}{\Gamma(1+t)}
                   \chi(c)L(\chi,2t)
```
of $`y^{-t}`$. Both expressions are regular at zero.

For a dilate by $`b_0`$ prime to $`M`$, put $`g_0=(b_0,c)`$. In splitting $`\operatorname{diag}(b_0,1)\gamma`$ into an integral determinant-one matrix followed by an upper triangular matrix, the new first column is $`(b_0a/g_0,c/g_0)^t`$. The weight-one multiplier for the dilated function is $`g_0/b_0`$ and the new imaginary part is $`g_0^2 y/b_0`$. Thus the same alternatives hold for every dilate in (2). Upon adjoining a prime $`l=p,q`$ not already in the dilate, the multiplier of the $`y^u`$ term, $`u=t`$ or $`-t`$, is $`l^u`$ for $`l\mid c`$ and $`l^{-1-u}`$ otherwise, since $`\chi(l)=1`$. In the first cusp type in (6), the $`p`$ factor kills the $`A`$ constant when $`p\nmid c`$ and the $`B`$ constant when $`p\mid c`$. In the second type, the $`q`$ factor kills the $`A`$ constant when $`q\mid c`$ and the $`B`$ constant when $`q\nmid c`$. This proves the assertion, including for all parameter derivatives.

The pairing of (6) stays nonzero to the required order. At a newly adjoined prime $`l`$ the four products $`A B,(V_l A)B,A(V_l B),V_l(AB)`$ change the old pairing by the respective factors
```math
l+1,\quad l^t+l^{-t},\quad l^s+l^{-s},\quad a_l/l .
```
For the middle two use the trace of $`V_l`$ at weight one, the Hecke operator $`T_l`$, with the character in the trace paired with that of the undilated factor. Its eigenvalue follows either from the lattice sum (2) or its Hecke recurrence. For the last use the weight-two trace $`T_l/l`$ and self-adjointness against $`f`$. These trace identities follow by decomposing the degree $`l+1`$ double coset into the dilation and the $`l`$ translates of inverse dilation, with the weight factors. Dilates at the other prime commute with these operators. Thus the new pairing equals $`I(s,t)`$ times a regular factor whose value at zero is
```math
Z=\prod_{l=p,q}(a_l-l-1)
                       =\#E(\mathbb F_p)\#E(\mathbb F_q).
```

Put $`\kappa=\log(\pi/M^2)+\gamma_{\rm Euler}`$ and define
```math
X=C^{-1}(\partial_t-\kappa)\widetilde A_t|_{t=0},\quad
       Y=C^{-1}(\partial_s-\kappa)\widetilde B_s|_{s=0},\quad F=XY .
```
This smooth weight-two function, with all its invariant derivatives, decays rapidly at every cusp. Since the lower Taylor coefficients in (3) vanish, (5) gives
```math
\langle F,f\rangle_L
                  =\frac{\sqrt M\,Z}{8\pi^2}
                        L''(E,1)L(E\otimes\chi,1).                   \tag{7}
```

## 3. A projection without a cusp subtraction

Let $`h`$ be the Petersson projection of $`F`$ to the space of holomorphic cusp forms of weight two and level $`L`$. Denote its $`n`$-th coefficient by $`h_n`$, and put $`F_n(y)=\int_0^1 F(x+iy)\mathrm e(-nx)\,dx`$. For each fixed $`n>0`$,
```math
h_n=4\pi n\int_0^\infty F_n(y)e^{-2\pi n y}\,dy,\qquad
        (y\partial_y)^j F_n(y)
          =O_{n,j,\epsilon}(y^{-3/4-\epsilon})\quad(0<y\le1).       \tag{8}
```
We give the lower-endpoint justification since using absolute values of the individual arithmetic terms after unfolding would lose convergence.

Take the weight-two Poincaré series $`P_{n,w}`$ with seed $`y^w\mathrm e(nz)`$, summed over translations and sign modulo $`\Gamma_0(L)`$, that is, over $`\Gamma_\infty\backslash\Gamma_0(L)`$. It converges absolutely for $`\Re w>0`$. It continues to $`\Re w>-1/4`$, with polynomial growth in $`|\Im w|`$ on closed vertical strips there, uniformly away from the cusps and with at most polynomial growth at the cusps in their own coordinates. At $`w=0`$ it is a holomorphic cusp form.

For a direct verification slash by any fixed integral cusp matrix $`\sigma\in\operatorname{SL}_2(\mathbb Z)`$. Apart from $`c=0`$, group by positive bottom-left entry $`c`$, then by bottom-right entry $`d\bmod cL`$, with $`(c,d)=1`$ and the condition that the first entry of $`(c,d)\sigma^{-1}`$ be $`0\bmod L`$. At frequency $`m/L`$ the finite sum up to the width factor is
```math
\sum_{d\bmod cL}{}'
          \mathrm e\left(\frac{n\bar d}{c}+\frac{m d}{cL}\right),
                        \qquad d\bar d\equiv1\bmod c .
```
Expanding the residue condition in additive characters modulo $`L`$ reduces this to ordinary Kloosterman sums modulo $`c`$ with first index $`n`$. Indeed summation over $`d`$ above a fixed residue modulo $`c`$ requires $`L\mid m+u c`$ for the corresponding additive character indexed by $`u`$. The Weil bound is $`O_{L,n,\epsilon}(c^{1/2+\epsilon})`$ uniformly in $`m`$. The integral multiplying it, apart from $`c^{-2-2w}`$ and the width factor, is
```math
\int_{\mathbb R}\frac{y^w}{|x+iy|^{2w}(x+iy)^2}
         \mathrm e\left(\frac{-n}{c^2(x+iy)}-\frac{mx}{L}\right)dx .
```
On $`y\ge y_0>0`$, scaling by $`y`$ and integrating by parts bounds it by
$`O((1+|w|)^k y^{-1-\Re w}(1+|m|y)^{-k})`$
on each such strip for any fixed $`k`$. Thus the sum over $`c`$ converges locally uniformly in the asserted half-plane. At zero the sum at each fixed $`c`$ is holomorphic by the original summation over all integer $`d`$, absolutely convergent for fixed $`c`$. The integral at $`m=0,w=0`$ vanishes by a primitive, and the possible $`c=0`$ seed is a nonconstant holomorphic mode. This proves the assertions.

Set $`J_F(w)=\langle F,P_{n,\bar w}\rangle_L`$. For $`\Re w>0`$ unfolding gives the Mellin integral of $`F_n(y)e^{-2\pi n y}`$ with measure $`y^w\,dy`$. It continues to the preceding half-plane. In fact it decreases faster than any negative power of $`|\Im w|`$ there on closed bounded-width vertical strips. For the weight-two Laplacian
```math
\Delta_2=-y^2(\partial_x^2+\partial_y^2)
                                     +2iy(\partial_x+i\partial_y)
```
integration by parts yields
```math
w(w+1)J_F(w)=4\pi n w J_F(w+1)-J_{\Delta_2 F}(w).
```
This follows by applying the Laplacian to the seed and using rapid decay, first on the absolutely convergent side. For $`w+1`$ in the indicated strips the defining Mellin integral permits repeated integrations by parts. Indeed $`yF`$ and its invariant derivatives are bounded in absolute value, giving $`O(y^{-1})`$ for the fixed-mode logarithmic derivatives at zero before improvement. The polynomial bound for $`J_{\Delta_2^k F}(w)`$ has exponent independent of $`k`$, by the same Poincaré estimate. Iterating the identity proves the rapid vertical decay. Mellin inversion on $`\Re w=-1/4+\epsilon`$, including after multiplication by a fixed polynomial in $`w`$, proves the estimates in (8). Finally pair with $`P_{n,0}`$, which is holomorphic cuspidal by the preceding argument. On the holomorphic projection the pairing gives $`h_n/(4\pi n)`$ by unfolding and continuation to zero. This proves (8) with ordinary absolute convergence of its integral.

## 4. Coefficients in terms of rational logarithms

Define
```math
r(j)=\sum_{d\mid j}\chi(d),\qquad
        u(j)=\sum_{d\mid j}\chi(d)\log(d^2/j) \quad (j\ge1).
```
In (4) the part of the integral with $`(v+j)^t`$ replaced by $`j^t`$ gives
$`j^t\Gamma(t)(4\pi y)^{-t}`$. The subtracted part vanishes to first order before division by $`\Gamma(t)`$, so contributes nothing to the derivative. Consequently the positive modes of
$`C^{-1}(\partial_t-\kappa)A_t|_0`$
are $`u(j)\mathrm e(jz)`$. The negative modes are
$`-r(j)\Gamma(0,4\pi j y)\mathrm e(-jz)`$, by the opposite mode of (4), where $`\Gamma(0,x)=\int_x^\infty e^{-v}\,dv/v`$.

For $`X`$, expand the multipliers of $`A_t`$ in (6) as $`\sum_b d_b(t)V_b`$. For $`Y`$, include also the last expression of (2) in the corresponding multipliers of $`A_s`$. All $`d_b(0)`$ are rational, and $`d'_b(0)`$ are rational linear combinations of logarithms of positive rationals. For $`X`$ put
```math
x_j=\sum_{b\mid j}\{d_b(0)u(j/b)+d'_b(0)r(j/b)\},\qquad
       \alpha_j=\sum_{b\mid j}d_b(0)r(j/b).
```
Write $`y_j,\beta_j`$ for the same definitions with the $`Y`$ multipliers. Include only the dilates present in these expansions. At infinity the constant term of $`\widetilde A_t`$ is
```math
L(\chi,1+2t)y^t (1-p^{1+2t})(1-q^{2t})
```
and that of $`\widetilde B_s`$ vanishes identically. Hence the constants of $`X,Y`$ are $`x_0=(p-1)L(\chi,0)\log q`$ and $`y_0=0`$, using $`L(\chi,1)=\pi L(\chi,0)/\sqrt M`$. In particular no derivative of a Dirichlet $`L`$-function remains.

For each $`n>0`$ put
```math
g_n=\sum_{j=0}^n x_j y_{n-j},\qquad
   b_{m,n}=\alpha_m y_{m+n}+\beta_m x_{m+n}\quad(m>0).
```
Multiplication of the Fourier series gives, with $`t=4\pi y`$,
```math
e^{2\pi n y}F_n(y)=
         g_n-\sum_{m\ge1} b_{m,n}\Gamma(0,mt).                       \tag{9}
```
There are no products of two negative modes at a positive index. Define $`\Phi_n(t)=\sum_{m\ge1} b_{m,n}e^{-mt}`$. This is $`t\partial_t`$ of the right side of (9), so by (8)
```math
\Phi_n(t)\ll_{n,\epsilon}t^{-3/4-\epsilon}\quad(0<t\le1).     \tag{10}
```
At infinity it decays exponentially. Equation (8) and integration by parts with $`1-e^{-nt}`$ now give
```math
h_n=g_n-\int_0^\infty
                      \frac{1-e^{-nt}}t\,\Phi_n(t)\,dt .             \tag{11}
```
Both endpoints are justified by (8)–(10).

For an integer $`U\ge2`$ insert $`1-e^{-Ut}`$ in the last integral. The error is $`O_{n,\epsilon}(U^{-1/4+\epsilon})`$ by (10). The resulting expression can be integrated term by term **absolutely** since $`b_{m,n}\ll_{n,\epsilon}m^\epsilon`$ and the resulting logarithm is at most $`nU/m^2`$. The tail past $`U^2`$ is $`O_{n,\epsilon}(U^{-1+\epsilon})`$. It follows that
```math
\boxed{\displaystyle
   h_n=g_n-\sum_{1\le m\le U^2}
           b_{m,n}\log\frac{(m+n)(m+U)}{m(m+U+n)}
                  +O_{n,\epsilon}(U^{-1/4+\epsilon}).}              \tag{12}
```
In particular using a raw infinite sum with kernel $`\log(1+n/m)`$ and assuming absolute convergence is unnecessary. Formula (12) is a finite ordinary logarithmic expansion with an explicit choice of how the upper end is subtracted.

## 5. The rational functional

Let
```math
\mathcal T(H)=
             \frac{\langle H,f\rangle_L}{\langle f,f\rangle_N},
                        \qquad H\in S_2(\Gamma_0(L)).
```
The two levels here are different deliberately. This is a rational functional on the usual rational structure. Indeed trace from $`L`$ to $`N`$ without division is defined over $`\mathbb Q`$, as the trace of differentials for the forgetful map of modular curves. On level $`N`$ project to the common eigenspace with eigenvalues $`a_l`$ for $`l\nmid N`$. At this level the eigenspace is the single line generated by $`f`$, by multiplicity one and exact conductor. The projection is rational, since the eigenspace and the sum of the images of $`T_l-a_l`$ are rational complementary spaces by self-adjointness. Taking the first coefficient of this projection after trace gives $`\mathcal T`$ by adjunction. Thus there are fixed rational numbers $`\eta_n`$ such that
```math
\mathcal T(H)=\sum_{n\le B}\eta_n H_n,\qquad
           B=\left\lfloor
              [\operatorname{SL}_2(\mathbb Z):\Gamma_0(L)]/6
                    \right\rfloor .
```
Indeed the indicated Fourier truncation is injective by the weight-two valence bound. This specifies a rational finite linear algebra procedure. It does not require computing the potentially large list of $`\eta_n`$ to prove the identity.

Write $`A_E=\frac i2\int_{E(\mathbb C)}\omega\wedge\bar\omega`$ for the covolume of the minimal differential, $`A_f=4\pi^2\langle f,f\rangle_N`$. By (7),
```math
\mathcal T(h)=
          \frac{Z\sqrt M\,\Omega_E L(E\otimes\chi,1)}{A_f}\,
                              \frac{L''(E,1)}{2\Omega_E}.            \tag{13}
```
For the curve of this note let $`\omega^+,i\omega^-`$ generate the positive real and positive imaginary period axes. Its lattice is rectangular, so $`A_E=\omega^+\omega^-`$ and $`\Omega_E=2\omega^+`$. We verify below
```math
\frac{A_f}{A_E}=3072,\qquad
             \frac{\sqrt3 L(E\otimes\chi,1)}{\omega^-}=8 .           \tag{14}
```
Both auxiliary point counts are 16, so the multiplier in (13) is exactly $`256\cdot2\cdot8/3072=4/3`$, proving (1).

## 6. The modular area from fans of odd-denominator edges

Use $`G(z)=\sum_{m\ge1}a_m\mathrm e(mz)/m`$ with cusp limits. In particular $`dG=2\pi i f(z)\,dz`$. For $`\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\operatorname{SL}_2(\mathbb Z)`$ with $`c,d`$ odd, write
```math
\begin{aligned}
       Q&=N/(c,N),& R&=N/(d,N),\\
       r_0&=d/c\bmod Q,& s_0&=-c/d\bmod R .
 \end{aligned}
```
The Atkin–Lehner identity of [`cassels-full-analytic.md`](cassels-full-analytic.md) §3 at $`i`$, with both eigenvalues $`-1`$, gives the complex edge
```math
z(c,d)=G(\gamma\infty)-G(\gamma0)
                  =G((r_0+i)/Q)-G((s_0+i)/R).                      \tag{15}
```
Indeed $`\gamma\left(\begin{smallmatrix}Q&-r_0\\0&1\end{smallmatrix}\right)`$ is a matrix for the exact divisor $`Q`$, and the analogous matrix using $`\gamma\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$ handles the other endpoint. The eigenvalues follow from the Fricke eigenvalue $`-1`$ and the odd bad coefficients $`a_5=a_7=a_{17}=-1`$. Both widths are divisible by 32 and all indicated modular divisions exist. Thus the edge depends only on the projective row modulo $`N`$.

Every Farey triangle has exactly one even-denominator vertex, counting infinity as even. This follows by reducing its three primitive columns modulo two. Order the triangle positively as $`\gamma(0,\infty,-1)`$, with the last vertex even. It then has a unique oriented edge between its odd vertices. The triangles modulo $`\Gamma_0(N)`$ therefore correspond to the 13,824 projective rows $`(c,d)`$ with both coordinates odd. There are 16 ratios at 32 and $`6,8,18`$ projective choices at $`5,7,17`$. Keeping the last vertex fixed, the next triangle in its fan is represented by right multiplication by
$`\left(\begin{smallmatrix}2&1\\-1&0\end{smallmatrix}\right)`$,
which fixes $`-1`$ and sends 0 to infinity. Thus the permutation on projective rows is
```math
(c,d)\mapsto(2c-d,c).
```
One cycle traverses a full fan modulo the stabilizer of the even vertex. The sum of its complex edges is zero, since the corresponding parabolic has zero period.

If the successive edges of such a cycle are $`z_1,\ldots,z_k`$, then
```math
2 A_f=\sum_{\rm fans}\sum_{j=1}^k
                          \Im\left(\overline{\sum_{a<j}z_a}\ z_j
                             \right).                              \tag{16}
```
To verify this, integrate $`\frac i2 dG\wedge d\bar G`$ on the ideal triangles. The contribution of an edge from $`u`$ to $`v`$ in the plane of $`G`$ by Stokes' formula is $`\frac12\Im\int\bar G\,dG`$. The difference between this integral and its straight segment value is invariant under translation in that plane. These differences cancel in pairs, because each side is shared and $`\Gamma_0(N)`$ changes $`G`$ only by translation. Truncations at cusps have vanishing limiting error by cusp decay. The straight triangles around one even vertex have radial edges cancelling, including at the final parabolic identification. The resulting polygon is closed and its initial vertex can be translated to zero, giving (16).

The twist needs just one edge. Gauss summation gives
```math
i\sqrt3 L(E\otimes\chi,1)
                =G(1/3)-G(2/3)=2i\,\Im z(3,1),
```
using $`G(0)`$ real. The endpoints $`0,1/3`$ represent the same cusp at level $`N`$. Use a modular parametrization $`\phi`$ with positive integer multiplier $`c_\phi\le2`$, as obtained from the optimal quotient followed by a cyclic isogeny in [`cassels-period-proof.md`](cassels-period-proof.md) §4, with its exact real-period argument in §§1–4. This is an imported bound. It gives
```math
A_f/A_E=\deg\phi/c_\phi^2\in\tfrac14\mathbb Z,\qquad
      \sqrt3 L(E\otimes\chi,1)/\omega^-\in\tfrac12\mathbb Z .
```
Consequently coarse numerical enclosures suffice for (14).

### Replay and errors

Run the following from the [checks directory](../checks/README.md) with cypari2 installed.

```sh
python3 -B marked-eisenstein.py
```

The code obtained 56 fans, with largest length 4,760. For clarity we give bounds for the integer computations. All scaled operations use $`S=2^{160}`$.

* The integer Hecke list from PARI is used through $`12N`$, and $`|a_m|\le2m`$ follows from the usual Euler-root bound. The tail at width $`Q`$ after $`12Q`$ terms is at most $`(Q/\pi)e^{-24\pi}<2^{-95}`$.
* Machin's formula with 128 terms for each arctangent gives the scaled value of $`\pi`$ to within $`2^{12}/S`$, including the integer divisions. The Taylor series for the decay and the phase through degree 64 have argument of modulus below $`1/5`$. The first neglected tail is below $`2^{-400}`$. With the fixed rounded argument, error in each complex term is at most the previous error divided by five plus $`4/S`$, from multiplication and division. Including argument error gives both exponentials to $`2^{16}/S`$. Their successive powers through $`12N<2^{18}`$ have error below $`2^{36}/S`$, using the geometric accumulation with multiplier $`1+2^{16}/S`$.
* The folded input has total absolute error below $`2^{56}/S`$ and absolute sum below $`2^{19}`$ before rounding. The positive-sign discrete Fourier transform uses at most eight stages along each path, one for each factor in $`32\cdot5\cdot7\cdot17`$. Each input reaches a given output along one path. The products of the rounded roots along such a path have error below $`2^{40}/S`$. The rounding of all multiplications affecting one output adds less than $`2^{21}/S`$, counting at most eight per input and allowing a factor two for later multipliers. Thus the transform error is below $`2^{63}/S`$. Including the tail, the table errors are below $`2^{-94}`$, and the edge errors below $`2^{-93}`$.
* Each true edge has magnitude below $`2^{14}`$ from the geometric sum. There are fewer than $`2^{28}`$ ordered edge products in (16), so the error in the doubled area is below $`2^{-48}`$. No further rounding enters this area sum.
* The periods are
$`\pi/\operatorname{AGM}(\sqrt{17},\sqrt7)`$ and
$`\pi/\operatorname{AGM}(\sqrt{17},\sqrt{10})`$
respectively, by the complete elliptic integral formula. On the interval of the iterations, contained in $`[2,5]`$, the pair of arithmetic and geometric means is Lipschitz with constant at most two in the maximum norm. Twelve steps with rounding at most $`1/S`$ per step and the checked final separation at most $`2/S`$ give both means to $`2^{15}/S`$, by trapping the limit between the exact iterates. The periods have errors below $`2^{17}/S`$.

The integer assertions and these bounds enclose the first ratio of (14) within $`2^{-22}`$ of 3072 and the second within $`2^{-55}`$ of 8. The stated denominator bounds make the evaluations exact.

## 7. The remaining comparison

For fixed $`U`$ let $`h_{n,U}`$ be the finite expression of (12) with its error term omitted. Thus the analytic real number
```math
A_U=\frac34\sum_{n\le B}\eta_n h_{n,U}
```
satisfies $`A_U=L''(E,1)/(2\Omega_E)+O_\epsilon(U^{-1/4+\epsilon})`$ for this fixed level. The coefficients in these finite logarithmic expressions have a common rational denominator independent of $`U`$. This follows from the fixed list of dilates in §4, the rational constant at weight one after normalization, and the fixed functional in §5.

For comparison the real height calculation of [`cassels-full-analytic.md`](cassels-full-analytic.md) §4 gives, for $`T=P,Q,P+Q`$, with $`X_T`$ the numerator of $`x(2T)`$ and $`u_j(T)=1/x(2^{j+1}T)`$,
```math
H_k(T)=\tfrac14\log X_T+
          \tfrac18\sum_{j<k}4^{-j}\log(1-170u_j(T)^2)
                        =h_x(T)+O(4^{-k}).
```
All arguments are rational and positive. The determinant
```math
D_k=H_k(P)H_k(Q)
             -\tfrac14(H_k(P+Q)-H_k(P)-H_k(Q))^2
```
equals $`R_E+O(4^{-k})`$. The real comparison asks for $`A_U-D_k\to0`$ as both cutoffs grow. More generally the rationality question asks whether some nonzero integers $`a,b`$ have $`aA_U-bD_k\to0`$. This formulation is entirely in explicit real logarithms after finite rational linear algebra. The separate remainder bounds do not imply such a relation, and proximity at any fixed cutoffs is insufficient for it. No claim about the odd-primary part of the Tate–Shafarevich group follows here.
