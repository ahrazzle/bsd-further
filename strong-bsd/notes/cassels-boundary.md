# Completed derivatives in two twist averages

Calculation. Section 1 uses the thin squarefree family of [`cassels-mean.md`](cassels-mean.md). Sections 2–4 use a different family of **prime** twists and the Dedekind ERH input in [`prime-mean.md`](prime-mean.md). The latter sections do not establish the prime bounds on the thin squarefree family with arbitrary prescribed higher pairings. The analytic inputs have not been independently checked.

For a twist by a positive fundamental discriminant $`d`$ prime to $`2N_A`$ and split at the bad places, set $`Q=\sqrt{N_A}/(2\pi)`$ and
```math
F_d(z)=(Qd)^z\Gamma(1+z)L(A_d,1+z),\quad
             F_d(z)=w F_d(-z)
```
where $`w`$ is the root number of $`A`$. This is entire by modularity. Put $`T=\log X`$, and use $`X<d\le2X`$ throughout. The functional equation and the normalization at $`z=0`$ are important for the distinction between raw and completed derivatives.

## 1. Growing orders for the squarefree family

For the shell of the family in [`cassels-mean.md`](cassels-mean.md) write $`\|\cdot\|_2`$ for the root mean square over $`d`$. Suppose $`j\ge1,\ \rho=j/T`$, with $`\rho`$ in a fixed compact subinterval of $`(0,\infty)`$. I obtain
```math
\left\|\frac{F_d^{(j)}(0)}{(\log(Qd))^j}
          -(1+w(-1)^j)\Gamma(1+\rho)L(A_d,1+\rho)\right\|_2
                                              \ll \frac1j .        \tag{1}
```
In particular these large derivatives give the same conditional means as the values off center after the indicated normalization.

For the proof, the mean-square bounds of §§3–4 of the mean note hold on this shell by (3) of the density note and subtraction of the two initial segments. On a closed strip strictly to the right of the center the root mean square of $`L(A_d,s)`$ is bounded by a fixed power of $`1+|\Im s|`$, uniformly in $`X`$. Indeed the short-sum bound is unchanged by the phases, and in the shifted Mellin integral the large-sieve bound has only polynomial height dependence. Consequently
```math
G_d(z)=(Qd/X)^z\Gamma(1+z)L(A_d,1+z)
```
has uniformly bounded root mean square there on strips of bounded real part. Its first two derivatives do as well on slightly smaller strips by Cauchy's formula.

By contour reflection at $`\Re z=\pm\rho`$ the $`j`$-th derivative divided by $`T^j`$ is $`1+w(-1)^j`$ times the integral of $`G_d`$ against
```math
K_j(z)\,dz=\frac{j!}{2\pi i T^j}
                           e^{Tz}\frac{dz}{z^{j+1}}
                      \qquad(\Re z=\rho).
```
For large $`j`$, the integrals of 1 and $`z-\rho`$ against this kernel are 1 and 0, respectively, by Laplace inversion and $`j/T=\rho`$. The absolute integral of $`|z-\rho|^2`$ is $`O(1/j)`$. In fact on writing $`z=\rho(1+iv)`$ it is bounded by a constant times
```math
\sqrt j\,\rho^2\int_{\mathbb R}
                         v^2(1+v^2)^{-(j+1)/2}\,dv\ll j^{-1}
```
by Stirling and the beta integral. Taylor's formula on the vertical segment and Minkowski's inequality now give $`G_d(\rho)+O_{L^2}(1/j)`$ for the integral. Finally
```math
(T/\log(Qd))^j(Qd/X)^\rho
                           =1+O(1/j)
```
uniformly on the shell by expanding the logarithm. This proves (1).

Along any sequence of the matching parity $`w=(-1)^j`$ and $`j/T\to\rho_0>0`$, the averages of $`F_d^{(j)}(0)/(2\Gamma(1+\rho)(\log(Qd))^j)`$, with the fixed Selmer and sign tests of the mean note, converge to the right side of its (1) at $`s=1+\rho_0`$. Taking $`\rho_0\downarrow0`$ **afterwards** gives the iterated test there. The estimate in (1) is not uniform as $`\rho_0\downarrow0`$.

## 2. Prime twists and the proposed transition

For this section take $`q\equiv1\bmod H`$ prime, $`8N_A\mid H`$, in the fixed nonempty Chebotarev set $`\mathcal P_0`$ of [`prime-mean.md`](prime-mean.md) §1, with density $`\delta`$. The hypotheses include ramification of the fixed field only at primes dividing $`H`$. One can therefore impose the fixed first-pairing conditions of [`cassels-signs.md`](cassels-signs.md) in the three-cycle family. Take $`\Phi`$ smooth of integral one supported inside $`(1,2)`$. Set
```math
\mathcal E_X(Z)=\frac1{\delta X}
           \sum_{q\in\mathcal P_0}(\log q)\Phi(q/X)Z(q).
```
For squarefree $`l\le\sqrt X`$ prime to $`H`$, use
```math
D_l(z)=\prod_{p\mid H}L_p(A,1+z)\,
   \frac{L^{(H)}(\operatorname{Sym}^2 A,1+2z)}{\zeta^{(H)}(2+4z)}
     \prod_{p\mid l}\frac{a_p p^{-1-z}}{1+p^{-1-2z}}                 \tag{2}
```
with the symmetric square in unitary normalization. The analytic input is exactly the diagonal series and coefficient saving of [`prime-spectrum.md`](prime-spectrum.md) §2. Fix $`0<\beta<1-8/(3\pi)`$. For $`1\le j\le T/32`$ put $`\rho=j/T`$. I obtain uniformly
```math
\boxed{\displaystyle
       \mathcal E_X\left(\chi_q(l)\frac{F_q^{(j)}(0)}{(\log(Qq))^j}\right)
          =(1+w(-1)^j)\Gamma(1+\rho) D_l(\rho)
                 + O(T^{-\beta}).}                                \tag{3}
```
Here $`\chi_q(n)=(n/q)`$. For even sign the error improves to $`O(T^{-1})`$. The upper constant $`1/32`$ is a convenience for the contours. For fixed $`j`$ one may replace the main factor $`\Gamma(1+\rho)D_l(\rho)`$ by $`D_l(0)`$.

## 3. Proof of the prime estimate

Reflect $`F_q(z)/z^{j+1}`$ using the functional equation, and expand on $`\Re z=2`$. This gives
```math
F_q^{(j)}(0)=(1+w(-1)^j)\sum_{n\ge1}
       \frac{\lambda(n)\chi_q(n)}{\sqrt n}\,
       V_j\left(\frac n{Qq}\right),\qquad
 V_j(x)=\int_x^\infty e^{-v}\log^j(v/x)\,dv ,
```
where $`\lambda(n)=a_n/\sqrt n`$. The kernel identity follows from Mellin inversion of $`j!\Gamma(1+z)/z^{j+1}`$.

For the off-diagonal terms the seminorms required in (3) of the prime mean note are bounded by the following estimate, for any fixed derivative order $`h`$, $`u\in[1,2]`$, and either $`\nu=1/4`$ or $`\nu=3`$:
```math
\left|\partial_u^h \left(\Phi(u)T^{-j}V_j(n/(QXu))\right)\right|
      \ll_h (X/n)^\nu
                      \left(\frac{j}{e\nu T}\right)^j .           \tag{4}
```
Indeed substitute $`v=xt`$ before differentiating $`x\int_1^\infty e^{-xt}\log^j t\,dt`$. The derivatives put fixed polynomials in $`xt`$ in the integrand. Use $`\log^j t\le(j/(e\nu))^j t^\nu`$ on $`t\ge1`$ and the gamma integral. For $`1\le j\le T/32`$ the last factor in (4) is $`O(1/T)`$ by monotonicity in $`j`$. For $`j\ge2`$ it is $`O(1/T^2)`$.

To pass from $`T^j`$ in (4) to $`(\log(Qq))^j`$ in (3), include the smooth factor $`(1+\log(Qu)/T)^{-j}`$ in the test. Its derivatives of any fixed order are uniformly bounded since $`j/T\le1/32`$. When $`nl`$ has an odd exponent outside $`H`$, the smoothed Chebotarev estimate under the stated Dedekind ERH input costs $`O(\sqrt X\log(2nlX))`$ times these seminorms. Use (4) with $`1/4`$ for $`n\le X`$ and 3 otherwise. The dyadic sum with $`\sum_{n\le Y}|\lambda(n)|\ll Y(\log(2Y))^{-\beta}`$ from the prime spectrum note is therefore
```math
\ll \frac{\sqrt X}{XT}
      \sum_{n\ge1}\frac{|\lambda(n)|}{\sqrt n}\log(2nlX)
                     \min((X/n)^{1/4},(X/n)^3)
                          \ll T^{-\beta}.
```
The part $`n\le\sqrt X`$ saves a power of $`X`$ even without the logarithmic coefficient saving. For $`j\ge2`$ this bound improves by a further factor $`1/T`$.

On the diagonal we may ignore $`q\mid n`$ since then $`n\ge q^2`$ and (4) with any fixed large $`\nu`$ gives power saving. Before the sign factor and using $`T^j`$ for the moment, the diagonal for a given $`q`$ is
```math
\frac{j!}{2\pi i T^j}
         \int_{(2)}\Gamma(1+z)(Qq)^z D_l(z)\frac{dz}{z^{j+1}}.
```
Shift to $`\Re z=-1/8`$ as in the prime mean note. The factors involving $`l`$ are uniformly bounded on this strip since each large-prime factor is $`O(p^{-3/8})`$. The integral there is $`O(X^{-1/8})`$ since $`j! (8/T)^j\le1`$ in the indicated range and the gamma factor gives exponential decay. Write
```math
G_{q,l}(z)=(Qq/X)^z\Gamma(1+z)D_l(z)=\sum_{a\ge0}g_a z^a .
```
It is uniformly bounded on $`|z|\le1/16`$. The residue is
```math
\sum_{a=0}^j g_a \frac{j(j-1)\cdots(j-a+1)}{T^a}
                         =G_{q,l}(\rho)+O(1/T).
```
For $`a\ge2`$, extending the falling factorial by zero past $`j`$, its discrepancy from $`j^a`$ is at most $`\binom a2 j^{a-1}`$ by counting repeated indices. Sum this with $`|g_a|\ll16^a`$, using $`16\rho\le1/2`$. This proves the residue estimate.

Multiplying the residue by $`(T/\log(Qq))^j`$ cancels the $`(Qq/X)^\rho`$ factor up to $`1+O(1/T)`$, since $`j/T`$ is bounded. This gives (3) after the fixed Chebotarev prime number theorem with its smoothed error under the stated hypothesis. When $`w=+1`$ only $`j\ge2`$ contributes, giving the improvement asserted there.

## 4. The remaining constant

For $`u`$ in any fixed compact set of complex numbers, (3) gives
```math
\begin{split}
 \mathcal E_X\left(\chi_q(l)
       \left[F_q\left(\frac u{\log(Qq)}\right)-F_q(0)\right]\right)
    =D_l(0)\big(e^u+w e^{-u}-(1+w)\big)+O(T^{-\beta}).             \tag{5}
 \end{split}
```
Again for even sign the error is $`O(T^{-1})`$. Indeed the replacement of $`\Gamma(1+\rho)D_l(\rho)`$ by $`D_l(0)`$ costs $`O(j/T)`$ uniformly. Sum with weights $`u^j/j!`$. For the Taylor tail with $`j>T/32`$, $`F_q`$ is bounded by a fixed power of $`X`$ on $`|z|\le1/16`$ by the functional equation and convexity, or by contour reflection on a fixed wider strip. Cauchy's bound multiplied by $`(16|u|/\log(Qq))^{\lfloor T/32\rfloor}`$ then saves every power of $`X`$.

For odd sign $`F_q(0)=0`$ and the whole transition is $`2D_l(0)\sinh u`$. For even sign only the increment $`2D_l(0)(\cosh u-1)`$ has been determined. In particular for $`j=2`$ the normalized completed second derivative has mean $`2D_l(0)+O(1/T)`$, but this is not the mean of the normalized uncompleted second derivative. That conversion needs the missing central average. The positive-order argument gains a factor $`1/T`$ from (4) at $`n`$ comparable with $`X`$, which is absent at $`j=0`$. Thus neither (1) nor (5) justifies a rank-zero prime moment simply by continuation from positive shifts.
