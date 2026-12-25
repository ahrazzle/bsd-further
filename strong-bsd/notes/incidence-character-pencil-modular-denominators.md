# A conserved integral weight and the real period

Fix $`E:y^2=x(x-10)(x-17)`$, $`H`$ the full logarithmic canonical abscissa height, and $`\Omega_E`$ the full period of $`dx/(2y)`$. Write $`\omega=\Omega_E/2`$ for the period of the identity component. In lowest terms put $`x(P)=A(P)/B(P)^2`$, $`B(P)>0`$, and use $`(A(O),B(O))=(1,0)`$. This convention for the projective coordinates at $`O`$ has no effect on congruences. Let $`\chi_p(P)\in\{0,1\}`$ be the singular reduction bit at $`p=2,5,7,17`$, zero at $`O`$, and put
```math
b(P)=\prod_{p=2,5,7,17}p^{\chi_p(P)},\qquad
  h(P)=\frac{(A(P)-10 B(P)^2)^2+70 B(P)^4}{b(P)},\qquad
                     a(P)=h(P)e^{-2H(P)}.
```
We show $`h(P)`$ is a positive integer invariant under all rational torsion translations. It has only two required norm forms, $`u^2+70v^4`$ and $`2u^2+35v^4`$.

Let $`\theta_t=\sum_{P\in E(\mathbb Q)}e^{-H(P)/(2t)}`$. The following recovery of the real period uses these exact integer weights:
```math
\boxed{\displaystyle
       \lim_{t\to\infty}\frac1{\theta_t}
         \sum_P h(P)e^{-(2+1/(2t))H(P)}
                =\left(\frac{2\pi}{\Omega_E\sqrt{17}}\right)^{1/2}.} \tag{1}
```
The same weight occurs pointwise in the sum of two squared determinants, with one of their inputs translated by a fixed two-torsion point. This will allow its use **inside** arbitrary congruence restrictions.

## 1. Pointwise identities

Set
```math
\begin{aligned}
   v(P)&=e^{-H(P)} b(P)^{-1/2}\binom{A(P)}{B(P)^2},
              &\Delta(P,Q)&=\det(v(P),v(Q))^2,\\
   {\cal Q}(x,y)&=\frac{x^2-20xy+170y^2}{\sqrt{70}},
              &{\cal Q}(v(P))&=\frac{a(P)}{\sqrt{70}} .
 \end{aligned}
```
Write $`g=g_\infty`$ for the minimal tangent Néron function and use $`e^{-g(O)}=0`$ in real identities. Then $`v(P)=e^{-2g(P)}(x(P),1)^{\mathsf t}`$ off $`O`$ by (9) of [`incidence-character-pencil-modular-fibers.md`](incidence-character-pencil-modular-fibers.md). At $`O`$ its continuous extension is $`(1,0)^{\mathsf t}`$. Thus $`v,a,\Delta`$ extend to the whole real group. By the local addition formula (4) of [`incidence-character-pencil-energy.md`](incidence-character-pencil-energy.md),
```math
\Delta(P,Q)=e^{-2g(P+Q)-2g(P-Q)}.             \tag{2}
```
The equality includes $`P=\pm Q`$ and the origin by continuity.

For $`S=(r,0)`$ of order two let $`D_r=(r-r')(r-r'')`$ with $`r',r''`$ the other two roots. Then
```math
v(P+S)=\pm J_r v(P),\qquad
          J_r=\frac1{\sqrt{|D_r|}}
               \begin{pmatrix}r&D_r-r^2\\1&-r\end{pmatrix}.         \tag{3}
```
Indeed $`x(P+S)=r+D_r/(x(P)-r)`$ and $`e^{-2g(S)}=|D_r|^{-1/2}`$, the latter by the displayed definition of $`v`$ at these three points. Equation (2) at $`Q=S`$ gives $`e^{-2g(P+S)}=e^{-2g(P)}|x(P)-r|/\sqrt{|D_r|}`$. This proves (3) off the exceptional points and they follow by continuity. The sign is irrelevant to all quadratic identities.

Direct multiplication gives $`{\cal Q}(J_r v)={\cal Q}(v)`$ for each $`r=0,10,17`$. Since height is invariant under torsion translation, so is $`h`$. For $`S=(10,0)`$,
```math
J=J_{10}=\frac1{\sqrt{70}}
              \begin{pmatrix}10&-170\\1&-10\end{pmatrix},
                \qquad J^2=-1,\qquad \det(v,Jv)={\cal Q}(v).
```
Expanding in the two vectors $`v,Jv`$, or multiplying out, gives the conservation identity
```math
\boxed{\displaystyle
       \Delta(P,Q)+\Delta(P+S,Q)=
                         {\cal Q}(v(P)){\cal Q}(v(Q))
                         =\frac{a(P)a(Q)}{70}.}                     \tag{4}
```
In particular for every finite family $`C`$ of points and any real $`u_P`$,
```math
\sum_{P,Q\in C}u_Pu_Q\,
       \frac{\Delta(P,Q)+\Delta(P+S,Q)}2
                        =\frac1{140}\left(\sum_{P\in C}u_Pa(P)\right)^2 .
```
The right side uses exactly $`C`$, even if $`C`$ is not closed under translation by $`S`$.

## 2. Integral forms and a denominator identity

By §6 of [`incidence-character-mahler.md`](incidence-character-mahler.md) the signature map in prime order $`2,5,7,17`$ is a homomorphism with image $`\chi_5=\chi_7+\chi_{17}`$ over the binary field. The points $`(1,12),(8,12),(0,0),(10,0)`$ have signatures $`0000,1000,1101,1110`$. Thus in each torsion orbit there is exactly one point $`P_*`$ with the three odd bits zero. Write $`A_*,B_*`$ for its coordinates. If $`\chi_2(P_*)=0`$ then
```math
h(P)=(A_*-10B_*^2)^2+70B_*^4.
```
If $`\chi_2(P_*)=1`$ then $`A_*`$ is even, so
```math
h(P)=2\left(\frac{A_*-10B_*^2}{2}\right)^2
                                                       +35B_*^4.
```
This proves the integrality and the two claimed forms, including $`O`$. The underlying binary forms have discriminant $`-280`$.

Taking $`Q=O`$ in (4) also gives an expression by two actual denominators:
```math
a(P)=70 e^{-2H(P)}
                       \left(\frac{B(P)^4}{b(P)}+
                             \frac{B(P+S)^4}{b(P+S)}\right).        \tag{5}
```
Here the use of $`B(O)=0`$ is essential. The equality uses $`H(P+S)=H(P)`$ and the second coordinate of $`v`$. Each correction $`b`$ is evaluated at its own point.

More generally, clearing (2) by the parallelogram law gives
```math
|A(P)B(Q)^2-A(Q)B(P)^2|
             =\gcd(b(P),b(Q))\,B(P+Q)B(P-Q).                       \tag{6}
```
Indeed $`b(P+Q)=b(P-Q)`$ and $`b(P)b(Q)/b(P+Q)=\gcd(b(P),b(Q))^2`$ by the binary homomorphisms. This is the finite common factor in the projective determinant.

## 3. The theta convention

Use $`\tau=iK(\sqrt{7/17})/K(\sqrt{10/17})`$, where $`K(k)`$ is the complete elliptic integral with modulus $`k`$. This is the period ratio for the given differential, with real period $`\omega=2K(\sqrt{10/17})/\sqrt{17}`$. Set $`q=e^{\pi i\tau}`$. We use the angle convention
```math
\begin{aligned}
  \theta_3(w)&=\sum_{n\in\mathbb Z}q^{n^2}e^{2inw},&
  \theta_4(w)&=\theta_3(w+\pi/2),\\
  \theta_2(w)&=\sum_{n\in\mathbb Z}q^{(n+1/2)^2}e^{(2n+1)iw},&
  \theta_1(w)&=-i\sum_{n\in\mathbb Z}(-1)^n
                              q^{(n+1/2)^2}e^{(2n+1)iw}.
 \end{aligned}
```
The derivative $`\theta_1'(0)`$ is in this angle variable. Write $`z=\omega(u+j\tau/2)`$, $`u\in\mathbb R/\mathbb Z,\ j=0,1`$, for a point in either real component. The half-periods $`\omega/2,\omega\tau/2,\omega(1+\tau)/2`$ correspond to abscissas $`17,0,10`$, respectively. These follow from the standard real uniformization with ordered roots $`17>10>0`$.

In these coordinates, for $`D=\omega^2/(\pi^2\theta_1'(0)^2)`$,
```math
e^{-2g(z)}=D\begin{cases}
                     \theta_1(\pi u)^2&j=0,\\
                     \theta_4(\pi u)^2&j=1.
                    \end{cases}                                    \tag{7}
```
For verification the complex expression is
$`D|\theta_1(\pi z/\omega)|^2\exp(-2\pi(\Im(z/\omega))^2/\Im\tau)`$.
It is periodic by the theta transformation laws. Minus half its logarithm has constant Laplacian off the origin and the required singularity $`-\log|z|+o(1)`$. It is the normalized Néron function by uniqueness, or by the duplication identity and the bounded difference argument of §1 of the Mahler note. At the second component the half-period shift contributes a factor $`q^{-1/2}`$ to the squared modulus and the exponential contributes $`q^{1/2}`$. This cancellation explains the absence of a component multiplier in (7).

We obtain the exact pointwise formula
```math
\boxed{\displaystyle
                     a(P)=\frac{\theta_3(2\pi u)}{\theta_3(0)}
                 \qquad(j=0,1).}                                   \tag{8}
```
To see this, (4) with $`Q=O`$ shows on the identity circle that $`a(P)`$ is proportional to $`F(w)=\theta_1(w)^4+\theta_3(w)^4`$, $`w=\pi u`$, using (7) and the shift by $`S`$. Invariance under $`(17,0)`$ shows $`F(w+\pi/2)=F(w)`$, first on the real line and then everywhere. From the theta series
```math
F(w+\pi\tau/2)=q^{-1}e^{-4iw}
                 \big(\theta_4(w)^4+\theta_2(w)^4\big)
                         =q^{-1}e^{-4iw}F(w).
```
Writing $`F(w)=\sum c_n e^{4inw}`$ gives $`c_{n+1}=q^{2n+1}c_n`$. It follows that $`F(w)=c_0\theta_3(2w)`$, so $`a(O)=1`$ fixes the constant in (8). Translation by $`(0,0)`$ supplies the other component with the same $`u`$.

For completeness the theta normalization $`\theta_3(0)^2=\omega\sqrt{17}/\pi`$ is the Gauss mean formula. With $`\lambda=10/17=\theta_2(0)^4/\theta_3(0)^4`$, it follows from
```math
\operatorname{AGM}(\theta_3(0|\tau)^2,\theta_4(0|\tau)^2)=1,
                    \qquad \frac{\theta_4(0)^2}{\theta_3(0)^2}
                                            =\sqrt{1-\lambda}.
```
Indeed the two AGM updates give $`\theta_3(0|2\tau)^2,\theta_4(0|2\tau)^2`$ by the theta duplication identities, and iterating tends to $`1,1`$. This agrees with the real Legendre convention of §4 of [`incidence-character-pencil-modular-fibers.md`](incidence-character-pencil-modular-fibers.md).

The product expansion of $`\theta_3`$ now gives $`(7/17)^{1/4}\le a(P)\le1`$, since the minimum and maximum on a real period are at angle $`\pi/2`$ and zero. In particular
```math
2H(P)+\tfrac14\log(7/17)\le\log h(P)\le2H(P).
```
All coefficients of (8) at frequencies $`2n`$ in $`u`$ are positive and the others vanish.

## 4. Averages and the bad-place factors

As in the modular-fibers note, the rational Gaussian converges on the real group to $`\mu=|\omega_E|/\Omega_E`$. This is $`du/2`$ on **each** circle. Thus (8) proves (1), since $`\int_0^1\theta_3(2\pi u)\,du=1`$. By (4) and translation invariance,
```math
\iint\Delta(P,Q)\,d\mu(P)d\mu(Q)=\frac1{140\theta_3(0)^2}
                              =\frac{\pi}{70\sqrt{17}\,\Omega_E}.   \tag{9}
```
Equivalently the determinant of the $`2`$-by-$`2`$ matrix $`\int vv^{\mathsf t}\,d\mu`$ is $`\pi/(140\sqrt{17}\,\Omega_E)`$ by expansion of the squared determinant.

Here is a second check on the components and a nonlocal identity for the uncorrected denominators. Put $`Z(R)=B(R)^2 e^{-H(R)}=\sqrt{b(R)}\,e^{-2g(R)}`$, with $`Z(O)=0`$. Let $`m_0,m_1`$ be the two conditional component means of $`e^{-2g}`$. Direct integration of (7) gives
```math
\begin{aligned}
        m_0&=D\theta_2(0|2\tau),&m_1&=D\theta_3(0|2\tau),\\
        m_0^2+m_1^2&=\frac1{70\theta_3(0)^2},&
        \frac{m_1^2-m_0^2}{m_1^2+m_0^2}&=\sqrt{7/17}.               \tag{10}
 \end{aligned}
```
Indeed $`D=1/(\sqrt{70}\theta_3(0)^2)`$ by (7) at $`(17,0)`$ together with $`\theta_2(0)^2=\sqrt{10/17}\,\theta_3(0)^2`$ and $`e^{-2g((17,0))}=119^{-1/2}`$. Then apply duplication to the two squared means. The pair $`P+Q,P-Q`$ under Haar has a common component, uniform on the two choices, and is independent within that component since the integer sum-difference map is onto the connected two-torus. This recovers (9) as $`(m_0^2+m_1^2)/2`$.

Take independent rational points $`P,Q`$ with weights $`e^{-H/(2t)}/\theta_t`$, the modular kernel $`W`$ of (1) of the modular-fibers note, and any test $`l`$ on the eight bad signatures $`\Sigma`$. For $`s\in\Sigma`$ put $`b_s=\prod p^{s_p}`$ over the four bad primes. Then
```math
\boxed{\displaystyle
   \lim_{t\to\infty}\mathbb E\big[
       W(P-Q) Z(P+Q)\,l(\chi(P-Q))\big]
       =\frac{2c_\phi C_E}{\Omega_E}\, m_0
                      \frac18\sum_{s\in\Sigma}l(s)\sqrt{b_s}.}       \tag{11}
```
In fact the eight signatures occur equally often in the limit and are independent of the real component. To check this, add the component bit to the three independent bad bits from §2. The point $`(1,12)`$ has nonidentity component and all bad bits zero. Thus all 16 choices label the 16 rational classes modulo two. On each such class the limiting real distribution is uniform on its component. The sum and difference have identical bad signatures and real component. Within that component the preceding torus argument applies. The kernel $`W`$ vanishes away from the identity component and has full mean $`2c_\phi C_E/\Omega_E`$, so the second factor is $`m_0`$, with no additional $`1/2`$. The estimates in §5 of the modular-fibers note give uniform integrability since $`Z`$ and $`l`$ are bounded.

For $`l=1`$ the bad factor in (11) is
```math
\frac{(1+\sqrt2)(1+\sqrt{35}+\sqrt{85}+\sqrt{119})}{8}.
```
For $`l(s)=b_s^{-1/2}`$ it is one. The identity measures the exact effect of retaining the local corrections in a product over two different rational arguments. It does not calculate the analytic coefficient from the real period.

## 5. Checks

The companion checks (3)–(6) by exact integer or rational arithmetic on finite sets of the indicated curve's rational points. It separately checks the two component integrals, the theta factor in (8), the constant in (9), the 16 signatures and the bad factor in (11). The real-integral checks are numerical.

The companion calculation is in [`incidence-character-pencil-modular-denominators-check.py`](../checks/incidence-character-pencil-modular-denominators-check.py).
