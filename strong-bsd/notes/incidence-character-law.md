# Two means of continued incidence volumes

Take the integral model, point $`T`$, finite set $`S`$, admissible positive squarefree integers $`d`$ and volumes $`\mathcal V_d(u)`$ of [`incidence-twisted-volume.md`](incidence-twisted-volume.md). Let
```math
b(d)=\prod_{p\mid d}\#E[2](\mathbb F_p),\qquad
 \kappa=\prod_{p\in S}(1-p^{-1}),\qquad h=2^{|S|+1}.
```
Write $`r`$ for the analytic rank of $`E`$, $`C`$ for the leading Taylor coefficient of $`L(E,s)`$ at one, and $`V=\Omega_E\prod_p c_p(E)`$ for the full real period times the finite Tamagawa product. The two limits here use a **natural cutoff** $`1<d\le X`$. The factor $`1/b(d)`$ in them is important.

This is a conditional calculation. For the estimates use the Riemann hypotheses for primitive quadratic Dirichlet functions and all the rational elliptic twists, including $`E`$. For restriction to low ranks use the density statement that the twists of analytic rank greater than one have density zero. The inputs are the assertions numbered 384, 386 and 006 in [overview.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/overview.tex), with the elliptic input in [rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex). They are hypotheses of this note. The explicit arithmetic interpretation for each individual low-rank twist uses in addition the low-corank formula of 002 and the rank and finiteness assertions in 386. Neither the high-rank leading formula nor a uniform low-rank formula in a shift away from the center is assumed.

## 1. Main results

Let a star on a sum mean admissible $`1<d\le X`$. In the limits (1)–(3), (6), (15) and the divergence assertion one may instead restrict the sum to analytic rank $`j`$, where $`j=0`$ for $`E`$ of even sign and $`j=1`$ for $`E`$ of odd sign. Indeed $`\chi_d(-N_E)=1`$ by positivity and the local conditions at the bad primes, so the quadratic twists have the same sign as $`E`$. The restriction is justified by a mean-square bound in §3. The auxiliary count with an error term in (10) uses all admissible discriminants.

First form, for $`1/2<u<1`$,
```math
A(u)=\lim_{X\to\infty}\frac1X
                        \sum_d^* \frac{d}{b(d)}\mathcal V_d(u).
```
This mean continues meromorphically to zero and has leading term
```math
\boxed{A(u)\sim 2^{2-r}\frac VC\,u^{1-r}.}              \tag{1}
```
In particular, in rank two the residue is exactly $`V/C`$. Continuing the **limit** matters here. At fixed $`0<u<1/2`$ the same finite averages tend to $`-\infty`$.

There is a second expression for $`V/C`$ with positive summands and no continuation of a limiting mean. Put
```math
\begin{split}
  W_\sigma(d)&=-\frac{d^{1/2+\sigma}}{b(d)}\mathcal V_d(\sigma),\\
  K_{\theta,Y}(d)&=\prod_{\substack{p\le Y\\p\notin S}}
       \big[1+p^{-\theta}(2\,{\bf1}_{\chi_d(p)=1}-1)\big],\\
  M(\sigma,\theta)&=\lim_{Y\to\infty}\lim_{X\to\infty}
                       \frac1X\sum_d^* W_\sigma(d)K_{\theta,Y}(d)
                    \qquad(0<\sigma<1/8,\quad\theta>\sigma).
 \end{split}
```
The local indicator means split and unramified. A prime dividing $`d`$ has the factor $`1-p^{-\theta}`$. We prove
```math
\boxed{\displaystyle
 M(\sigma,\theta)\ \sim\ \frac V{hC}\,
     \frac{\theta(\theta+\sigma)^{2-r}}{\sigma(\theta-\sigma)}
 \qquad(\sigma,\theta\downarrow0,\quad\theta>\sigma).}                \tag{2}
```
In rank two this gives
```math
\boxed{\displaystyle
 \frac h2\lim_{\sigma\downarrow0}\sigma M(\sigma,2\sigma)=\frac VC.}    \tag{3}
```
The high-rank problem is to prove independently that (3) equals
$`\#E(\mathbb Q)_{\rm tors}^2/(\operatorname{Reg}_E\,\#\operatorname{Sha}(E))`$, with the regulator of $`2\widehat h`$. For example the calculation applies to the rank-two companion of [`companion-three.md`](companion-three.md) with $`T,S`$ in §7 of [`incidence-character-zero.md`](incidence-character-zero.md). The twists inside the restricted mean then all have rank zero. The values $`W_\sigma(d)`$ are **shifted** weights. Sections 6 and 7 show why replacing them by their individual arithmetic limits is a substantive further step.

## 2. A common two-variable mean

Use $`Z(s)=\zeta^S(s)=\zeta(s)\prod_{p\in S}(1-p^{-s})`$, omitting $`S`$ also in $`L^S`$. Write
```math
\begin{split}
 \Phi(u)&=J_{\infty,1}(u)\prod_{p\in S}J_{p,1}(u),\qquad
 \Phi(0)=V\prod_{p\in S}L_p(E,1)^{-1},\\
 \lambda&=1/p,\qquad z=p^{-u},\quad t=p^{-v},\qquad
 n_p=\#E(\mathbb F_p),\quad a_p=p+1-n_p,\qquad
 \omega_p=\frac{\lambda n_p}{(1+\lambda)^2},\\
 B_p(z)&=1-\lambda\omega_p-(1-\omega_p)z,\qquad
 F_p(z)=1-\lambda a_p z+\lambda z^2,\\
 \alpha_p(u)&=\frac{(1-\lambda)(1+\lambda)^2}
                         {(1-\lambda z)(1-\lambda z^2)}.
 \end{split}
```
The good notation applies at primes outside $`S`$. The formula for $`\Phi(0)`$ follows from the local residues and the product formula for the rational differential multiplier. For $`\Re u>0,\ \Re v>1/2`$, put
```math
H_d(u,v)=\prod_{p\notin S}\alpha_p(u)
     \begin{cases}
      B_p(\chi_d(p)z)/(1-\chi_d(p)t),&p\nmid d,\\
      (1+\lambda)^{-2},&p\mid d .
     \end{cases}                                                     \tag{4}
```
The product means its continuation from absolute convergence, specified below. In the absolute region the local formulas (5), (8) of [`incidence-twisted-volume.md`](incidence-twisted-volume.md) give
```math
\frac{d}{b(d)}\mathcal V_d(u)
                   =\frac{\Phi(u)}{Z(u)} H_d(u,u).
```
By continuation this holds for real $`1/2<u<1`$. For $`0<u<1/2`$ reflect the Dirichlet function in the second variable, using its primitive even functional equation of sign one. This gives instead
```math
\begin{split}
     \frac{d^{1/2+u}}{b(d)}\mathcal V_d(u)
                 &=\Phi(u)\Psi(u)H_d(u,1-u),\\
     \Psi(u)&=\frac{\pi^{u-1/2}\Gamma((1-u)/2)}
             {\Gamma(u/2)\,\zeta(u)\prod_{p\in S}(1-p^{u-1})}
                 \ \sim\ -u/\kappa.
 \end{split}                                                        \tag{5}
```
In particular the omitted-prime factors of $`Z(u)`$ have canceled in (5).

The two-variable mean is
```math
\boxed{\begin{split}
  \mathcal H(u,v)&=\lim_{X\to\infty}\frac1X\sum_d^* H_d(u,v)\\
    &=\frac{\kappa}{h}
        \prod_{p\notin S}(1-\lambda)\alpha_p(u)
              \left[\frac{B_p(zt)}{1-t^2}
                              +\frac{\lambda}{(1+\lambda)^2}\right].
 \end{split}}                                                       \tag{6}
```
Here and in §3 the identities are locally uniform on
$`\Re u>0,\ \Re v>1/2`$. Formula (6) admits a version with any fixed finite product of test functions of the $`\chi_d(p)`$ at good primes. At each such prime replace the bracket by
```math
\frac12\frac{B_p(z)}{1-t}g_p(1)+
   \frac12\frac{B_p(-z)}{1+t}g_p(-1)+
                     \frac{\lambda}{(1+\lambda)^2}g_p(0).             \tag{7}
```
The untwisted simplification is the identity
```math
\frac12\left(\frac{B_p(z)}{1-t}+\frac{B_p(-z)}{1+t}\right)
                       =\frac{B_p(zt)}{1-t^2}.
```

## 3. Proof of the mean and its density restriction

Define
```math
\begin{split}
 D_0&=\prod_{p\notin S}(1-\lambda)(1+\lambda)^2 B_p(0),\\
 \gamma_p&=\frac{1-\omega_p}{B_p(0)},\qquad
 \delta_p=\frac{1}{(1+\lambda)^2 B_p(0)},\qquad
 \delta(d)=\prod_{p\mid d}\delta_p.
 \end{split}
```
The factors of $`D_0`$ are $`1+O(p^{-3/2})`$. We have
$`\gamma_p=\lambda a_p+O(\lambda)`$, $`\delta_p=1+O(\lambda)`$. Then
```math
H_d(u,v)=D_0 Z(1+u)Z(1+2u)\delta(d)\,Q_d(u,v),\qquad
  Q_d=L^S(v,\chi_d)\prod_{p\notin S}(1-\gamma_p\chi_d(p)p^{-u}).
```
The second product in $`Q_d`$ is $`L^S(E^{(d)},1+u)^{-1}`$ times an absolutely locally uniformly convergent product on $`\Re u>0`$. At unramified primes divide its local factor by $`F_p(\chi_d(p)z)`$, whose roots as a polynomial in $`\chi_d(p)z`$ have modulus $`\sqrt p`$. The error from one is $`O(p^{-1-\Re u}+p^{-1-2\Re u})`$, uniformly in $`d`$. At ramified primes both factors are one. This specifies (4) under elliptic RH. For real $`u>0,\ v>1/2`$ all the remaining factors and the two $`L`$-functions are positive by continuation from the right, since $`B_p(1)>0`$, $`B_p(-1)>0`$ by Hasse and no zero is crossed. In (5) the sign of $`\Psi`$ is negative, since $`\zeta(u)<0`$ on $`0<u<1`$ by the alternating series. Thus $`W_\sigma(d)>0`$.

We include details for the conductor-uniform approximation. For every fixed $`\rho>0`$ the assumed Riemann hypotheses imply
```math
|L^S(v,\chi_d)|+|L^S(E^{(d)},1+u)^{-1}|
       \ll_{\rho,\epsilon} (d(2+|\Im u|+|\Im v|))^\epsilon
                  \quad(\Re u\ge\rho,\quad \Re v\ge1/2+\rho).       \tag{8}
```
Here the elliptic conductor is $`N_E d^2`$ by the good-prime twist formula and the conditions at $`S`$. For a proof, use the completed functional equations, Stirling and Phragmén–Lindelöf from absolute convergence to obtain a polynomial upper bound in conductor and height on any fixed vertical strip. For either full function let $`\beta`$ be its central line and take the holomorphic logarithm on $`\Re s>\beta`$ from the Euler branch. On disks centered at $`3+i\tau`$ of radius $`3-\beta-\rho/4`$ its real part is $`O_\rho(\log(d(2+|\tau|)))`$. We may take $`0<\rho<1/4`$. Borel–Carathéodory gives the same bound in modulus at radius $`3-\beta-\rho/2`$, with a bounded central logarithm. At radius $`1/2`$ the logarithm is bounded by absolute convergence. The three-circles inequality now bounds the logarithm at radius $`3-\beta-\rho`$ by a fixed power less than one of $`\log(d(2+|\tau|))`$. This proves (8), also for reciprocals. The omitted factors at $`S`$ are harmless.

For $`u,v`$ on the indicated closed half-planes and bounded in imaginary part, write the coefficients in the region of absolute convergence as
```math
Q_d(u+s,v+s)=\sum_{l\ge1} c_l(u,v)\chi_d(l)\,l^{-s},\qquad
  c_l={\bf1}_{(l,S)=1}\sum_{mn=l}\mu(m)
         \left(\prod_{p\mid m}\gamma_p\right)m^{-u}n^{-v}.
```
Here $`(l,S)=1`$ means coprime to all primes in $`S`$, and $`\mu`$ is the Möbius function. We have $`|c_l|\ll_\epsilon l^{-1/2-\rho+\epsilon}`$, by Hasse and the elementary divisor bound. Take $`N=X^{1/16}`$. Uniformly for admissible $`1<d\le X`$, Mellin inversion of the exponential gives
```math
Q_d(u,v)=\sum_{l\le N^2} c_l(u,v)\chi_d(l)e^{-l/N}
                              +O_\rho(X^{-c_\rho})                 \tag{9}
```
for some $`c_\rho>0`$. Indeed shift the integral of
$`Q_d(u+s,v+s)\Gamma(s)N^s`$ from $`\Re s=2`$ to $`-\rho/2`$. Only the pole at zero is crossed. Bound the new integral by $`O_\epsilon(N^{-\rho/2} X^\epsilon)`$ using (8), and the tail on the sum by exponential decay. This proves (9).

For $`j=1,2`$ and $`l`$ prime to $`S`$, elementary orthogonality gives
```math
\frac1X\sum_d^*\delta(d)^j\chi_d(l)
   =\frac\kappa h\,{\bf1}_{l=\square}
       \prod_{p\notin S}(1-\lambda)
                (1+\lambda\delta_p^j{\bf1}_{p\nmid l})
                +O_\epsilon(l X^{-1/2+\epsilon}).                   \tag{10}
```
To prove this, use $`M_0=8\prod_{p\in S,\ p>2}p`$ and expand the condition on admissible units by the $`h`$ characters of the unit square-class group modulo $`M_0`$. At $`l`$ use the odd Jacobi symbol $`(d/l)`$. Extend $`\delta_p=1`$ on $`S`$. Write the multiplicative weight supported on squarefree integers with values $`\delta(d)^j`$ as $`1*f_j`$ in Dirichlet convolution. Thus
$`f_j(p)=\delta_p^j-1,\ f_j(p^2)=-\delta_p^j`$ and $`f_j(p^k)=0`$ for $`k\ge3`$. In particular
$`\sum |f_j(a)|a^{-1/2-\epsilon}<\infty`$.
For $`d=ab`$, fix $`a`$ and sum in $`b`$ over periods of length $`M_0 l`$. Only the trivial square-class character and a square $`l`$ give a nonzero mean, imposing coprimality to $`M_0l`$ on $`a,b`$. The incomplete-period error before division is $`O_\epsilon(l X^{1/2+\epsilon})`$, and extending the main term to all $`a`$ has error of the same order by the convergent sum. Multiplication of the remaining Euler factors gives (10). Excluding $`d=1`$ costs $`O(X^{-1})`$.

Insert (9) into the first moment, and into the absolute square for the second moment. Errors in (9) are negligible in mean square because (10) at $`l=1,j=2`$ bounds the mean of $`\delta(d)^2`$. The error in (10) for the squared polynomial is
```math
\ll X^{-1/2+\epsilon}
                 \left(\sum_{l\le X^{1/8}} l |c_l|\right)^2=o(1),
```
and the first-moment error is smaller. The principal series in the second moment converges absolutely. Indeed $`l_1 l_2`$ square means $`l_1=m a^2,\ l_2=m b^2`$ with the same squarefree $`m`$. The coefficient bound with $`\epsilon<\rho`$ is summable over $`m,a,b`$. The first moment uses only $`l`$ square and is also absolutely summable. This proves
```math
\frac1X\sum_d^* |H_d(u,v)|^2\ll_{u,v}1             \tag{11}
```
and permits passage to the Euler factors in the first moment. For (10) with $`j=1`$, the local weights for $`1,-1,0`$ are $`(1-\lambda)/2,(1-\lambda)/2,(1-\lambda)\lambda\delta_p`$. Multiplying back the local constants of $`H_d`$ gives (6) and (7). To include fixed tests in the argument, expand each as a polynomial of degree at most two in $`\chi_d(p)`$ and apply (10) at the resulting fixed multiples of $`l`$. The square conditions still give summable principal terms.

Finally the density hypothesis and Cauchy–Schwarz in (11) remove all twists of rank exceeding one in these means, also after insertion of fixed tests. The implied bound need not be uniform in the shift as $`u\to0`$, or in the number of tested primes. All limits below are taken in the indicated order.

## 4. Duplication and the continued first mean

Put $`\mathcal V_1^S(u)=\mathcal V_1(u)/\Phi(u)`$, with cancellation of the same local factors, and
```math
P(u)=\prod_{p\notin S}
       \frac{1-\lambda}{1-\lambda z^2}
        \left(1+\frac{\lambda(1-z^2)}{(1+\lambda)^2 B_p(z^2)}\right).
```
At $`v=u`$, (6) gives
```math
\boxed{\displaystyle
 A(u)=\frac\kappa h\,\Phi(u)\mathcal V_1^S(2u)
        \frac{Z(2u)}{Z(u)}
        \frac{Z(1+u)}{Z(1+4u)\,Z(1+2u)}\,P(u).}                     \tag{12}
```
Indeed $`A=\Phi\mathcal H(u,u)/Z(u)`$. The local numerator of the bracket in (6) after multiplication by $`1-z^2`$ is
$`B_p(z^2)+\lambda(1-z^2)/(1+\lambda)^2`$.
The contribution of $`B_p(z^2)`$ uses
```math
\alpha_p(u)B_p(z^2)=
              J_{p,1}(2u)\frac{1-\lambda z^4}{1-\lambda z},
```
giving (12). In particular the ramified primes contribute the second term in this numerator. They cannot be dropped before extracting the zeta factors.

The product $`P`$ is holomorphic near zero with $`P(0)=1`$. For $`\Re u\ge-\delta`$ with sufficiently small $`\delta>0`$, $`B_p(z^2)`$ is bounded away from zero. This follows at the large primes by Hasse and at the others by $`B_p(\pm1)>0`$ and the affine form of $`B_p`$. The local factor differs from one by $`O_\delta(p^{-3/2+4\delta})`$, by cancellation of the terms $`\lambda(z^2-1)`$ and $`\lambda(1-z^2)`$. This also continues the product from the initial region. The formula for the untwisted volume in [`incidence-twisted-volume.md`](incidence-twisted-volume.md) gives $`\mathcal V_1(2u)\sim (V/C)(2u)^{-r}`$. Now $`Z(2u)/Z(u)\to2^{|S|}`$, $`Z(1+u)/Z(1+4u)\to4`$, $`1/Z(1+2u)\sim2u/\kappa`$, and $`\Phi(u)/\Phi(2u)\to1`$. These constants give (1).

For the finite group cutoff of [`incidence-character-zero.md`](incidence-character-zero.md), the same duplication occurs. With the additional weight $`1/b(d)`$ in that relative sum, change $`w_p`$ there to $`\lambda/((1-\lambda)(1+\lambda)^2)`$. All bounds in §§1–5 there remain valid, and (14) there uses $`D=\zeta`$ for this weight. Multiplying that limiting function back by the untwisted volume and using its scale gives
```math
\lim_{X\to\infty}\frac1{\log X}
        \sum_{d\in\mathcal D_X}\frac{\mathcal V_d(u)}{b(d)}
                    = e^\gamma A(u)                               \tag{13}
```
near one. Indeed each good factor $`1+w_p`$ from the scale cancels the denominator in the limiting mean. The remaining factor $`1-\lambda`$ is exactly the natural density factor of (6), and the missing primes in the scale give $`\kappa`$. The extra $`d=1`$ term vanishes after division. This comparison only uses the unrestricted families.

## 5. The reflected local law

Set $`u=\sigma,\ v=1-\sigma`$, so $`zt=\lambda`$. The bracket in (6) becomes
```math
D_p(\sigma)=\frac{1-\lambda}{1-t^2}
                              +\frac{\lambda}{(1+\lambda)^2},         \tag{14}
```
since $`B_p(\lambda)=1-\lambda`$. Thus **all good elliptic traces disappear from the untested reflected mean**. More explicitly, for $`0<\sigma<1/2`$ we have
```math
\begin{split}
 B(\sigma)&=\lim_{X\to\infty}\frac1X\sum_d^* W_\sigma(d)
  =-\frac\kappa h\Phi(\sigma)\Psi(\sigma)
             Z(1+\sigma)Z(1+2\sigma)\prod_{p\notin S} q_p(\sigma),\\
 q_p(\sigma)&=(1-\lambda)^2(1+\lambda)^2 D_p(\sigma).
 \end{split}                                                        \tag{15}
```
Here use the formula defining $`W_\sigma`$ also for $`\sigma\ge1/8`$. The product is positive and locally absolutely convergent by $`q_p=1+O(p^{-2}+p^{-2+2\sigma})`$. Furthermore
```math
B(\sigma)\sim\frac{\Phi(0)\kappa^2}{2h\sigma}
                    \prod_{p\notin S}(1-\lambda)^2(1+2\lambda).
```
In particular at fixed $`0<u<1/2`$, partial summation of (15) yields
```math
\frac1X\sum_d^* \frac{d}{b(d)}\mathcal V_d(u)
             \sim -\frac{B(u)}{3/2-u}\, X^{1/2-u}.
```
This proves the divergence in §1, including after the low-rank restriction. The two mean formulas have simple poles of opposite residue at $`u=1/2`$ when written with the same sign convention for the volume. Indeed in (6) extract $`Z(2v)`$ near $`(u,v)=(1/2,1/2)`$. The remaining good product converges absolutely there with positive factors at the real center, since the error after extraction is $`O(p^{-3/2+\epsilon})`$ in a sufficiently small neighborhood. The inputs $`v=u`$ and $`v=1-u`$ approach the pole in opposite directions. Also $`\Psi(1/2)=1/Z(1/2)`$.

Normalize the positive weights $`W_\sigma`$ on the finite set in the sum by their total. Equations (6) and (7) give independent limiting local laws in the sense of all fixed finite sets of good primes. They have probabilities
```math
\begin{split}
  P_{p,\sigma}(\pm1)&=\frac{B_p(\pm z)}{2(1\mp t)D_p(\sigma)},\\
  P_{p,\sigma}(0)&=\frac{\lambda}{(1+\lambda)^2D_p(\sigma)} .
 \end{split}
```
Consequently, as $`\sigma\downarrow0`$,
```math
\boxed{\displaystyle
  (P_{p,\sigma}(1),P_{p,\sigma}(-1),P_{p,\sigma}(0))
     \longrightarrow
       \left(\frac{p+1-a_p}{2(p+2)},\frac{p+1+a_p}{2(p+2)},
                    \frac1{p+2}\right).}                            \tag{16}
```
The two numerators $`p+1\mp a_p`$ count the original and nonsplit quadratic twist points over $`\mathbb F_p`$. These probabilities are obtained with the conductor weight of (5). Without the compensating $`d^{1/2+\sigma}`$, a different conductor average would be required.

## 6. A positive formula on the left of the pole

Take $`0<\sigma<1/8,\ \theta>\sigma`$ and write $`x=p^{-\theta}, z=p^{-\sigma}, t=\lambda/z`$. For $`p\le Y`$ in the mean with $`K_{\theta,Y}`$, the factor $`q_p`$ of (15) becomes
```math
\begin{split}
 Q_p&=q_p(\sigma)\left(1+x(2P_{p,\sigma}(1)-1)\right)\\
    &=(1-\lambda)^2(1+\lambda)^2
         \left[(1-x)D_p(\sigma)+x\frac{B_p(z)}{1-t}\right].
 \end{split}
```
For $`p>Y`$ it stays $`q_p`$. Define
```math
C_p=\frac{(1-\lambda x)(1-\lambda xz)(1-\lambda x^2z^2)}
                   {1-\lambda x/z}\,F_p(xz),\qquad
  \mathcal P(\sigma,\theta)=\prod_{p\notin S}Q_p/C_p .
```
Then $`\mathcal P`$ converges absolutely, with $`\mathcal P(\sigma,\theta)\to1`$ as both parameters decrease to zero. Indeed
```math
2P_{p,\sigma}(1)-1
     =t-\lambda-\lambda z-\lambda a_p z+O(p^{-3/2}).
```
To verify this, write the left side as
$`B_p(z)(1+t)/[1-\lambda+\lambda(1-t^2)/(1+\lambda)^2]-1`$.
The denominator is $`1+O(p^{-2})`$. Use
$`1-\omega_p=\lambda(1+a_p)+O(p^{-3/2})`$ and $`zt=\lambda`$.
Since $`q_p=1+O(p^{-7/4})`$, the resulting expansion of $`Q_p`$ agrees with $`C_p`$ up to $`O(p^{-3/2})`$, uniformly in the indicated range. In $`C_p`$ the term $`\lambda x^2 z^2`$ of $`F_p(xz)`$ cancels the corresponding first-order term of the other factors. All denominators and $`C_p`$ are bounded away from zero for $`p\ge5`$. At $`\sigma=\theta=0`$ both $`Q_p`$ and $`C_p`$ equal $`(1-\lambda)^2 F_p(1)`$, proving the limit.

For the product of $`F_p(xz)`$ in increasing prime order we use elliptic RH. Here are convergence details. The logarithmic derivative of $`L(E,s)`$ is $`O_\eta(\log(2+|\Im s|))`$ on $`1+\eta\le\Re s\le2`$ by the disk bounds of (8) and Cauchy's estimate. Its negative has Dirichlet coefficients supported on prime powers, $`O(\sqrt n\log n)`$. Truncated Perron inversion at $`R`$ a half-integer, from real part two and height $`R^3`$, followed by shifting to $`1+\eta`$, gives a summatory bound $`O_\eta(R^{1+\eta}\log^2(2R))`$ for $`0<\eta<1/2`$. In detail the truncation error away from $`[R/2,2R]`$ is $`O(R^2/R^3)`$ by absolute summability at two. Inside this interval sum the bound
$`O(\sqrt R\log R\,R/(R^3|n-R|))`$. The horizontal sides have cost $`O_\eta(R^2\log R/R^3)`$, and the new vertical side gives the displayed bound. Prime powers of exponent at least two contribute $`O(R\log^2(2R))`$ by absolute values. Partial summation now gives convergence of $`\sum_p a_p p^{-1-\sigma-\theta}`$ for the good primes, locally uniformly for positive $`\sigma+\theta`$. Higher powers in the logarithm are absolutely convergent there. The product therefore equals $`L^S(E,1+\sigma+\theta)^{-1}`$ by continuation.

As $`\theta>\sigma`$, all ordinary factors of $`C_p`$ converge absolutely. Letting $`Y\to\infty`$ in the mean thus gives
```math
\boxed{\begin{split}
 M(\sigma,\theta)
 &= -\frac\kappa h\,\Phi(\sigma)\Psi(\sigma)\mathcal P(\sigma,\theta)\\
 &\quad{}\times
 \frac{Z(1+\sigma)Z(1+2\sigma)Z(1+\theta-\sigma)}
 {Z(1+\theta)Z(1+\theta+\sigma) Z(1+2\theta+2\sigma)
                 L^S(E,1+\theta+\sigma)} .
 \end{split}}                                                       \tag{17}
```
The ratio of the six ordinary factors is equivalent to
$`\theta(\theta+\sigma)^2/(\sigma^2(\theta-\sigma))`$, since the residues $`\kappa`$ cancel. Also $`-\kappa\Psi(\sigma)\sim\sigma`$ and
$`\Phi(\sigma)/L^S(E,1+\theta+\sigma)\sim V/(C(\theta+\sigma)^r)`$.
This proves (2) and (3). Even when $`\theta-\sigma`$ tends to zero faster than the other parameters the relative error tends to zero, by the uniform product estimate above.

## 7. Scope of the arithmetic comparison

For each **fixed** twist in the restricted family, the individual leading term in [`incidence-twisted-volume.md`](incidence-twisted-volume.md) and the low-rank leading formula give
```math
\lim_{\sigma\downarrow0}\sigma^j W_\sigma(d)
   =\frac{\sqrt d}{b(d)}
        \frac{\#E^{(d)}(\mathbb Q)_{\rm tors}^2}
          {\operatorname{Reg}_{E^{(d)}}\,\#\operatorname{Sha}(E^{(d)})}.
                                                                    \tag{18}
```
Use regulator one in rank zero. But for even sign, taking the $`\sigma`$ limit first in (3) at any fixed $`X,Y`$ gives zero, by (18) and boundedness of the finitely many local factors. There is a separate obstruction even for fixed shift. For $`0<\theta<1/2`$ and each $`d>1`$,
```math
K_{\theta,Y}(d)\longrightarrow0.            \tag{19}
```
Indeed beyond the fixed prime divisors of $`d`$,
$`2{\bf1}_{\chi_d(p)=1}-1=\chi_d(p)`$.
By Dirichlet RH and the same Perron proof as in §6, now with central line $`1/2`$ and coefficients bounded by $`\log n`$, the sum of $`\chi_d(p)p^{-\theta}`$ through $`Y`$ is $`O_{d,\theta,\eta}(Y^{1/2-\theta+\eta})`$ for each $`\eta>0`$. For large $`p`$ use
$`\log(1+\chi_d(p)p^{-\theta})\le\chi_d(p)p^{-\theta}-p^{-2\theta}/3`$.
Chebyshev's lower bound gives $`\sum_{p\le Y}p^{-2\theta}\gg Y^{1-2\theta}/\log Y`$, which dominates for $`\eta<1/2-\theta`$. This proves (19). In particular at $`\theta=2\sigma`$, reversing the two inner limits in (3) gives zero as well.

Thus (3) does provide a positive normalization using only low-rank twists as its varying curves. Its proof evaluates their weighted limit by extracting the original Euler factors in (17). It does not evaluate the same limit by the rational Mordell–Weil lattice and the torsors of the original curve. In particular it supplies no justification for replacing all shifted weights by the individual central values of (18).

## Finite checks

The companion script [`incidence-character-law-check.py`](../checks/incidence-character-law-check.py) uses $`Y^2=X^3-X+1`$ at 22 good primes. It counts all allowed residues modulo $`p^2`$, suppressing only zero, then verifies 352 two-variable local means, 88 local duplications and 88 reflected laws with their tilted products over the rationals. At $`x=z=1`$ it checks (16) and $`Q_p=C_p`$. The checks concern the finite factors and do not verify a uniform limit or any Riemann hypothesis.
