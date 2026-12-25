# A divisor-weighted twist sum with finite Selmer denominators

Proof attempt. This version of [`cassels-double-mean.md`](cassels-double-mean.md) uses all squarefree twists divisible by the first parameter in a fixed progression. It avoids the prime-twist ERH input and the multiplicative prime assumption of that version. It uses the progression estimate (1) of [`progression.md`](progression.md) at orders zero and one, the proposed intrinsic distribution in [`cassels-intrinsic.md`](cassels-intrinsic.md) and the ordinary low analytic rank implications and full rank-zero and rank-one formulas for the twists. All these are inputs, without independent verification here. The finite Selmer formula is (1) of [`cassels-quadratic.md`](cassels-quadratic.md).

## 1. Definitions and proposed limit

Take $`A/\mathbb Q`$ with full $`S_3`$ image on $`A[2]`$ and equal positive ranks $`r`$. Write $`m=\dim V`$ for its two-Selmer dimension, $`t`$ for its torsion order, $`P_A`$ for its Tamagawa product, $`\Omega_A`$ for its full period and $`R_A`$ for its regulator with the full canonical logarithmic $`x`$-height $`h`$. Write $`C_A=L^{(r)}(A,1)/r!`$ and put $`e=r\bmod2`$, the derivative order on the twists. Initially assume finite Sha for $`A`$, so that $`e=m\bmod2`$ by alternation. Use
```math
\kappa=1-\frac34\frac{(2^r-1)(2^e-1)}{2^m-1}.
```
Let $`H=24N_A`$ and choose $`\alpha,\gamma>0`$ such that $`8\alpha+14\gamma<1`$. Put $`X=Y^\alpha,\ T=\gamma\log Y`$. Use the shell $`\mathcal D_X`$ of squarefree $`X<d\le2X,\ d\equiv1\bmod H`$ supported on three-cycle primes outside $`H`$. Put $`K_d=\mathbb Q(\sqrt d)`$. For a positive integer $`j`$ tending to infinity at any rate put $`N=2^{j-1}\operatorname{oddpart}(j!)`$, and as in the double mean note write
```math
B_j(d)=\frac{t\,S_N(A_d)}{S_{2N}(A/K_d)},\qquad
          W(d)=\prod_{p\mid d}\frac{p L_p(A,1)}{1-1/p},
                       \quad L_p(A,1)=\frac p{\# A(\mathbb F_p)} .
```
Here $`S_n`$ is the finite Selmer cardinality. In particular $`W(d)\ll_\epsilon d^{1+\epsilon}`$.

Use nonnegative smooth tests $`\Phi`$ of integral one supported in $`(1,2)`$, and $`w`$ equal to one near zero supported in $`(-1,1)`$. For positive squarefree $`n\equiv1\bmod H`$, write $`\chi_n=(n/\cdot)`$. Give $`n`$ mass
```math
v(n)=\frac{H\,\Phi(n/Y)}{2Y(\log Y)^e}
          \frac{P_{A_n} R_{A_n}\#\mathrm{Ш}(A_n)}
                       {\#A_n(\mathbb Q)_{\rm tors}^2\sqrt n}
```
when its analytic rank is $`e`$, with regulator 1 in rank zero. Give it zero mass in every other case. The arithmetic input is equivalently
```math
v(n)=\frac{H\,\Phi(n/Y)}{2Y(\log Y)^e}
                                \frac{L^{(e)}(A_n,1)}{\Omega_A}.  \tag{1}
```
Indeed the sign on the progression is $`(-1)^e`$ and the full period is $`\Omega_A/\sqrt n`$. No arithmetic leading term input on a higher-rank twist is used.

For each pair $`d\mid n`$ define multiplicative coefficients $`f_{n,d}(l)`$ by the local polynomial 1 at $`p\mid Hd`$ and at every other prime by
```math
1+\frac{\chi_n(p)}{b_p}y+
          \left(\frac{\chi_n(p)^2}{b_p}-1\right)y^2,\qquad
                  b_p=1-1/p .
```
The coefficient at $`p^i`$ is the coefficient of $`y^i`$. In particular primes of $`d`$ are omitted, even though each divides $`n`$. Set
```math
\mathcal T(n,d)=\sum_l f_{n,d}(l)
            \sum_{P,Q\in A(\mathbb Q)}
             w\left(\frac{\log l+\pi h(P)/N^2+\pi h(Q)}{T}\right),
 \qquad
           c_w=1+e\,r\gamma\int_0^\infty w(x)\,dx .
```
The proposed assertion is
```math
\boxed{\displaystyle
 \frac{1}{P_A\kappa c_w\,|\mathcal D_X|}
   \sum_n v(n)\!
      \sum_{\substack{d\mid n\\d\in\mathcal D_X}}
        B_j(d)W(d)\,\mathcal T(n,d)
        \ \longrightarrow\
                \frac{C_A t^2}{\Omega_A R_A P_A\#\mathrm{Ш}(A)} .}        \tag{2}
```
The sum uses actual low-rank twist masses at the center, the two Selmer counts in $`B_j`$, rational point heights and finite local data. The extra term of $`c_w`$ is needed at order one because the width of the height cutoff is proportional to $`\log Y`$.

## 2. Conditional local polynomial calculation

Write $`s`$ for the auxiliary Mellin variable in the progression formula and $`z`$ for the Dirichlet variable of the index $`l`$. At a good prime off $`H`$ put
```math
K_p(s)=\frac{1+p^{-1-2s}}{(1+p^{-1-2s})^2-a_p^2p^{-2-2s}},
 \qquad
 \mu_p(s)=\frac{a_p p^{-1-s}}{1+p^{-1-2s}},\qquad
 D_p(s)=b_p(K_p(s)+1/p).
```
These agree with the even series, odd-to-even ratio and local density factor of the progression note. For $`p\nmid Hd`$ set
```math
F_p(s,z)=1+
         \frac{K_p(s)}{D_p(s)}\mu_p(s)p^{-z}
                 +\left(\frac{K_p(s)}{D_p(s)}-1\right)p^{-2z}.
```
Let $`F_d(s,z)=\prod_{p\nmid Hd}F_p(s,z)=\sum_l a_d(s,l)l^{-z}`$ initially for $`\Re z`$ large. Define
```math
\begin{split}
  M_d(s)&= e^{s^2}\Gamma(1+s)
      \left(\frac{\sqrt{N_A}}{2\pi}\right)^s
      \left(\int\Phi(u)u^s\,du\right)
       \prod_{p\mid H} L_p(A,1+s)
       \prod_{p\nmid Hd}D_p(s)\prod_{p\mid d} b_p/p ,\\
  \mathscr R_e g&=\operatorname{Res}_{s=0}
                      \frac{Y^s g(s)}{(\log Y)^e s^{1+e}}
                       =g(0)+\frac{e}{\log Y}g'(0).
 \end{split}
```
For $`l\le e^T`$ coprime to $`Hd`$ the progression estimate gives
```math
\sum_{d\mid n}v(n)f_{n,d}(l)
     =\frac1{\Omega_A}\mathscr R_e\!\left(M_d(s)a_d(s,l)\right)
        +O_\epsilon\!\left(
             Y^{-1/6+\epsilon}d^{1/3}l^{4/3+\epsilon}\right).       \tag{3}
```
In the sum on the left $`d`$ is held fixed and $`n`$ varies.

To see this, let $`g=\operatorname{rad}(l)`$. At each $`p\mid g`$ choose the ramified case or one of the unit residue classes. If $`q\mid g`$ consists of the ramified primes then the modulus is $`Hg/q`$ and the divisibility integer is $`dq`$, coprime to that modulus. Their product is $`Hdg\le Y^{1/2}`$ for large $`Y`$. There are $`g`$ total choices and the test has size $`O_\epsilon(l^\epsilon)`$. Locally each ramified prime contributes $`b_p/p`$. The two unit signs after summation over the classes contribute $`b_p K_p(s)(1\pm\mu_p(s))/2`$ each. Weighting by the local polynomial and adding the three contributions gives $`D_p(s)F_p(s,z)`$. At $`p\mid d`$ only $`b_p/p`$ remains. These observations give (3), including the derivative in the residue. For $`l`$ meeting $`Hd`$ the coefficient is zero.

The height cut counts $`O_A(N^r T^r)`$ pairs of points, and $`N^r B_j(d)\le t`$ by the finite Selmer ratio. The average of the total errors in (3) after weighting by $`B_j(d)W(d)`$ is bounded by
```math
O_\epsilon\left(
                    T^r Y^{-1/6+\epsilon} X^{4/3+\epsilon}
                                    e^{(7/3+\epsilon)T}\right)=o(1)
```
for sufficiently small $`\epsilon`$ by the scale inequality.

## 3. The two variables at zero

The central local identity is
```math
D_p(s)F_p(s,0)=L_p(A,1+s).
```
In particular for
```math
G_d(s,z)=W(d)M_d(s)F_d(s,z)
```
there is a factorization near the origin
```math
G_d(s,z)=L(A,1+s+z)\,J_d(s,z),
                           \qquad J_d(0,0)=1 .                    \tag{4}
```
Here are the analytic details. First take $`d=1`$. Apart from the factors on $`H`$ and the smooth archimedean factors, $`M_1(s)`$ is $`K^H(s)=\prod_{p\nmid H}K_p(s)`$ times the absolutely convergent correction $`\prod D_p(s)/K_p(s)`$. The latter local ratios are $`1+O(p^{-2+2\epsilon_0})`$ for $`|\Re s|\le\epsilon_0`$. This uses $`K_p(s)-1=O(p^{-1+2\epsilon_0})`$. As in the sign trace note,
```math
F_1(s,z)=\frac{L^H(A,1+s+z)}{K^H(s+z)}
                   \prod_{p\nmid H}\frac{F_p(s,z)}{1+\mu_p(s+z)} .
```
Indeed the difference between $`\mu_p(s)p^{-z}`$ and $`\mu_p(s+z)`$ is $`O(p^{-3/2+6\epsilon_0})`$ for $`|\Re s|\le\epsilon_0,\ \Re z\ge-\epsilon_0`$. The remaining corrections in $`F_p`$ have size $`O(p^{-2+4\epsilon_0})`$. Choose $`\epsilon_0`$ sufficiently small. The finitely many local denominators can be kept nonzero in the neighborhood of zero used for (4). The symmetric-square input makes $`K^H`$ regular and nonzero there. These formulas give the analytic factorization. At $`z=0`$ the two correction products cancel by the local identity, and the archimedean factor is 1 at $`s=0`$.

For general $`d`$, multiply the resulting $`J_1`$ by
```math
\prod_{p\mid d}\frac{L_p(A,1)}
                                      {D_p(s)F_p(s,z)} .
```
Each of these factors is one at the origin. In a fixed smaller polydisc their product is bounded by
```math
B(d)=\prod_{p\mid d}(1+C p^{-\sigma})
```
for some $`C,\sigma>0`$. This follows from the local formulas for large primes and by shrinking the polydisc for the others. By §4 of [`cassels-double-mean.md`](cassels-double-mean.md) the averages of $`B(d)`$ stay bounded. Thus (4) gives, with some $`b_d=O(B(d))`$,
```math
\begin{split}
       G_d(0,z)&=C_A z^r+O(B(d)|z|^{r+1}),\\
       \partial_s G_d(0,z)&=r C_A z^{r-1}+b_d z^r
                                      +O(B(d)|z|^{r+1}).           \tag{5}
 \end{split}
```
All fixed higher Taylor coefficients needed after the leading ones are likewise $`O_J(B(d))`$ by Cauchy's formula.

For use on $`0<\Re z\le1`$, both left sides of (5) are bounded by $`B(d)(1+|\Im z|+1/\Re z)^C`$ after increasing the constants. One can avoid any division by $`F_p(s,z)`$ on this larger region. Retain the products over $`p\nmid Hd`$ in the factorization above and delete the main factors $`1+\mu_p(s+z)`$ at $`p\mid d`$; their inverses stay bounded by $`1+O(p^{-\sigma})`$ for large primes and have no poles on this region at $`s=0`$ by the good Euler roots. The $`s`$ derivative is bounded by Cauchy's estimate on a disc of radius a sufficiently small fixed multiple of $`\Re z`$, using the polynomial bounds for $`L`$ and the absolutely convergent reciprocal even product there. This supplies the strip bounds without needing a zero-free region on the boundary.

## 4. The extra derivative term

Insert the model part of (3), write
$`\widetilde w(v)=\int_{\mathbb R} w(x)e^{vx}dx`$, and use the height theta function (3) of the double mean note. After removing $`N^r B_j(d)/\Omega_A`$ the answer for each $`d`$ is
```math
\frac1{2\pi i}\int_{\Re v=1}
       \widetilde w(v) \frac{\Theta_N(v/T)}{N^r}
       \left(G_d(0,v/T)+\frac{e}{\log Y}\partial_sG_d(0,v/T)\right)dv .
```
The shift from absolute convergence follows by the strip bounds of §3. The tails $`|v|>T^{1/4}`$ cost $`O_J(B(d)T^{-J})`$ for every fixed $`J`$, since the direct theta bound after division by $`N^r`$ is $`O(T^r)`$. On the remaining portion use Poisson summation, replacing $`\Theta_N(z)/N^r`$ by $`t^2/(R_A z^r)`$ with exponentially small error, uniformly for all $`N\ge1`$.

For $`z=v/T`$ the first term of (5) thus contributes $`t^2 C_A/R_A`$, using $`w(0)=1`$. The singular term of the derivative after dividing by $`z^r`$ contributes the extra multiplier
```math
\frac{e r T}{\log Y}\,\frac1{2\pi i}
                      \int_{\Re v=1}\frac{\widetilde w(v)}v\,dv
                     =e r\gamma\int_0^\infty w(x)\,dx .
```
The identity follows by writing $`1/v=\int_0^\infty e^{-uv}\,du`$ and using the rapid decay on the line. The regular constant of the derivative costs $`O(B(d)/\log Y)`$. Positive powers of $`v`$ have zero moments since $`w`$ is flat at zero. Taylor bounds in (5) suffice for an averaged $`o(1)`$ error. This gives precisely $`t^2 C_A c_w/R_A`$ up to that error.

Consequently the expression in (2) equals
```math
\frac{C_A t^2}{\Omega_A R_A P_A\kappa}
             \frac1{|\mathcal D_X|}\sum_{d\in\mathcal D_X}
                              N^r B_j(d)+o(1).                    \tag{6}
```
The error estimates up to this point are uniform in the Selmer level and require no distribution hypothesis. In fact (6) remains valid with $`B_j(d)`$ replaced everywhere by any coefficients bounded in absolute value by a fixed constant times $`N^{-r}`$, independent of $`n`$. The distribution input enters only when evaluating the last average. By §5 of the double mean note it tends to $`\kappa/\#\mathrm{Ш}(A)`$. This proves (2) under the stated inputs. If Sha is infinite and the other hypotheses except its finiteness hold, the same argument through (6) gives a zero limit since $`N^r B_j(d)\le t N^r/S_N(A)\to0`$.

The uniformity in the last paragraph is a limitation. It shows that varying a bounded weight on the divisor alone cannot couple its mean to the oscillation among the remaining twists in this range. An independent evaluation giving one for the actual left side of (2) is still required.
