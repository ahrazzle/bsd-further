# Nonsplit pencil values and a common finite Selmer limit

The split value at $`s=1`$ of the simultaneous Fourier table in [`incidence-character-pencil-saddle.md`](incidence-character-pencil-saddle.md) loses all positive content exponents. A nonsplit value recovers a scalar $`U_p(q)`$ whose real endpoint is $`p(p+1)/((p-1)\#E(\mathbb F_p))`$. The product over primes has a finite nonzero boundary value exactly at analytic rank two, with the real leading coefficient in that value.

We give two finite uses of the **same Taylor coefficients**. The first is a test on the residual quadratic divisor of each Selmer contact section. The second is a sum with a cutoff on the full integer index. Together they give a single limit with the arithmetic normalization of [`incidence-character-discriminant-height.md`](incidence-character-discriminant-height.md). The main finite limit needs modularity of $`E/\mathbb Q`$ and no Riemann hypothesis. An optional smaller cutoff for the first use needs quadratic RH. The comparison of the limit with the real period is open.

## 1. The local scalar at $`s=1`$

Fix an odd good prime. Put
```math
\lambda=1/p,\qquad \eta=\sqrt\lambda,\qquad d=a_p/p,\qquad
 P_p(q)=1-dq+\lambda q^2,\qquad
 U_p(q)=\frac{h(\eta,q/\eta)}{1-q}.
```
Here $`h`$ is split-normalized as in (1) of the simultaneous table note. For an integer $`D\ne0`$ let $`\chi`$ be the quadratic character of its squareclass, trivial for a square. Put $`k_p=\lfloor v_p(D)/2\rfloor`$. Thus $`\chi(p)=0`$ for odd valuation, and at even valuation use the Legendre symbol of the unit part. Define
```math
\boxed{\displaystyle
  G_p(D;q)=(1+\lambda)
      \left(1-\frac{(1-\chi(p))\lambda^{k_p+1}}{1-\chi(p)\lambda}
                                                  (1-q)U_p(q)\right).} \tag{1}
```
For $`D=0`$ take $`G_p=1+\lambda`$.

For a primitive direction $`v_0`$ of the quadratic pencil, at a prime where that pencil has good reduction, $`D=F(v_0)`$ gives
```math
G_p(D;q)=\sum_{j\ge0}q^j
                      \sum_{l\ge0}p^{-l}b_{p^l}(p^j v_0),\qquad |q|<1.
                                                                    \tag{2}
```
Indeed the inner sums converge by (4) of the table note. The local primitive value there is (1) with $`q=0`$, by counting square roots modulo $`p^l`$. Up through $`v_p(D)`$ their number is $`p^{\lfloor l/2\rfloor}`$. Beyond it the number is zero for odd valuation, and $`p^{k_p}(1+\chi(p))`$ for even valuation. A zero discriminant uses the first rule for all depths. Now apply (5) of the table note at $`x=\eta,\ T=q`$, using $`h(1/\eta,\eta q)=1`$. The resulting Taylor identity gives (2) on the disk by the convergence below. In particular any nonsplit specialization recovers $`U_p`$ by a scalar subtraction and division in (1).

We also use (1) as a numerical test for arbitrary integral quadratic discriminants. Its coefficients depend on the choice of order, and its local split criterion is independent of that choice. This extension requires no Fourier identity on a bad covering model.

## 2. A recurrence regular at the endpoint

Set $`u_{-1}=0,\ u_0=1,\ B_0=0`$. For $`n\ge0`$ use
```math
\begin{aligned}
  u_{n+1}&=A_nu_n-B_nu_{n-1},\\
  A_n&=\frac{q(1-\lambda q^n)
          \{d+\lambda q^{n+1}[1-\lambda+\lambda(1+q)q^n]\}}
              {(1+\lambda q^{n+1})(1-\lambda^2 q^{2n+3})},\\
  B_n&=\frac{\lambda q^2(1-\lambda q^n)(1-\lambda q^{n-1})(1-q^n)}
               {(1+\lambda q^{n+1})(1-\lambda^2 q^{2n+3})}
                    \qquad(n\ge1).
 \end{aligned}                                                     \tag{3}
```
Then
```math
U_p(q)=\frac{\sum_{n\ge0}u_n}{1-\lambda^2q},
       \qquad
         U_p(1)=\frac{1+\lambda}{(1-\lambda)(1+\lambda-d)}
                =\frac{p(p+1)}{(p-1)\#E(\mathbb F_p)} .            \tag{4}
```
For the first formula multiply $`t_n`$ of (1) in [`q-hahn.md`](q-hahn.md) by $`(\lambda,q;q)_n`$, where $`(a;q)_n=\prod_{j<n}(1-aq^j)`$ starting at zero and multiple entries are multiplied. The recurrence becomes (3). The prefactor in $`h(\eta,q/\eta)`$ telescopes to $`(1-q)/(1-\lambda^2q)`$. At $`q=1`$ each $`B_n=0`$, and $`A_n=(d+\lambda+\lambda^2)/(1+\lambda)^2`$, giving the second formula by summing a geometric series.

Here is justification of the convergence and endpoint passage. Use the matrices with top row $`(A_n,-B_n)`$ and bottom row $`(1,0)`$. Uniformly on $`|q|\le q_0<1`$ their limit as $`n\to\infty`$ has top row $`(qd,-\lambda q^2)`$, and spectral radius $`|q|\sqrt\lambda`$ by Hasse. For $`q\to1`$ along the real interval, freeze $`v=q^n`$. The matrices are uniformly close to those with
```math
A(v)=\frac{d+\lambda v(1-\lambda+2\lambda v)}{(1+\lambda v)^2},
       \qquad B(v)=\frac{\lambda(1-\lambda v)(1-v)}{(1+\lambda v)^2}.
```
In this compact family $`0\le\lambda\le1/3,\ |d|\le2\sqrt\lambda,\ 0\le v\le1`$, we have
```math
0\le B<1,\qquad
  (1+\lambda v)^2(1+B-|A|)\ge 1+\lambda-|d|\ge(1-\sqrt\lambda)^2>0 .
```
These inequalities put both roots of $`z^2-Az+B`$ strictly in the unit disk. Indeed conjugate roots have modulus $`\sqrt B`$, and a real root of modulus at least one would force $`|A|\ge1+B`$.

For each compact family of limiting matrices just used, some fixed power has norm below $`1/2`$ uniformly, by the resolvent integral on a circle strictly between the maximum spectral radius and one. Near real $`q=1`$, over a block of that length $`v`$ varies by $`O(1-q)`$, uniformly in the starting index. Hence each block product has norm below $`3/4`$ for $`q`$ close enough to one. On a smaller closed disk $`|q|\le q_0<1`$ the same reasoning applies beyond a uniform initial segment using the first limit. This proves geometric decay for the $`u_n`$ on every such disk and uniformly for $`0\le q\le1`$, including all odd good $`p`$. On the real interval the $`j`$-th derivatives of the individual matrices are $`O_j((n+1)^j)`$ by (3). Differentiating a product leaves at most $`j`$ differentiated matrices, with geometric decay on each intervening subproduct and only polynomial losses in $`n`$. Thus all fixed real derivatives also converge uniformly.

## 3. Extracting the global leading coefficient

Fix a finite set $`S`$ containing all bad primes and all primes below $`1024`$. Additional primes, for instance those of bad reduction of a fixed pencil, are allowed. All constants with subscript $`E,S`$ below refer to fixed $`E,S`$, independently of the Selmer models. Let a superscript $`S`$ mean omission of factors in $`S`$, and put
```math
\kappa_S=\prod_{p\in S}(1-1/p),\qquad
  D_S=\prod_{p\in S}L_p(E,1)^{-1},\qquad
  b=\operatorname{ord}_{s=1}L(E,s),\quad C_E=\frac{L^{(b)}(E,1)}{b!}.
```
For the power series norm $`\|f\|_1=\sum_j|[q^j]f|`$, we have
```math
\begin{split}
   U_p(q)&=1+dq+d^2q^2+\lambda q^3+O_1(\lambda^{3/2}),\\
   \mathscr R_p(q)&=U_p(q)P_p(q)(1-\lambda q^2)(1-\lambda q^3)
                       =1+O_1(\lambda^{3/2}),\\
   \mathscr R_p(1)&=1-\lambda^2,\qquad p\notin S .
 \end{split}                                                       \tag{5}
```
Indeed in (3) the reciprocal denominator has norm at most $`((1-\lambda)(1-\lambda^2))^{-1}`$. Bounding every numerator factor in norm gives $`\|A_n\|_1\le2.1\sqrt\lambda,\ \|B_n\|_1\le2.1\lambda`$. Hence $`\|u_n\|_1\le(4\sqrt\lambda)^n`$ by induction, and $`u_n`$ vanishes to order at least $`n`$ at zero. In particular
```math
\|U_p-1\|_1\le\frac{1/7+\lambda^2}{1-\lambda^2}<1/5 .
```
For (5) expand $`u_1=dq+\lambda q^2+O_1(\lambda^{3/2})`$ and
$`u_2=d^2q^2-\lambda q^2(1-q)+O_1(\lambda^{3/2})`$. The endpoint is (4). The same errors in (5) hold with norm $`\sum_j(1+j)|[q^j]f|`$. To see this, the derivatives of $`A_n,B_n`$ have respective unweighted norms $`O((1+n)\sqrt\lambda), O((1+n)\lambda)`$ by geometric expansion of the denominators. Expanding the recurrence into products of steps of lengths one and two, the sum of the majorants of those products is at most $`(4\sqrt\lambda)^n`$. With one derivative it is bounded by a constant times $`(1+n)^2(4\sqrt\lambda)^n`$ by summing the differentiated positions. The first two terms can again be expanded directly.

For $`\Re z>1/2`$, absolute convergence now gives
```math
\mathcal U(z):=\prod_{p\notin S} U_p(p^{-z})
    = L^S(E,1+z)\zeta^S(1+2z)\zeta^S(1+3z)
                         \prod_{p\notin S}\mathscr R_p(p^{-z}).      \tag{6}
```
The right side continues the product to $`\Re z>0`$. The last product extends continuously to the closed half-plane and at zero is $`1/\zeta^S(2)`$, with bounded first derivative there from the right by $`\sum_p p^{-3/2}\log p<\infty`$. Therefore
```math
\boxed{\displaystyle
  \mathcal U(1/t)=
     \frac{C_E D_S\kappa_S^2}{6\zeta^S(2)}\,
                       t^{\,2-b}(1+O_{E,S}(t^{-1})) .}              \tag{7}
```
The variable here is $`z=2u`$ in the notation $`q=p^{-2u}`$ of the simultaneous equations. The factor six comes from the two zeta arguments.

## 4. A finite sum without elliptic RH

Define multiplicative $`c(n)`$ by $`c(1)=1`$, $`c(p^j)=[q^j]U_p`$ for $`j>0,\ p\notin S`$, and zero at positive powers of primes in $`S`$. For $`X\ge2`$ and $`t\ge1`$ put
```math
U_X(t)=\sum_{n\le X}c(n)n^{-1/t}.
```
Then
```math
\boxed{\displaystyle
  U_X(t)=\mathcal U(1/t)+O_{E,S}\!\left(
                      X^{-1/t}(1+t+\log X)^4\right).}              \tag{8}
```
In particular the cutoff is on the product of prime powers in a term. Taking every allowed power at every prime independently would not give (8).

Here are details of the cancellation used. By modularity let $`\sum_{n\ge1}a_n e^{2\pi i n z}`$ be the weight-two cusp form attached to $`E`$. The quantity $`\Im(z)|f(z)|`$ is bounded on the upper half-plane by invariance and decay at the finitely many cusps. Integrating at height $`1/x`$ against $`\sum_{n\le x}e^{2\pi n/x}e^{-2\pi i n u}`$ over $`0\le u\le1`$ gives $`\sum_{n\le x}a_n=O_E(x\log(2x))`$. The integral of the absolute value of the kernel is $`O(\log(2x))`$ by the finite geometric series. Partial summation gives $`O_E((1+\log x)^2)`$ for the sum of $`a_n/n`$ up to $`x\ge1`$. Removing $`S`$ only convolves by finitely supported coefficients. The zeta factors of (6) have nonnegative coefficients of total mass $`O(1+\log x)`$ each up to $`x`$, supported on squares and cubes respectively. The remaining product has absolutely summable coefficients by (5). Thus
```math
\sum_{n\le x}c(n)\ll_{E,S}(1+\log x)^4 .
```
The Dirichlet series coincides with (6) by continuation throughout $`\Re z>0`$. Partial summation from $`X`$ to infinity at $`z=1/t`$ proves (8).

## 5. The finite residual quadratic test

Take integers $`L\ge t\ge2`$, an integer $`D`$ with $`|D|\le e^L`$, and
```math
X=2^{t^2 L^2},\qquad q_p=p^{-1/t}.
```
For $`p\notin S,\ p\le X`$, use only the Taylor polynomial
```math
U_p^{[X]}(q)=\sum_{j\ge0:\ p^j\le X}c(p^j)q^j .
```
Let $`G_p^{[X]}`$ be (1) with this polynomial replacing $`U_p`$. Form the positive real number
```math
V_X(D;t)=\prod_{\substack{p\le X\\p\notin S}}
             \frac{1-\lambda^2}{(1-\lambda q_p)G_p^{[X]}(D;q_p)}.
                                                                    \tag{9}
```
Uniformly for all sufficiently large $`L`$, we have
```math
\boxed{\displaystyle
       D\text{ is an integer square, including zero}
          \quad\Longleftrightarrow\quad
             V_X(D;t)<\frac1{tL^{3/2}} .}                           \tag{10}
```
In particular local computations use only the primes and Taylor coefficients that enter (8).

By §3, $`4/5\le U_p^{[X]}(q_p)\le6/5`$ and
$`U_p^{[X]}(q_p)=1+O(p^{-1/2})`$. Hence $`0<G_p^{[X]}\le1+\lambda`$. For a square or zero,
```math
V_X(D;t)=\prod_{\substack{p\le X\\p\notin S}}
               \frac{1-1/p}{1-p^{-1-1/t}}
              \ll_S \frac{t}{\log X}\ll_S\frac1{tL^2}.
```
Indeed the numerator product is $`O_S(1/\log X)`$ by bounding the reciprocal below by the harmonic sum up to $`X`$, and the reciprocal denominator product is at most $`\zeta(1+1/t)`$.

For nonsquare $`D`$, let $`f_\chi\le4|D|`$ be the conductor of the nonprincipal primitive character in (1). From the local formula,
```math
\log V_X(D;t)=
     -\sum_{p\le X}\frac{\chi(p)(1-p^{-1/t})}{p}
                 +O_S(1)+O\!\left(\sum_{p^2\mid D}1/p\right).
                                                                    \tag{11}
```
Indeed the error at a prime outside $`S`$ is $`O((1-q_p)(p^{-3/2}+\mathbf1_{p^2\mid D}/p))`$. In bounding the last sum in (11), primes above $`L`$ give $`O(1)`$ by the bound on $`\log|D|`$, and smaller primes give $`O(1+\log\log L)`$ for large $`L`$ by Mertens' theorem.

To estimate the character sum without any zero-free region, for $`\delta\ge0`$ use
```math
\sum_{p\le X}\frac{\chi(p)}{p^{1+\delta}}
       =\log L(1+\delta+1/\log X,\chi)+O(1).                       \tag{12}
```
Here $`L(s,\chi)`$ denotes the Dirichlet function. The extra damping costs $`O((\log X)^{-1}\sum_{p\le X}\log p/p)=O(1)`$. The damped tail beyond $`X`$ is $`O(1)`$ by partial summation with $`\pi(x)\ll x/\log x`$, and all higher powers contribute $`O(1)`$. For real $`\sigma>1`$,
```math
\frac{\zeta(2\sigma)}{\zeta(\sigma)}
                  \le L(\sigma,\chi)\le 2+\log f_\chi .
```
The first bound is termwise in the Euler product and the second follows by summing through one period and using the bound $`f_\chi`$ on partial sums of the remaining character. Apply the upper bound at $`\delta=0`$ and the lower at $`\delta=1/t`$ in (12). Then for some absolute $`C`$
```math
V_X(D;t)\gg_S \frac1{tL(\log L)^C}.
```
This proves (10) including the uniform separation. In particular the possible smallness of $`L(1,\chi)`$ does not intervene. This is an existence and convergence argument. No efficiency over a direct rational square test is asserted.

## 6. A fixed ray and an optional smaller cutoff

The untruncated product for fixed nonsquare $`D`$ has a simple normalization. For $`q=p^{-z}`$, real $`z>0`$, put
```math
M_p(q)=\frac{(1-\lambda^2)(1-\chi(p)\lambda q)}
                       {(1-\chi(p)\lambda)(1-\lambda q)}.
```
Then in increasing prime order
```math
\prod_{p\notin S}\frac{1-\lambda^2}{(1-\lambda q)G_p(D;q)}
      =\frac{L^S(1+z,\chi)}{L^S(1,\chi)}
                    \prod_{p\notin S}\frac{M_p(q)}{G_p(D;q)}
       \ \longrightarrow\ 1\qquad(z\downarrow0).                 \tag{13}
```
The prime-order assertion at one uses the prime number theorem in progressions for this fixed character. In (1), $`M_p`$ is obtained by putting $`k_p=0`$ and replacing $`U_p(q)`$ by $`1/(1-\lambda q)`$. Thus
$`M_p/G_p=1+O((1-q)(p^{-3/2}+\mathbf1_{p^2\mid D}/p))`$.
The product on the right converges absolutely and its limit follows by domination. The logarithmic derivative of the left side at $`z=0^+`$, interpreted by (13), is
```math
\frac{(L^S)'(1,\chi)}{L^S(1,\chi)}
 +\sum_{p\notin S}\log p\,
   \frac{(1-\chi(p))\lambda}{1-\chi(p)\lambda}
        \left(\lambda^{k_p}U_p(1)-\frac1{1-\lambda}\right).
```
The same summable error times $`\log p`$, after removing $`1-q`$, dominates the difference quotients at zero. For a square or zero the product on the left is zero for each $`z>0`$, since the split numerator product tends to zero.

For comparison, assume the quadratic RH estimate
```math
\sum_{p\le y}\chi(p)\log p
                \ll\sqrt y\,\log^2(2y f_\chi)
```
for all nonprincipal primitive quadratic characters. Take $`t=\lceil16\log L\rceil`$ and $`L^{128}\le X\le\exp(L)`$, for large $`L`$. In place of (10) one has
```math
\begin{array}{ll}
          V_X(D;t)<0.3&\text{on all squares including zero},\\
          V_X(D;t)>0.7&\text{on all nonsquares}.
 \end{array}                                                       \tag{14}
```
On a square all factors are at most one. Restricting to $`L^{16}\le p\le L^{128}`$, the logarithm is at most
$`-(1-e^{-1})\log 8+o(1)`$ by Mertens' theorem. On a nonsquare bound the factors through $`Y=L^5`$ below by the split factors, using $`G_p^{[X]}\le1+\lambda`$. Their logarithm is at least
```math
-\frac1t\sum_{p\le Y}\frac{\log p}{p-1}
                         =-5/16+o(1).
```
Beyond $`Y`$ use (11) restricted to that interval. Its errors are $`O(Y^{-1/2}+L/Y)`$, and partial summation of the character term gives $`O(Y^{-1/2}\log^2(2X f_\chi))=o(1)`$, uniformly. This proves (14). The cutoff $`L^{128}`$ alone does not make the error in (8) small at this $`t`$. For both uses one may take $`X=\lceil\exp((\log L)^2)\rceil`$, eventually in the indicated range, with the error in (8) then smaller than every fixed negative power of $`t`$. Section 7 uses the unconditional larger cutoff of §5 throughout.

## 7. One finite Selmer boundary expression

Write $`\mathcal X`$ for the Tate–Shafarevich group, $`r`$ for rational rank, $`R_E`$ for the regulator in the full logarithmic abscissa height $`H`$, $`d_E`$ for the rational torsion order, $`c`$ for the product of rational component orders and $`\Omega_E`$ for the full real period. Take $`m\ge5`$ and the actual degree-$`m`$ Selmer models of the discriminant height note. We take these finite data as inputs. Put $`h_m=\#\operatorname{Sel}_m(E)`$.

For integer $`t\ge2`$, enumerate the primitive sections up to sign in (10) of the discriminant height note, on all those models. Keep sections with a point of multiplicity at least $`m-2`$. That point $`P`$ is unique and rational since $`2(m-2)>m`$. Subtracting $`(m-2)[P]`$ leaves a rational effective divisor of degree two. Choose an integral discriminant $`D_s`$ of that divisor. For example take the determinant of the trace pairing of its two-dimensional rational algebra and clear denominators by a square. The algebra is the product of two copies of the rationals, a quadratic field, or the dual numbers at a double point. Their discriminants are respectively a nonzero square, a nonsquare, and zero. This recipe applies also if $`P`$ occurs in the remaining pair. All steps through forming the discriminant use only the finite divisor, its multiplicities and rational linear algebra.

Choose any integer
```math
L\ge\max\left(t,\ \max_s \log(3+|D_s|)\right),
                \qquad X=2^{t^2L^2}.
```
An empty set of sections needs only the bound $`L\ge t`$. There is no height-uniformity assumption on the models. Use (10) as the acceptance rule, and on accepted sections take $`j(s)=2`$ for $`D_s\ne0`$, $`j(s)=1`$ for $`D_s=0`$. For an accepted nonsquare at a small index one may assign weight zero by a final exact check. Such an exception is impossible once $`t`$ is large. For a split pair $`[Y]+[Z]`$ set $`U=Y-P,\ V=Z-P`$ in $`E(\mathbb Q)`$. Its centered height is
```math
Q_m(U,V)=\frac{(m-2)(H(U)+H(V))+H(U-V)}{2m}.
```
Average over the Selmer group the sum of
$`j(s)\exp(-2\pi Q_m(U,V)/(t\sqrt{m(m-2)}))`$ on the accepted sections. One can take the rational approximations to the exponentials of §5 of the discriminant height note. Call the result $`A_{m,X}^{\rm fin}(t)`$.

For all sufficiently large $`t`$, uniformly in $`m`$ and the models, this is the finite approximation there to
```math
\frac1{m^r\#\mathcal X[m]}
           \sum_{U,V\in E(\mathbb Q)}
                   e^{-2\pi Q_m(U,V)/(t\sqrt{m(m-2)})}.
```
Indeed for each ordered pair $`U,V`$, exactly one soluble class of sections contributes, with $`\#E(\mathbb Q)[m]`$ choices of the mark, by $`mP+U+V=T`$ on the model of the class $`T`$ modulo $`mE(\mathbb Q)`$. This multiplicity divided by $`h_m`$ is the displayed prefactor by the Selmer exact sequence. The ordering count is exactly $`j(s)`$. The determinant-one two-vector Gaussian in (7) of that note and its truncation estimate (11) give
```math
A_{m,X}^{\rm fin}(t)=
                \frac{d_E^2t^r}{R_E\#\mathcal X[m]}
                        (1+O_E(e^{-c'_E mt})),\qquad c'_E>0 .
```
Combining (7), (8) and the last formula yields
```math
\boxed{\begin{aligned}
 Z_{m,t}&=\frac{6\zeta^S(2)}{\kappa_S^2 c D_S}\,
                       t^{-2} U_X(t) A_{m,X}^{\rm fin}(t)\\
        &=\frac{C_Ed_E^2}{cR_E\#\mathcal X[m]}\,
                         t^{\,r-b}(1+O_{E,S}(t^{-1})) .
 \end{aligned}}                                                     \tag{15}
```
Here $`X^{-1/t}(1+t+\log X)^4`$ is smaller than every fixed negative power of $`t`$, uniformly in $`L\ge t`$. The factors in (9) and $`U_X(t)`$ use precisely the same $`q_p`$ and the Taylor coefficients with $`p^j\le X`$ of the same local scalars. Those coefficients are rational by (3). The integer $`t`$ makes the powers algebraic, and $`\zeta^S(2)=\pi^2\prod_{p\in S}(1-p^{-2})/6`$. Thus (15) also permits rational approximations to any prescribed absolute accuracy.

For $`m=n!`$, $`n\ge3`$, take $`t=n h_m`$. Then
```math
\lim_{n\to\infty}Z_{m,t}=\Omega_E               \tag{16}
```
is equivalent to rank equality, finiteness of $`\mathcal X`$, and the strong leading formula together. Indeed if $`r>b`$, then $`t/\#\mathcal X[m]\ge n`$. If $`r<b`$ the limit vanishes. At equal ranks the increasing $`\mathcal X[n!]`$ exhaust $`\mathcal X`$, since a torsor splits over a finite extension and restriction followed by corestriction kills its class by the degree. The remaining scalar in (15) then gives the claim.

This also measures the missing amplitude in (33) of [`reflection-boundary.md`](reflection-boundary.md). Under rank equality and finiteness, once $`m`$ kills $`\mathcal X`$, write $`G`$ for the quotient there, with $`|G|=\#\mathcal X/\#\mathcal X[d_0]`$ for the auxiliary divisor $`d_0`$ there. Since $`\mathcal F\mathbf1=\sqrt{|G|}\mathbf1_0`$, the square of the ratio of the nonzero entries of $`\mathcal B`$ and $`\mathcal F\mathcal A`$ is
```math
\frac{d_E^2/(R_E\#\mathcal X[d_0])}
                   {|G|\,\Omega_E c/C_E}
             =\lim_{t\to\infty}\frac{Z_{m,t}}{\Omega_E}.
```
This identifies the two normalizations without establishing that the ratio is one. In particular the selector proofs need only $`U_p^{[X]}=1+O(p^{-1/2})`$ and positivity in the indicated bounds. Even replacing those polynomials in (9) by the constant one preserves the separation. The common finite input alone therefore supplies no proof of (16).

## 8. Finite checks

The companion [`incidence-character-pencil-nonsplit-check.py`](../checks/incidence-character-pencil-nonsplit-check.py) compares (3) with the Newton recurrence at three rational arguments and through Taylor degree nine for 25 prime and trace pairs. It checks the geometric endpoint, the first coefficient $`c(p)=(1-1/p)a_p/p+1/p^2`$, and 480 small root counts and rational local identities. For $`y^2=x(x-10)(x-17)`$ it counts points at the 856 primes between 1024 and 8192 and evaluates (9) for 166 discriminants including zero, squares, ramified and square-divisible cases. The following are numerical values at the small sample cutoff $`X=8192`$.

| $`t`$ | split | smallest nonsplit in sample | $`U_X(t)`$ | product of Taylor polynomials |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 0.78653113 | 0.98161036 | 0.96327180 | 0.96329414 |
| 6 | 0.82737132 | 0.98584933 | 0.86821759 | 0.86868883 |
| 24 | 0.92980161 | 0.99471732 | 0.65809052 | 0.66588196 |

Here the allowed nonconstant terms in the integer sum use one prime each, since the square of the smallest included prime exceeds $`X`$. These checks illustrate the difference between the two types of truncation. They do not test the asymptotic cutoffs in (10) or (14), or the period comparison in (16).
