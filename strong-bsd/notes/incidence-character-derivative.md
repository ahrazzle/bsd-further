# Recovering the central Taylor series from relative arithmetic masses

Two samples of rank-one quadratic twists, of sizes $`X`$ and $`X/2`$, determine an approximation to the entire central Taylor series of the base curve. The only tests on a squarefree index will be the local sign at **one good prime at a time**, together with two explicit nonnegative functions of that sign. A comparison with a rank-zero sample gives another version of the same formula.

The analytic inputs are modularity, the standard symmetric-square diagonal and the uniform progression estimate (1) of [`progression.md`](progression.md) with its stated hypotheses. We need no elliptic RH for this calculation. For the arithmetic interpretation use rank equality and finiteness for the twists and the exact rank-zero and rank-one formulas as in [`twists.md`](twists.md). The rank-one-only version uses the low-rank leading formula only at rank one. For the additional field comparison in §7 use rank equality and finiteness on the base and the isogeny and pairing calculations specified there. These are conditional claims. No higher-rank leading formula is used.

## 1. Arithmetic samples

Fix $`A/\mathbb Q`$ of conductor $`N_A`$ and root number $`w_A`$. Let $`H`$ be a fixed multiple of $`24N_A`$, $`S`$ its prime support, and $`\phi\ge0`$ smooth of integral one supported in $`(1,2)`$. For $`e=0,1`$ write
```math
\sigma_e=(-1)^e w_A,\qquad
       D=\sigma_e m,\qquad m>0\ \text{squarefree},\quad
       m\equiv\sigma_e\bmod H .
```
Then $`D`$ is a fundamental discriminant for $`m>1`$, and $`D\equiv1\bmod H`$. All primes of $`S`$ split in $`K_D=\mathbb Q(\sqrt D)`$ and the twist $`A_D=A^{(D)}`$ has sign $`(-1)^e`$. Write $`R_D,h_D,d_D`$ for the rational regulator, Tate–Shafarevich order and torsion order of $`A_D`$ respectively. Use full logarithmic $`x`$-heights and $`R_D=1`$ at rank zero. Put
```math
U_e(m)={\bf1}_{\operatorname{rank}A_D(\mathbb Q)=e}
       \frac{R_D h_D}{d_D^2\sqrt m}\prod_{\ell\mid m}\#A[2](\mathbb F_\ell).
```
The zero mass for other ranks does not involve their leading coefficients. With $`\Omega_A^\pm`$ the full real and anti-invariant periods in [`prime-spectrum.md`](prime-spectrum.md) §1, put
```math
V_e=\Omega_A^{\sigma_e}\prod_{\ell} c_\ell(A),\qquad
                  L^{(e)}(A_D,1)=V_e U_e(m).                        \tag{1}
```
This follows from the low-rank formulas, the split finite conditions, the good ramified odd prime component counts, and period scaling by $`1/\sqrt m`$.

For a prime $`p\notin S`$, let $`\xi=(D/p)`$ and for any function $`f`$ on $`\{0,1,-1\}`$ vanishing at zero define
```math
A_{e,X}(f)=\frac{H}{2X}
                 \sum_{\substack{m\equiv\sigma_e\bmod H\\ m\ {\rm squarefree}}}
                   \phi(m/X) U_e(m) f(\xi).
```
The sum depends on $`p`$. We will use either row of the following table to form the linear functionals $`B_X,C_X`$.
```math
\begin{array}{c|cc}
       &B_X(f)&C_X(f)\\ \hline
 {\rm two\ ranks}&V_0 A_{0,X}(f)& V_1 A_{1,X}(f)\\
 {\rm rank\ one\ only}&
      (A_{1,X}(f)-A_{1,X/2}(f))/\log 2 & A_{1,X}(f).
 \end{array}                                                        \tag{2}
```
In particular the second construction requires no period, no base regulator and no absolute normalization of the rank-one masses.

For $`t\ge0`$ write $`x=p^{-t}`$, $`\lambda=1/p`$, and use
```math
\begin{split}
       h(\xi)&={\bf1}_{\xi\ne0},\\
       g_{t,v}(\xi)&=h(\xi)(1-x\xi)(1-\lambda x p^{-2v}\xi),\\
       g_t&=g_{t,0},\qquad
       \dot g_t=\left.\partial_v g_{t,v}\right|_{v=0}
                      =2\lambda x(\log p)\xi(1-x\xi)h(\xi).
 \end{split}
```
Both $`h,g_t`$ are nonnegative. At $`t=0`$ the second test keeps exactly the negative sign. Define
```math
\mathcal D_{p,X}(t)=
       \frac{C_X(g_t)}{B_X(g_t)}
           -\frac{C_X(h)}{B_X(h)}
           +\frac{B_X(\dot g_t)}{B_X(g_t)} .                         \tag{3}
```
For either construction the denominators are positive for all sufficiently large $`X`$, uniformly on $`p\le X^{1/10}`$, $`t\ge0`$.

## 2. The derivative identity

For every fixed $`\varepsilon>0`$ we have uniformly on that range
```math
\boxed{\displaystyle
  \mathcal D_{p,X}(t)=
       (\log p)\frac{a_p x-2x^2}{p-a_p x+x^2}
          +O_{A,H,\phi,\varepsilon}
                           (X^{-1/6+\varepsilon}p^{4/3}x),}           \tag{4}
```
where $`a_p=p+1-\#A(\mathbb F_p)`$. In particular no $`a_p`$ is needed in the statistic on the left.

To prove this let $`F_p(z)=1-\lambda a_p z+\lambda z^2`$ and $`Q_A=\sqrt{N_A}/(2\pi)`$. Use $`D_\ell(v)`$ of [`progression.md`](progression.md) §1, $`L_H(v)=\prod_{\ell\in S} L_\ell(A,v)`$, and
```math
M_f(v)=L_H(1+v)\prod_{\ell\notin S\cup\{p\}} D_\ell(v)
              \frac{1-\lambda}{2}
                \left(\frac{f(1)}{F_p(p^{-v})}
                       +\frac{f(-1)}{F_p(-p^{-v})}\right).
```
The omitted-prime product has a uniform bound and a bounded first derivative at zero, with a positive lower bound for its value. Indeed the completed product including $`D_p`$ is the fixed positive symmetric-square diagonal at zero. The single omitted factor is
```math
D_p(v)=(1-\lambda)(\lambda+K_p(v)),\qquad
       K_p(v)=\frac{1+p^{-1-2v}}
                        {(1+p^{-1-2v})^2-a_p^2p^{-2-2v}},
```
bounded above and below there, with derivative $`O((\log p)/p)`$.

For $`\|f\|_\infty\le1`$ the progression formula at modulus $`Hp`$, summed over the unit classes modulo $`p`$, gives
```math
\begin{split}
   V_0 A_{0,X}(f)&=M_f(0)+O(E_p),\\
   V_1 A_{1,X}(f)&=(\log X+c_A)M_f(0)+M_f'(0)+O(E_p),\\
   E_p&=X^{-1/6+\varepsilon}p^{4/3},\qquad
   c_A=\log Q_A-\gamma+\int\phi(u)\log u\,du .
 \end{split}                                                        \tag{5}
```
Here $`\gamma`$ is Euler's constant. At each of the $`(p-1)/2`$ classes of either sign the added local factor in the progression note is $`F_p(\pm p^{-v})^{-1}`$. For negative $`D`$, the old local signs remain split because the actual discriminant is used. The factor $`1/(2X/H)`$ in the average cancels the factor two in that estimate. Taking the simple residue or the derivative of the remaining kernel yields (5). The bound $`Hp\le(X/2)^{1/2}`$ holds for large $`X`$, and the total error is bounded by a constant times $`pX^{-1/6+\varepsilon}(Hp)^{1/3}`$. Formula (5) is linear, so its errors scale with $`\|f\|_\infty`$.

Thus, up to the common scale $`1`$ or $`1/V_1`$, $`B_X(f)`$ has main term $`M_f(0)`$ and $`C_X(f)`$ has the second main term of (5). Subtracting the two rank-one samples cancels both $`c_A M_f(0)`$ and $`M'_f(0)`$. Now the exact local identity is
```math
\frac{M_{g_{t,v}}(v)}{M_h(v)}
                              = F_p(x p^{-v}).                      \tag{6}
```
Indeed among nonzero signs the mean under the two reciprocal local factors is $`a_p p^{-v}/(p+p^{-2v})`$. Substituting this in
$`1+\lambda x^2p^{-2v}-x(1+\lambda p^{-2v})\xi`$
gives (6). This accounts for the second factor of the positive test.

At $`v=0`$, $`M_h(0)`$ and $`F_p(x)`$ are bounded below by positive constants uniformly, by Hasse and $`p\notin S`$. Taking $`\varepsilon`$ small in (5) proves positivity of both denominators in (3). The logarithmic derivative of (6) at zero is exactly the main term of (3), including $`M_{\dot g_t}(0)/M_{g_t}(0)`$. To keep the $`x`$ in the error, write the difference of the first two quotients over a common denominator and use linearity on $`g_t-h=O(x)`$. The last numerator uses $`\dot g_t=O(x)`$. The size $`O(\log X)`$ of the second main term is absorbed into $`X^\varepsilon`$ by starting with a smaller exponent. This proves (4).

## 3. The real coefficient without rounding

Put $`Y=X^{1/10}`$ and for $`4\le t\le5`$ form the positive number
```math
\mathcal L_X(t)=L_H(1+t)
            \exp\!\left(\sum_{\substack{p\le Y\\p\notin S}}
                            \int_t^\infty \mathcal D_{p,X}(u)\,du\right).
```
The main term of (4) is $`d(\log F_p(p^{-t}))/dt`$. Its integral from $`t`$ to infinity is therefore $`\log L_p(A,1+t)`$. The summed integrated error is $`O(X^{-1/6+\varepsilon})`$ since $`\sum_p p^{4/3-4}/\log p<\infty`$. The remaining Euler tail costs $`O(Y^{1/2-t})`$ even by absolute integer comparison. We have proved
```math
\mathcal L_X(t)=L(A,1+t)+O(X^{-1/6+\varepsilon})
                     \qquad(4\le t\le5).                            \tag{7}
```

Take $`T=\log X`$, $`k=\lceil T/\log T\rceil`$, $`t_j=4+j/k`$ for $`0\le j<k`$, and let $`P_X(z)`$ be the polynomial of degree below $`k`$ interpolating the values $`\mathcal L_X(t_j)`$. Then
```math
\boxed{\displaystyle
       \sum_{n\ge0}\left| [z^n]P_X(z)-\frac{L^{(n)}(A,1)}{n!}\right|
                         \ll_{\varepsilon} X^{-1/6+\varepsilon}.}    \tag{8}
```
In particular taking $`n=r`$ gives the actual rank-$`r`$ leading coefficient $`C_A`$ for every fixed analytic rank, including the two curves of the transfer note.

Here are the analytic continuation details for (8). On $`|z|\le2`$ the sum of the absolute Lagrange weights is at most
```math
\sum_{j=0}^{k-1}\frac{(7k)^{k-1}}{j!(k-1-j)!}
           =\frac{(14k)^{k-1}}{(k-1)!}=\exp(O(k))=X^{o(1)} .
```
This handles the errors in (7). For the exact interpolant use the Cauchy remainder formula on $`|v|=R=\sqrt k`$ for the entire function $`L(A,1+v)`$. The ratio of the two nodal products is at most $`(7/(R-5))^k`$. On that circle the function has modulus at most $`\exp(O_A(R\log(2R)))`$ by the folded modular Mellin formula below. Hence the interpolation error on $`|z|\le2`$ is
$`\ll \exp(-\tfrac12 k\log k+O_A(k))=X^{-1/2+o(1)}`$.
Cauchy's inequalities on radius two and summation of $`2^{-n}`$ give (8). Fixed inputs $`A,H,\phi`$ are suppressed from the implied constant. The calculation is for exact real arithmetic on the samples and does not assert numerical conditioning of the interpolation with rounded inputs.

## 4. An integer version

For $`0<\delta<1/14`$, set $`Y_0=X^{1/14-\delta}`$. With
$`d_{p,X}=\mathcal D_{p,X}(0)/\log p`$, every integer
```math
\boxed{\displaystyle
             a_p=\operatorname{nearest\ integer}
                      \left(\frac{(p+1)d_{p,X}+2}{1+d_{p,X}}\right)}
                      \qquad(p\le Y_0,\ p\notin S)                   \tag{9}
```
is recovered exactly for sufficiently large $`X`$, uniformly over the indicated primes. Indeed (4) approximates
$`d_p=(a_p-2)/(p+1-a_p)`$. The denominator $`1+d_p=(p-1)/(p+1-a_p)`$ is bounded below by Hasse. The derivative of the inverse map is $`O(p)`$ nearby. Thus the error inside the rounding operation is $`O(X^{-1/6+\varepsilon}p^{7/3})=o(1)`$ on choosing $`\varepsilon<7\delta/3`$. There is no tie for large $`X`$. This is an existence statement for the threshold under the assumed progression error, without an effective numerical value for that threshold.

There is also a simpler way to effect this particular rounding if only the coefficients are wanted. With $`\iota(\xi)=\xi`$, the conditional sign mean
$`B_X(\iota)/B_X(h)`$
has main term $`a_p/(p+1)`$ by the same formula (5). Multiplication by $`p+1`$ gives the same range for nearest-integer recovery. The derivative identity (4) additionally gives the real integral calculation of §3 without this rounding.

## 5. Faster convergence from the recovered integers

Using the fixed local factors at $`S`$ and the integers in (9), expand the multiplicative coefficients $`a_n`$ through $`n\le Y_0`$. Modularity and the functional equation give, for $`Q_A=\sqrt{N_A}/(2\pi)`$,
```math
L(A,1+z)=\frac{Q_A^{-1-z}}{\Gamma(1+z)}
       \int_1^\infty \left(\sum_{n\ge1}a_n e^{-nu/Q_A}\right)
                                   (u^z+w_Au^{-z})\,du .           \tag{10}
```
Indeed fold the integral of the weight-two newform on the imaginary axis at $`1/\sqrt{N_A}`$, using the Fricke sign in the completed functional equation. The new variable is $`u=\sqrt{N_A}\Im \tau`$. The integral converges normally on every compact set by exponential decay. Bounding the integral on $`|z|=R`$ by $`O_A(C_A'{}^{\,R+1}\Gamma(R+1))`$ for a fixed $`C_A'>0`$, and using the standard reciprocal gamma bound, gives the growth estimate used in §3.

Replace the series in (10) by $`n\le Y_0`$ and call the resulting function $`\widetilde L_X(z)`$. By $`|a_n|\le\sqrt n\,\tau(n)`$ the uniform tail on $`|z|\le2`$ is $`O_A(\exp(-c_A'Y_0))`$ for some fixed $`c_A'>0`$, absorbing the polynomial factor. Hence
```math
\sum_{n\ge0}\left|[z^n]\widetilde L_X(z)-
                          \frac{L^{(n)}(A,1)}{n!}\right|
                       \ll_A\exp(-c_A'X^{1/14-\delta})               \tag{11}
```
for all sufficiently large $`X`$. This improvement uses the integer nature of the traces. The data that survive the rounding step are precisely those traces together with the fixed local and archimedean inputs.

## 6. A single test on simultaneous local signs

There is a version of (6) using just one inserted arithmetic quotient for all primes through $`Y`$. We state it to make the normalization transparent. Let $`Y\to\infty`$ with $`P_Y=\prod_{p\le Y,\ p\notin S}p\le X^{1/10}`$, and take
```math
h_Y=\prod_{p\mid P_Y}{\bf1}_{\chi_D(p)\ne0},\qquad
          g_{Y,t,v}=h_Y\prod_{p\mid P_Y}
                  (1-p^{-t}\chi_D(p))(1-p^{-1-t-2v}\chi_D(p)).
```
Use these in (2)–(3), with $`\dot g_{Y,t}=\partial_v g_{Y,t,v}|_{v=0}`$. Write $`\mathcal D_{Y,X}^{\rm all}(t)`$ for the resulting expression. With modulus $`HP_Y`$ in (5), all local factors in (6) multiply independently. The coefficient norms are at most $`X^{o(1)}`$, by the divisor bound for $`P_Y`$, even with one derivative and after factoring $`2^{-t}`$ out of $`g_{Y,t,0}-h_Y`$ or $`\dot g_{Y,t}`$. The factor from excluding the zero sign is bounded below by $`X^{-o(1)}`$ since its local factors are $`1+O(1/p)`$ and positive. The product of $`F_p(p^{-t})`$ is likewise bounded below by $`X^{-o(1)}`$ by Hasse, uniformly for $`t\ge0`$. Thus for some $`c>0`$
```math
\mathcal D_{Y,X}^{\rm all}(t)=
        \frac{d}{dt}\log\!\prod_{p\mid P_Y}F_p(p^{-t})
                           +O(X^{-c}2^{-t}).
```
For example $`Y=(\log X)/20`$ is admissible for large $`X`$ by the prime number theorem. Under the additional elliptic RH input of the transfer note, take $`\theta=(\log Y)^{-1/2}`$. The tail from $`p>Y`$ in $`\log F_p(p^{-\theta})`$ is $`o(1)`$, by (11) and partial summation in §6 of that note. Integrating this last identity gives
```math
L_H(1)\,\theta^{-r}\exp\!\left(
            \int_\theta^\infty \mathcal D_{Y,X}^{\rm all}(t)\,dt\right)
                                    \longrightarrow C_A .           \tag{12}
```
The accuracy statements (8) and (11) use separate primes and avoid the additional elliptic RH input.

## 7. Comparing with the base regulator

Here is the exact scalar seen by the same arithmetic test over quadratic fields. Write
```math
c=\frac{R_A h_A}{d_A^2},\qquad
       \delta_\infty(D)=
        \begin{cases}
          1& D<0\ \text{and } A(\mathbb R)\ \text{has two components},\\
          0&\text{otherwise}.
        \end{cases}
```
Take the height over $`K_D`$ summed over the field, so that a rational point has twice its rational height. For $`m>1`$ in either progression put
```math
W_e(m)={\bf1}_{\operatorname{rank}A_D=e}
     \frac{R(A/K_D)\#\operatorname{Sha}(A/K_D)}
          {2^{\delta_\infty(D)}\,\#A(K_D)_{\rm tors}^{\,2}\sqrt m}.
```
Then exactly
```math
W_e(m)=c\,U_e(m).                     \tag{13}
```

For a proof, use the two isogenies of §2 of [`cassels-same-twist.md`](cassels-same-twist.md). Let $`f:A\times A_D\to\operatorname{Res}_{K_D/\mathbb Q} A`$ be addition, with dual $`g`$ given by trace and anti-trace. Their composites are multiplication by two. Denote the orders of their point cokernels by $`a,b`$, respectively, and put $`u=\#A[2](\mathbb Q)`$, $`n=\operatorname{rank}A(K_D)`$. As there
```math
ab=2^n u^2,\qquad
           \#\operatorname{Sel}_g/\#\operatorname{Sel}_f
                  =2^{\delta_\infty(D)}\prod_{\ell\mid m}
                                            \#A[2](\mathbb F_\ell).
```
For the first identity use $`\ker g`$ on points contained in $`f(A(\mathbb Q)\times A_D(\mathbb Q))`$ and the quotient by doubles on the source of $`f`$. For the second the finite-place comparison is unchanged from that note, since the actual discriminant splits at $`S`$. At a nonsplit real place the intersection condition is the norm image modulo doubles, which is zero. The norm from $`A(\mathbb C)`$ has connected image containing all doubles, thus equals $`A(\mathbb R)^0=2A(\mathbb R)`$. The two local Kummer spaces each have dimension $`\delta_\infty(D)`$, and are complementary by local duality. Thus this place adds exactly $`\delta_\infty(D)`$ to the relaxed versus strict Selmer exponent by the same self-annihilating image argument.

Let $`I`$ be the index of the free point image of $`f`$. The torsion contribution gives
```math
a=I\frac{\#A(K_D)_{\rm tors}\,u}{d_A d_D},\qquad
            R(A/K_D)=2^n R_A R_D/I^2.
```
Indeed the kernel on torsion has order $`u`$ and the two rational summands are orthogonal under conjugation. The field Sha is finite since it is isogenous to the pair with finite Sha. By adjunction for the perfect finite Cassels–Tate pairings,
```math
\frac{\#\operatorname{Sha}(A/K_D)}{h_A h_D}
          =\frac{\#\ker(g\text{ on Sha})}{\#\ker(f\text{ on Sha})}
          =\frac{a}{b}\frac{\#\operatorname{Sel}_g}
                              {\#\operatorname{Sel}_f}.
```
Substitution proves (13), including the real-place correction. For the rank-two curves with full rational two-torsion and $`d_A=4`$, the scalar in (13) is $`R_A h_A/16`$, and the correction is two on the negative progression.

The consequence for the arithmetic quotient can be stated at finite $`X`$. Form $`A^{K}_{e,X}`$ by replacing $`U_e`$ by $`W_e`$, and $`B_X^{K},C_X^{K}`$ by the same rule (2). Then (3) formed only from the field samples is **identical** to (3) from rational twists. In a mixed version taking every numerator from the fields and every denominator from the twists one gets exactly $`c\,\mathcal D_{p,X}(t)`$. In particular $`c=A^K_{1,X}(1)/A_{1,X}(1)`$ when the sums here are taken without a local test. Both are positive for large $`X`$ by (5) at any fixed $`p`$ with $`h`$ and by nonnegativity. This identity determines the arithmetic normalization in the field means independently of the prime traces.

For example the following fully specified quantity uses the rank-one-only version of the Taylor approximation, the fixed local data, and an absolute field mass ratio,
```math
\frac{[z^r]\widetilde L_X(z)}{\Omega_A^+\prod_\ell c_\ell(A)}
                               \frac{A_{1,X}(1)}{A^K_{1,X}(1)} .
```
Its distance from $`C_A d_A^2/(\Omega_A^+\prod_\ell c_\ell(A)\,R_A h_A)`$ is $`O_A(\exp(-c_A'X^{1/14-\delta}))`$ for large $`X`$. To conclude the strong formula one still needs an independent proof that this quantity tends to one. Every relative identity (3)–(12) is invariant under a common scaling of the samples, so (13) alone supplies no such proof.

The companion script [`incidence-character-derivative-check.py`](../checks/incidence-character-derivative-check.py) checks the local value and derivative identities, the inverse at zero, the two-sample slope, interpolation weights and field index cancellation by rational arithmetic.
