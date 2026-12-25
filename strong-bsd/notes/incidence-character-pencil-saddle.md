# A fixed Fourier table for the simultaneous reflections and its large prime-power coefficients

Use the quadratic pencil with discriminant quartic $`F`$ of [`pencil-reflection.md`](pencil-reflection.md), the simultaneous reflections of [`global-reflections.md`](global-reflections.md) and the normalized local solution of [`q-hahn.md`](q-hahn.md). The parameter-dependent simultaneous series can be written using one **parameter-independent table** of Fourier coefficients at prime powers. At a primitive vector these are the original quadratic-order coefficients. At any fixed positive content exponent the local series vanishes at the split specialization. At the zero vector the ordinary series diverges at that same endpoint.

We determine the growth of its coefficients at zero. For every odd good prime $`p`$, their upper exponential rate at depth $`k`$ is exactly $`p^k`$, with a further factor exponential in $`\sqrt k`$ on the nonzero progressions. The leading constant involves the local point count. The asymptotic is uniform, with four exceptional prime and trace pairs where the dominant saddle changes. Thus the square-root bound in [`incidence-character-pencil-growth.md`](incidence-character-pencil-growth.md) does not apply to the simultaneous table. No elliptic RH or BSD hypothesis is used.

## 1. Taylor coefficients and a table independent of the parameters

Fix $`p`$ outside the exceptional set of the simultaneous equations. Use
```math
\lambda=p^{-1},\qquad \eta=p^{-1/2},\qquad
            a=\frac{a_p}{\sqrt p},\qquad
    x=p^{1/2-s},\quad y=p^{1/2-s'},\quad s'=s+2w-1.
```
Put $`q=xy=p^{-2(w+s-1)},\ z=p^{-s},\ T=p^{-2w}`$, so $`x=\sqrt p\,z,\ y=p^{3/2}zT`$. The variables $`x,y`$ may also be treated as independent. Abbreviate the split-normalized $`h_p^*(x),J_p^*(x)`$ of the global reflections note by $`h(x,y),J(x,y)`$. These are symmetric under $`x\leftrightarrow y`$. In terms of the Newton coefficients $`t_n(q)`$ in (1) of the explicit series note [`q-hahn.md`](q-hahn.md), they are
```math
\begin{split}
   g(x,y)&=\sum_{n\ge0}t_n(q)(\eta x,\eta y;q)_n,\\
   h(x,y)&=\frac{(q,\lambda^2 q^3;q^2)_\infty}
                    {(\lambda q x^2,\lambda q y^2;q^2)_\infty}\,g(x,y),\\
   J(x,y)&=(1-\lambda y/x)
          \big[(\mu(x)-C(x))h(x,y)+C(x)h(1/x,x^2y)\big],\\
   \mu(x)&=1-\frac{\lambda a x}{1+\lambda},\qquad
                       C(x)=\frac{1-\lambda x^2}{1-x^2}.
 \end{split}                                                       \tag{1}
```
The notation $`(A,B;q)_n`$ means $`\prod_{j=0}^{n-1}(1-Aq^j)(1-Bq^j)`$. The two arguments of $`h`$ in the last term have the same product $`q`$.

Both $`h,J`$ are holomorphic at $`(0,0)`$, with
```math
h(x,0)=1,\qquad J(x,0)=\mu(x),\qquad
       h(x,y)=\sum A_{ij}x^iy^j,\quad J(x,y)=\sum B_{ij}x^iy^j .
```
Indeed $`t_0=1`$ and $`t_n=O_p(q^n)`$ at zero. In $`J`$, the divisibility $`\mu-C=O(x)`$ cancels one apparent singularity. The other term has a denominator factor $`1-\lambda q/x^2=1-\lambda y/x`$ which cancels exactly. In $`g(1/x,x^2y)`$ only the first factor $`1-\eta/x`$ can be singular, canceled for $`n\ge1`$ by the factor $`q^n`$. All subsequent factors have $`\eta q^j/x=\eta y q^{j-1}`$. These observations also prove holomorphy on $`|x|,|y|<1`$, and on $`|x|<\eta,\ |y|<1/\eta`$, using the locally normally convergent series in (1). In the second bidisk the extra denominator factors after cancellation have arguments beginning with $`\lambda q y^2`$ and $`\lambda q^3 x^2`$, both of modulus below one. Hence $`A_{ij}=A_{ji}`$ and $`B_{ij}=B_{ji}`$ by the simultaneous identities.

The following two uniform coefficient bounds will be useful. For every $`\epsilon>0`$,
```math
|A_{ij}|+|B_{ij}|\ll_\epsilon p^{\epsilon(i+j)}
                               \min(1,p^{(i-j)/2}).               \tag{2}
```
Apply Cauchy's estimate on $`|x|=|y|=p^{-\epsilon}`$, then on
$`|x|=\eta p^{-\epsilon},\ |y|=p^{-\epsilon}/\eta`$. On both tori $`|q|=p^{-2\epsilon}`$. For sufficiently large $`p`$ the recurrence in the explicit series note gives $`|t_n|\le(10\eta |q|)^n`$ by induction, since $`|a|\le2`$ and $`q w_{n+1}/\eta`$ in that recurrence is uniformly close to one. Explicitly,
$`w_{n+1}t_{n+1}=(\lambda a-v_n)t_n-\eta^3q t_{n-1}`$ with $`|v_n|\ll\eta^3|q|^{n+1}`$, so both terms are bounded by the geometric majorant. The products in (1) are uniformly bounded, with denominators bounded away from zero after the indicated cancellation. The first factor of $`g(1/x,x^2y)`$ costs at most $`1+p^\epsilon`$ for $`n\ge1`$, absorbed by $`|q|`$. Also $`|\lambda y/x|\le1`$. These give bounded values on both tori. The finitely many smaller primes are covered by holomorphy and compactness. This proves (2).

Use the centered primitive waves $`d_{p^l}`$ in §1 of the global reflections note. They vanish on $`p`$-divisible vectors, and at primitive vectors are given by
```math
d_p(v)=\left(\frac{F(v)}p\right)+\frac{a_p}{p+1},\qquad
       d_{p^l}(v)=R_l(v)-R_{l-1}(v)\quad(l\ge2),
```
where $`R_l`$ counts square roots of $`F(v)`$ modulo $`p^l`$ and $`R_0=1`$. Define
```math
\boxed{\begin{aligned}
 b_{p^k}(v)={}&
    \sum_{i+j=k}p^{(i+3j)/2} B_{ij}\,\mathbf1_{p^j\mid v}\\
    &+\sum_{\substack{i+j+l=k\\ l\ge1}}
        p^{(i+3j)/2} A_{ij}\,\mathbf1_{p^j\mid v}\,
                                          d_{p^l}(v/p^j).
 \end{aligned}}                                                     \tag{3}
```
In these sums $`i,j\ge0`$, and the second line is used only when the division is integral. This gives $`b_1=1`$. At a primitive vector, $`j=0`$ is forced. By $`J(x,0)=\mu(x)`$, $`h(x,0)=1`$, its coefficients at positive depth are exactly $`R_k-R_{k-1}`$, including the uncentered first depth.

The normalized determinant transform $`p^{-k}\sum_{v\bmod p^k}b_{p^k}(v)e(\det(v,y_0)/p^k)`$, with $`e(t)=\exp(2\pi it)`$, returns $`b_{p^k}(y_0)`$. Indeed the depth-$`l`$ wave is fixed by the transform there, by the projective lift calculation of the pencil reflection note. In the second line of (3), summation over the lifts above depth $`l`$ forces $`p^i\mid y_0`$ and gives $`p^{i-j}`$ times the wave at $`y_0/p^i`$. The first line has the same rule by summation on the subgroup. The scalar becomes $`p^{(j+3i)/2}`$, which is exactly the term with $`i,j`$ interchanged.

## 2. Fixed content and the origin

By (2) and $`|d_{p^l}|\ll p^{l/2}`$, if $`v`$ has content exponent $`j_0`$, allowing $`\infty`$ at zero, then for $`k\ge1`$
```math
|b_{p^k}(v)|\ll_\epsilon
                 p^{\epsilon k}\min(p^k,p^{k/2+j_0}).              \tag{4}
```
We absorb the polynomial number of summands by decreasing the initial $`\epsilon`$. Indeed (2) gives $`p^{i+j}`$ or $`p^{(i+j)/2+j}`$ before the wave factor and the small loss. A fixed nonzero vector has an absolutely convergent local Dirichlet series in $`\Re s>1/2`$. At zero this argument gives $`\Re s>1`$.

For primitive $`v_0`$ write $`\Phi_x(v_0)=1+\sum_{l\ge1}(R_l-R_{l-1})z^l`$. Then (3) gives the exact generating identity
```math
\begin{split}
     \sum_{j\ge0}T^j\sum_{k\ge0} b_{p^k}(p^jv_0)z^k
       &=\frac{J(x,y)}{1-T}+h(x,y)(\Phi_x(v_0)-\mu(x))\\
       &= C(x)h(1/x,x^2y)+(\Phi_x(v_0)-C(x))h(x,y).
 \end{split}                                                       \tag{5}
```
Here $`T=\lambda y/x`$. The identity holds first near zero in $`z,T`$, by $`x^iy^j=p^{(i+3j)/2}z^{i+j}T^j`$, and then by continuation. It is exactly $`G^*_x`$ of the simultaneous equations. Accordingly the multiplicative tables (3) recover the simultaneous global family in the initial region, with no spectral dependence in their coefficients. To check this for general tests, group the nonzero lattice vectors in (2) of the global reflections note by a primitive direction and its scalar. At these good primes the positive scalar powers contribute $`p^{-2jw}`$ in the Mellin integral, and the exceptional tests are unchanged by scalar units. The left side of (5) is the local sum for (3), and its first right side is that for the simultaneous family. These operations are absolutely convergent for sufficiently large $`\Re s,\Re w`$ by (4) and the estimates in that note. No assertion about exchanging the order of summation at the boundary follows.

At $`s=1`$ we have $`x=\eta`$, $`C(x)=1+1/p`$, and $`\Phi_x=1+1/p`$ on every locally split direction, including the zero quartic value. This last equality follows by the quadratic root count. At $`s=0`$, $`x=1/\eta`$ and $`C(x)=0`$. Since $`h(1/\eta,\eta q)=1`$ for all sufficiently small $`q`$, (5) is independent of $`T`$ at either specialization, on the indicated directions. More precisely,
```math
\begin{array}{c|cc}
     &j=0&j\ge1\\ \hline
 \displaystyle\sum_k b_{p^k}(p^jv_0)p^{-k}
      \quad(F(v_0)\ \text{square or zero in }\mathbb Q_p)
                     &1+1/p&0\\
 \displaystyle\left.\sum_k b_{p^k}(p^jv_0)p^{-ks}\right|_{s=0}
                  \quad(\text{all directions})&\Phi_{1/\eta}(v_0)&0 .
 \end{array}                                                       \tag{6}
```
The second row is by continuation at fixed finite $`j`$. For its justification, at each fixed power of $`T`$ the two $`h`$ factors of (5) are Laurent polynomials in $`x`$, by $`q=x^2 T/\lambda`$, the divisibility $`t_n=O(q^n)`$ and the finite Taylor expansions of all products at $`q=0`$. Thus continuation uses only the rational function $`\Phi_x`$, regular at $`x=1/\eta`$ from the formula in §2 of [`incidence-character-pencil-exact.md`](incidence-character-pencil-exact.md). In particular this argument does not assert absolute convergence at $`s=0`$.

At the zero vector set $`s=1+u`$ and $`t=p^{-u}`$. Formula (3) becomes $`J(\eta t,t/\eta)`$ since all centered waves vanish there. By the coefficient symmetry and (8) of [`half-step.md`](half-step.md) this gives
```math
\begin{split}
     C_p(t)&:=\sum_{k\ge0}c_k t^k,\qquad c_k=p^{-k}b_{p^k}(0),\\
     C_p(t)&=\frac{(t^2,\lambda^2t^2;t^4)_\infty}
                    {(t^4,\lambda^2t^4;t^4)_\infty}
                  \prod_{j\ge0}\frac{P(t^{2j+1})}{P(t^{2j+2})},
                \qquad P(T)=1-\frac{a_p}p T+\lambda T^2 .
 \end{split}                                                       \tag{7}
```
The product identity there, initially for real $`0<t<1`$, holds on $`|t|<1`$ by holomorphy. In particular this solution does not give a table uniformly bounded by $`O(p^{\beta k})`$ for any $`\beta<1`$, even with $`p`$ fixed. We quantify this next.

## 3. The coefficient asymptotic

Factor $`P(T)=(1-\alpha T)(1-\bar\alpha T)`$, where $`|\alpha|=p^{-1/2}`$. Set $`d=a_p/p,\ t_j=\alpha^j+\bar\alpha^j`$ in this section and the rest of the note, separate from the Newton coefficients of §1. Define real constants
```math
\begin{split}
   A&=\frac12\sum_{\ell\ {\rm odd}\ge1}
             \frac{1+\lambda^{2\ell}+t_{2\ell}/2}{\ell^2},\qquad
   A_-=\sum_{\ell\ {\rm odd}\ge1}\frac{t_\ell}{\ell^2},\\
   B&=\sqrt{\frac2\pi(1-\lambda^2)P(1)},\qquad
            \phi=\frac12\arg P(i)=\frac12\arg(1-\lambda-i d),
 \end{split}
```
using the argument between $`-\pi/2`$ and $`\pi/2`$. The parameter $`B`$ uses $`P(1)=\#E(\mathbb F_p)/p`$. All statements below hold uniformly for odd primes satisfying the elliptic trace bound with integral $`a_p`$.

Except for the four pairs
```math
(p,a_p)=(3,2),(3,3),(5,4),(7,5),              \tag{8}
```
we have $`A>A_-`$ and
```math
\boxed{\displaystyle
       c_k=\frac{B\sqrt{A}}{\sqrt\pi\,k}
              \exp(2\sqrt{Ak})\cos(\phi-\pi k/2)
                                     \left(1+O(k^{-1/2})\right).}  \tag{9}
```
If $`a_p=0`$, every odd coefficient is identically zero. For nonzero trace the relative estimate in (9) applies also to odd $`k`$, even as $`|a_p|/p\to0`$. At the four exceptional pairs $`A_->A`$ and
```math
\boxed{\displaystyle
       c_k=\frac{(-1)^k B\sqrt{A_-}}{\sqrt{2\pi}\,k}
                 \exp(2\sqrt{A_-k})\left(1+O(k^{-1/2})\right).}    \tag{10}
```
In particular $`\limsup_{k\to\infty}|b_{p^k}(0)|^{1/k}=p`$, and the terms of the origin Dirichlet series at $`s=1`$ do not even tend to zero. Its radial limit is nevertheless zero by (7) and the positive-axis estimate of the half-step note. One can also see this by the calculation below at $`t=e^{-z}`$, which gives $`C_p(e^{-z})\sim\sqrt2 B\sqrt z`$ for $`z\downarrow0`$.

## 4. Dominant directions on the coefficient circle

For $`|t|<1`$ take the logarithm of (7) vanishing at zero. We have
```math
\log C_p(t)=
       -\sum_{j\ge1}\left\{
         \frac{(1+\lambda^{2j})t^{2j}}{j(1+t^{2j})}
                      +\frac{t_j t^j}{j(1+t^j)}\right\}.           \tag{11}
```
At $`t=e^{-v+i\theta}`$ with $`v>0`$, the $`j`$-th summand multiplied by $`v`$ is $`O(j^{-2})`$ uniformly by $`v/(\exp(bjv)-1)\le1/(bj)`$ for $`b=1,2`$.

Consider any sequence $`v\downarrow0`$ on which $`\theta\to\theta_0`$ and $`(\theta-\theta_0)/v\to\gamma`$ in the extended real line, using local angular representatives. The trace parameters may vary along any convergent subsequence, with limiting values used below. By dominated convergence the limit of $`v\log|C_p(t)|`$ is
```math
\frac1{1+\gamma^2}\left(
        \sum_{e^{2ij\theta_0}=-1}\frac{1+\lambda^{2j}}{2j^2}
                      +\sum_{e^{ij\theta_0}=-1}\frac{t_j}{j^2}
                       \right).                                   \tag{12}
```
For infinite $`\gamma`$ the limit is zero. Only the displayed resonances enter, by the first-order expansion of $`1-\exp(-bj(v-i(\theta-\theta_0)))`$.

At $`e^{i\theta_0}=\pm i`$ the parenthesis is $`A`$, and at $`-1`$ it is $`A_-`$. Also $`A\ge3\pi^2/64`$, since $`1+\lambda^{2j}-\lambda^j\ge3/4`$. At a root of order $`4D,\ D\ge2`$, the first resonant set consists of $`j=D`$ times odd integers, and the second of $`j=2D`$ times odd integers. Its parenthesis is bounded above by
```math
\frac{(1+1/9)\pi^2}{16D^2}+
                \sum_{j\ge4}\frac{2\cdot3^{-j/2}}{j^2}<0.21.
```
At a root of order $`2D`$ for odd $`D\ge3`$, only the second sum can occur, bounded above by $`\sum_{j\ge3}2\cdot3^{-j/2}/j^2<0.11`$. All other angles have no resonances.

To distinguish $`A`$ from $`A_-`$, for $`p\ge17`$ use
```math
A\ge(1-1/17)\pi^2/16,\qquad
       A_-\le\sum_{j\ge1}\frac{2\cdot4^{-j}}{j^2}
                                   \le \tfrac12+\tfrac1{24}.
```
For negative trace $`A_-<0`$. Indeed for odd $`j`$,
```math
|t_j|\le j |d|\lambda^{(j-1)/2},            \tag{13}
```
by $`|\cos(j\theta)|\le j|\cos\theta|`$ at odd $`j`$. Thus the tail after the first odd term in $`A_-`$ is at most $`|d|\lambda/(3(1-\lambda))\le|d|/6`$. For the remaining finite positive traces the following bounds separate the two constants. The bounds are rounded outwards.

| $`p`$ | Positive traces with $`A_- > A`$ | Lower bound for $`\vert A-A_-\vert `$ over all positive traces |
|---:|---|---:|
| 3 | 2, 3 | 0.007 |
| 5 | 4 | 0.043 |
| 7 | 5 | 0.037 |
| 11 | none | 0.10 |
| 13 | none | 0.11 |

For a reproducible check separate $`\pi^2/16`$ in $`A`$, use $`333/106<\pi<355/113`$, and sum the remaining odd indices through 31 by $`t_0=2,\ t_1=d,\ t_j=d t_{j-1}-\lambda t_{j-2}`$. Either series tail is below $`10^{-8}`$ by geometric comparison with $`\lambda\le1/3`$.

Let $`A_0=\max(A,A_-)`$. It follows that outside angular arcs of radius $`v`$ about the dominant roots there is a uniform $`\epsilon>0`$ such that, for small $`v>0`$,
```math
|C_p(e^{-v+i\theta})|
                              \le \exp((A_0-\epsilon)/v).          \tag{14}
```
For otherwise extract subsequences as in (12). The parameters range over a compact set on adjoining $`\lambda=d=0`$. A nondominant resonance has a uniform gap, and at a dominant resonance $`|\gamma|\ge1`$ costs at least a factor two in (12). This is a contradiction.

## 5. Expansions on the dominant arcs

Take $`z_0=v-i\theta'`$ with $`v>0,\ |\theta'|\le v`$; write powers with the principal logarithm. All the following errors are uniform in this sector. Let
```math
U_b(z_0)=(e^{-b z_0};e^{-b z_0})_\infty .
```
The standard Dedekind eta transformation gives, for $`b=2,4,8`$,
```math
U_b(z_0)=\sqrt{\frac{2\pi}{b z_0}}\,
             \exp\!\left(-\frac{\pi^2}{6b z_0}+\frac{b z_0}{24}\right)
                                 (1+O(e^{-c/v})) .
```
Indeed the remaining product has argument $`\exp(-4\pi^2/(b z_0))`$ of exponentially small modulus. The first quotient $`(t^2;t^4)_\infty/(t^4;t^4)_\infty`$ of (7) is $`U_4/(U_8 U_2)`$ for $`t=\pm i e^{-z_0}`$, by splitting even and odd indices. It is $`U_2/U_4^2`$ for $`t=\pm e^{-z_0}`$. These give respectively
```math
\sqrt{2z_0/\pi}\ \exp(\pi^2/(16z_0)-z_0/4),
       \qquad 2\sqrt{z_0/\pi}\ \exp(-z_0/4)
```
up to the exponentially small relative errors.

For the remaining logarithm (11) the coefficients $`\lambda^{2j},t_j`$ decrease geometrically. For $`\xi`$ a fourth root of unity use
```math
-\frac{\xi e^{-b jz_0}}{1+\xi e^{-b jz_0}}
      =\begin{cases}
           (b jz_0)^{-1}-1/2+O(j|z_0|),&\xi=-1,\\
           -\xi/(1+\xi)+O(j|z_0|),&\xi\ne-1 .
        \end{cases}
```
These estimates hold uniformly even for $`jv\ge1`$, by the elementary denominator bound on that range. Thus the residual singular terms complete the coefficients of $`1/z_0`$ to $`A`$ at $`\pm i`$ and $`A_-`$ at $`-1`$. The real constant of the logarithm is $`\tfrac12\log((1-\lambda^2)P(1))`$ at all three points. At $`i`$, the extra imaginary constant is
```math
-\tfrac12\sum_{j\ {\rm odd}}t_j i^j/j=i\phi ,
```
by the logarithm of $`P(i)`$. At $`-i`$ it is the negative. Consequently
```math
\begin{split}
       C_p(i e^{-z_0})&=B e^{i\phi}\sqrt{z_0}\,\exp(A/z_0)
                                                      (1+O(v)),\\
       C_p(-i e^{-z_0})&=B e^{-i\phi}\sqrt{z_0}\,\exp(A/z_0)
                                                      (1+O(v)),\\
       C_p(-e^{-z_0})&=\sqrt2 B\sqrt{z_0}\,\exp(A_-/z_0)
                                                      (1+O(v)).
 \end{split}                                                       \tag{15}
```
The same calculation at $`+1`$ has no exponential singular term.

For uniformity of the odd coefficients, let $`L_{\rm odd}(t)`$ denote the odd part of the logarithm in (11). Then
```math
L_{\rm odd}(t)=-\sum_{j\ {\rm odd}}
                            \frac{t_j t^j}{j(1-t^{2j})},\qquad
       L_{\rm odd}(i e^{-z_0})=i\phi+O(|d|v^2).
```
In the last calculation the fraction $`t^j/(1-t^{2j})`$ is $`i^j/(2\cosh(j z_0))`$. Use (13), with the quadratic Taylor remainder for $`jv\le1`$ and a uniform bound for the remaining terms. Since $`|\sin\phi|\asymp |d|`$ and $`\cos\phi\gg1`$ on the compact parameter range, the odd and even parts of $`C_p`$ at $`i e^{-z_0}`$ have the first expansion of (15) with $`e^{i\phi}`$ replaced respectively by $`i\sin\phi`$ and $`\cos\phi`$, each with relative error $`O(v)`$ for nonzero leading factor. This follows by taking the exponential of the even part of the log and multiplying by $`\sinh`$ or $`\cosh`$ of its odd part. When $`d=0`$ the odd part vanishes identically. On the rest of the circle $`|L_{\rm odd}(t)|\ll |d|/v`$ by (13). Integrating the exponential along the segment between $`\log C_p(t)`$ and $`\log C_p(-t)`$ bounds the odd part of $`C_p(t)`$ by
```math
|L_{\rm odd}(t)|\max(|C_p(t)|,|C_p(-t)|).
```
When the dominant roots are $`\pm i`$, the complementary arcs in (14) are stable under sign change. This proves that the small odd factor is retained also in the exponentially small error from the rest of the circle.

## 6. Recovering the coefficients

Use Cauchy's coefficient integral on $`|t|=e^{-v}`$ with $`v=\sqrt{A_0/k}`$. At a dominant root $`\xi`$, $`t=\xi e^{-z_0}`$, the local contribution after removing $`\xi^{-k}`$ and the constant in (15) has main integral
```math
\frac1{2\pi}\int_{-v}^{v}
                \sqrt{z_0}\exp(A_0/z_0+k z_0)\,d\theta'
      =\frac{\sqrt{A_0}}{2\sqrt\pi\, k}
                          e^{2\sqrt{A_0 k}}(1+O(v)).              \tag{16}
```
To verify the error, put $`y=\sqrt{A_0}\theta'/v^{3/2}`$. The real part of the exponent after subtraction of $`2A_0/v`$ is
$`-y^2/(1+\theta'^2/v^2)\le-y^2/2`$, an integrable majorant after exponentiation. Outside $`|y|\le v^{-1/12}`$ the error is negligible. Inside that interval the exponent is
```math
2A_0/v-y^2-i\sqrt{v/A_0}\,y^3+O(v y^4),
```
and $`\sqrt{z_0/v}=1-i\sqrt{v/A_0}\,y/2+O(v y^2)`$. The terms of order $`\sqrt v`$ integrate to zero by oddness. The remaining integrated error is $`O(v)`$ relative to the main Gaussian integral, by its finite moments through degree six. The Jacobian and $`\sqrt v`$ prefactor give $`v^2/(2\sqrt{\pi A_0})=\sqrt{A_0}/(2\sqrt\pi k)`$. The same Gaussian majorant controls the $`O(v)`$ errors of (15). The complement (14) is exponentially smaller.

For $`\xi=\pm i`$ combine the two contributions, using the even or odd part according to $`k`$ to retain the relative error as explained in §5. This gives (9). When the only dominant root is $`-1`$, its prefactor is $`\sqrt2 B`$ and (16) gives (10). All constants used in this argument are uniform since the dominant $`A_0`$ stays in a positive compact interval.

## 7. The sharp depth scale for ordinary partial sums

For $`v>0`$ and integer $`k\ge1`$, set
```math
R_k(v)=C_p(e^{-v})-\sum_{0\le j<k} c_j e^{-jv}.
```
This $`R_k`$ denotes a remainder, separate from the quadratic root counts of §1. As $`v\downarrow0,\ k\to\infty`$ with no relation imposed, uniformly in the prime and trace,
```math
\boxed{\displaystyle
       \frac{|R_k(v)|}{C_p(e^{-v})}
          \asymp \frac{\exp(2\sqrt{A_0 k}-kv)}{k\sqrt v}.}           \tag{17}
```
In particular the high-depth transition is centered at
```math
k=\frac{4A_0}{v^2}-\frac{3\log(1/v)}v.        \tag{18}
```
Changing this $`k`$ by $`D/v`$ for bounded real $`D`$, with integer rounding, gives a relative error comparable to $`e^{-D/2}`$. The same estimate holds for $`|D|=O(\log(1/v))`$ with fixed implied constant. This follows by Taylor expansion of the exponent at $`4A_0/v^2`$, using the first derivative $`-v/2`$ and a remainder $`O(v\log^2(1/v))`$. If $`kv^2`$ stays in a compact subinterval of $`(0,4A_0)`$ for fixed $`p`$, the error grows exponentially in $`1/v`$.

To prove (17), write $`x=\sqrt{A_0/k}`$, $`t=e^{-v}`$, and use
```math
I=\frac{t^k}{2\pi i}
              \int_{|s|=e^{-x'}}\frac{C_p(s)}{s^{k+1}(1-t/s)}\,ds,
```
with $`x'=x+O(x^2)`$ and $`|x'-v|\ge x^2`$, for example one of $`x\pm 2x^2`$. For $`x'<v`$ the integral is $`R_k(v)`$, by geometric expansion. For $`x'>v`$ it is the negative partial sum, hence $`R_k(v)=I+C_p(t)`$. In this second case $`kv\le\sqrt{A_0 k}+O(1)`$, so $`C_p(t)\ll\sqrt v`$ is negligible compared with $`k^{-1}\exp(2\sqrt{A_0 k}-kv)`$.

On the dominant arc at $`\xi`$, the extra denominator multiplier is $`(1-\xi^{-1})^{-1}+O(v+x)`$. Elsewhere it costs at most $`O(x^{-2})`$ by the choice of radius, absorbed by (14). The estimate (16) is unchanged to relative $`O(x)`$ when the radius parameter is $`x'`$. Indeed the real exponent at the center is $`2\sqrt{A_0 k}+O(x)`$, the linear term in the scaled imaginary displacement is $`O(\sqrt x)`$ times an odd linear function, and the same Gaussian bound and oddness argument apply. For the main term in (9) the result for the integral is therefore
```math
I=\frac{B\sqrt A\,e^{2\sqrt{Ak}-kv}}{\sqrt\pi\,k}
           \left(\Re\frac{\exp(i(\phi-\pi k/2))}{1+i}+O(v+x)\right).
```
Now $`|\phi|\le\pi/6`$ by the parameter bounds. Thus the displayed real part has absolute value at least $`\sin(\pi/12)/\sqrt2`$, including on odd depths of a zero-trace prime. For (10) one simply multiplies its main term by $`e^{-kv}/2`$ with relative error $`O(v+x)`$. Together with the positive-axis equivalent in §3 these formulas prove (17) at every depth, without averaging over the cutoff.

## 8. Uniform recovery by smoothing the logarithm

The same finite coefficients give a stable calculation all the way to $`v=0`$. Define $`l_k`$ through the power series
$`\log C_p(t)=\sum_{k\ge1}l_k t^k`$ vanishing at zero. For a finite calculation the recursion
$`k c_k=\sum_{j=1}^k j l_j c_{k-j}`$, with $`c_0=1`$, determines each $`l_k`$ from the coefficients through depth $`k`$. Choose a smooth compactly supported $`\psi:[0,\infty)\to[0,1]`$ equal to one near zero. Then for every $`M>0`$, uniformly for all $`v>0`$, $`K\ge1`$ and all the indicated primes,
```math
\boxed{\displaystyle
 \log C_p(e^{-v})=
      \sum_{k\ge1}l_k e^{-kv}\psi(k/K)
         -\frac12\int_0^\infty e^{-Kvy}(1-\psi(y))\,\frac{dy}{y}
                                     +O_{\psi,M}(K^{-M}).}         \tag{19}
```
The subtracted integral is independent of the curve, prime and trace. In particular with $`\gamma`$ Euler's constant,
```math
\boxed{\displaystyle
      \log(\sqrt2 B)=\sum_{k\ge1}l_k\psi(k/K)
             +\frac12\left(\log K+\gamma+
                  \int_0^\infty(\psi(y)-\mathbf1_{y<1})\frac{dy}{y}\right)
                                     +O_{\psi,M}(K^{-M}).}         \tag{20}
```

To see this, (11) gives the Dirichlet series for $`\Re s>1`$
```math
\sum_{k\ge1} l_k k^{-s}=
     -(1-2^{1-s})\zeta(s)
       \left[2^{-s}\zeta(1+s)+
             \sum_{j\ge1}\frac{2^{-s}\lambda^{2j}+t_j}{j^{1+s}}\right].
```
The second sum in brackets is entire and uniformly bounded on fixed vertical strips by geometric decay. The alternating zeta factor is entire. The only pole is at zero, of residue $`-1/2`$. Apply Mellin inversion to
$`f(y)=e^{-Kvy}(1-\psi(y))`$ with argument $`k/K`$ and initial line two. Moving to $`\Re s=-M`$ gives precisely the integral in (19) with its negative half factor. The shift is valid for each $`Kv>0`$ by rapid Mellin decay and standard polynomial bounds for the zeta functions on fixed strips. On the final line the Mellin transform of $`f`$ is rapidly decreasing uniformly in $`Kv>0`$. Each logarithmic derivative in $`y`$ costs only polynomials in $`Kvy`$ times an exponential, or derivatives of the fixed cutoff on a compact set. The weight $`y^{-M}`$ is integrable at infinity against $`dy/y`$ and $`f`$ vanishes near zero. This proves the full uniformity in (19). Finally,
```math
\int_0^\infty e^{-cy}(1-\psi(y))\frac{dy}{y}
       =-\log c-\gamma+\int_0^\infty
                           (\mathbf1_{y<1}-\psi(y))\frac{dy}{y}+o(1)
```
as $`c\downarrow0`$, by the elementary exponential integral at one and dominated convergence on the difference. Use $`c=Kv`$ and $`C_p(e^{-v})\sim\sqrt2 B\sqrt v`$ to obtain (20).

For instance, using $`K=X^\epsilon`$ at every prime up to $`X`$, (19) or (20) can be summed with total error $`O_{\psi,\epsilon,J}(X^{-J})`$ for each fixed $`\epsilon,J>0`$, by taking $`M`$ sufficiently large. This does not justify replacing a continued infinite Euler product by a partial product, and no assertion of small bit complexity follows. In particular these coefficient identities recover the local point-count normalization but do not identify the global leading coefficient with a regulator and a torsor count.

The companion [`incidence-character-pencil-saddle-check.py`](../checks/incidence-character-pencil-saddle-check.py) verifies the four exceptional pairs by rational bounds. For six sample prime and trace pairs it compares the simultaneous series to (7) and checks coefficient symmetry by exact rational expansions through degree eight. It then uses exact integer recursions for $`p^k c_k`$ through depth 384. On the final four depths, the maximum numerical relative differences from the leading coefficient and cutoff equivalents were below 0.15 and 0.18 respectively. The absolute differences in the smoothed logarithm (20) at depth 384 were below 0.0006. The numerical comparisons are finite tests of the normalizations and do not certify asymptotic error bounds.
