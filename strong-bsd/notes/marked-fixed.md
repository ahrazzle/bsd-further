# The mean of a multiplicative-prime correction on one fixed curve

Use [`marked-local.md`](marked-local.md) and [`marked-moving.md`](marked-moving.md). For $`p=5`$ or $`17`$ put $`M=N/p`$ and $`L'=3M b_0=L/p`$. We will use **one** quaternion algebra, with parameter $`M`$, for this entire $`p`$-part. The result is an absolute series of Green values on that fixed compact surface and an explicit finite rational number times $`(\log p)^2`$.

For a function $`v(Y)`$ write
```math
\operatorname{Av}v=\lim_{T\to\infty}
                    \frac1{\log T}\int_1^T v(Y)\,\frac{dY}{Y}
```
when this limit exists. At $`Lh`$ for any $`h`$ on the support of $`\lambda`$ with $`p\nmid h`$, let $`J_p`$ denote projection onto the entire $`p`$-old space. Use $`H_h=H_h^1+H_h^2`$ as in [`marked-spectrum.md`](marked-spectrum.md), and any finite Fourier realization $`T_B`$ of $`\mathcal T`$. Define
```math
\mathscr L_p=\operatorname{Av}
           \sum_{\substack{h\le Y\\p\nmid h}}
                             \lambda_h\,T_B(J_p H_h).
```
This includes the finitely many small primes and **all** the higher powers prime to $`p`$. To use it just for the large inert primes of [`marked-spectrum.md`](marked-spectrum.md) (2), subtract those additional terms in their given grouping. We prove
```math
\boxed{\displaystyle
           \mathscr L_p=2\log p\ T_B\big(Q_p(\mathcal G_1,\mathcal G_2)\big)
                          +4(\log p)^2 T_B(\mathcal R_p) .}         \tag{1}
```
Here $`Q_p`$ is specified in §1, $`\mathcal R_p`$ is the elementary rational expression in §2 and the $`\mathcal G_i`$ are fixed-surface Green values specified in §3. The infinite series in $`Q_p(\mathcal G_1,\mathcal G_2)`$ converge absolutely at each index. Section 4 gives a Hecke description on the fixed surface.

## 1. The operator on Fourier sequences

For a pair of sequences $`Z=(Z^1,Z^2)`$, let $`i(a)=1+(a\bmod 2)`$, including for negative $`a`$. Write $`n=m p^s,\ p\nmid m`$. Set
```math
Q_p(Z)(m p^s)=\sum_{a\ge0}
               \left(p^{-a-1}-\mathbf1_{a<s}\right)
                                      Z^{i(a-s)}(m p^a) .           \tag{2}
```
We use it under $`\sum_a p^{-a}|Z^i(m p^a)|<\infty`$. For $`Z`$ a pair of cusp forms at a level prime to $`p`$, this is again a cusp form at the level with $`p`$ adjoined, in the $`p`$-old space. Indeed, with $`T=T_p,\ D_p=(p+1)^2-T^2`$, it equals
```math
D_p^{-1}((p+1) Z^1+T Z^2)
                  -p V_p D_p^{-1}(T Z^1+(p+1)Z^2) .                \tag{3}
```
To check the equality, expand the two inverse operators as in [`marked-local.md`](marked-local.md) §2. In the first term a coefficient at $`m p^a`$ arises from $`k=a-s+2j,\ \max(0,s-a)\le j\le s`$, with multiplier $`p^{s-a-1-j}`$. In the second term use $`k=a-s+1+2j,\ \max(0,s-1-a)\le j\le s-1`$ and the negative of that multiplier. The difference of the two geometric sums is $`p^{-a-1}-\mathbf1_{a<s}`$. Both orientations are $`i(a-s)`$. This retains the negative-index shifts omitted from the special case $`n<h`$ in that note.

In particular at level $`L'h`$, with $`Z^i_{h,p}`$ the two holomorphic products at that level, the same two traces give
```math
J_p H_h=2\log p\ Q_p(Z^1_{h,p},Z^2_{h,p})
                                                   \quad(p\nmid h). \tag{4}
```
Nothing in these trace formulas at $`p`$ needs $`h`$ prime or prime to $`3M`$. The two sides being dilated still have the weight-one eigenvalues at $`p`$ used in [`marked-spectrum.md`](marked-spectrum.md) §1.

## 2. The omitted powers of $`p`$

Write $`X_0=\mathcal A\theta,\ Y_{0,p}=\mathcal B V_M\theta`$, with coefficients $`a(j),b(j)`$ as in [`marked-moving.md`](marked-moving.md). Keep the products $`Z^1_{h,p}=(V_h X_0)Y_{0,p},\ Z^2_{h,p}=X_0 V_h Y_{0,p}`$ also for $`h`$ a power of $`p`$. Put
```math
R^i(n)=\sum_{j\ge0} Z^i_{p^{2j+1},p}(n),\qquad
      A_i(m)=Z^i_{p,p}(m),\qquad B_i(m)=R^i(m)-A_i(m).
```
All three are finite sums of rational integers. The local theta coefficient rule at this inert prime is
```math
a(p^{2u}v)=a(v),\qquad a(p^{2u+1}v)=a(v/p)
```
and likewise for $`b`$, with zero for noninteger indices. It follows that
```math
R^i(m p^a)=(1+\lfloor a/2\rfloor)
                           A_{1+((i-1+a)\bmod2)}(m)+\mathbf1_{2\mid a}B_i(m),
                              \qquad p\nmid m .                     \tag{5}
```
In this formula the subscript means to swap the two orientations if $`a`$ is odd. For $`2j\le a`$, remove $`p^{2j}`$ from the convolution to get $`Z^i_{p,p}(m p^{a-2j})`$. Increasing the argument of $`Z^i_{p,p}`$ by a factor $`p`$ interchanges the two products by the odd-power rule. For $`2j>a`$, $`m-p^{2j+1-a}v`$ is a unit for every $`v`$. The odd $`a`$ terms vanish and the even $`a`$ terms give the remaining $`B_i(m)`$. This proves (5).

Consequently the omitted-power term $`\mathcal R_p=Q_p(R^1,R^2)`$ is finite to compute. Explicitly
```math
\begin{aligned}
      \mathcal R_p(m p^s)&=C_s A_{i(s)}(m)+D_s B_{i(s)}(m),\\
      C_s&=\frac{1+p^{-1}}{p(1-p^{-2})^2}
                                    -\sum_{a=0}^{s-1}(1+\lfloor a/2\rfloor),\\
      D_s&=\frac{1}{p(1-p^{-2})}-\lceil s/2\rceil .
 \end{aligned}                                                       \tag{6}
```
This is (2) applied to (5). In particular (5) also proves the required absolute convergence.

## 3. The fixed Green series and proof of (1)

At level $`L'`$ let $`Y_p=\mathcal B V_M D`$, where $`D`$ is the normalized derivative of [`marked-spectrum.md`](marked-spectrum.md). Define
```math
\begin{array}{c|c|c}
      i& U_i\text{ (holomorphic cuspidal projection)}
                       &d_i\text{ (positive convolution)}\\ \hline
      1 &\operatorname{pr}(X Y_{0,p}) & X^+Y_{0,p}\\
      2 &\operatorname{pr}(X_0 Y_p) & X_0Y_p^+
 \end{array}
```
where $`+`$ takes just the positive modes. Then, coefficientwise at $`n>0`$,
```math
\begin{aligned}
       d_i(n)&=\sum_h\lambda_h Z^i_{h,p}(n),\\
       \mathcal G_i(n)&=d_i(n)-U_i(n).
 \end{aligned}                                                       \tag{7}
```
The first sum is finite by the coefficient convolution of [`marked-green.md`](marked-green.md) §2. Its terms with $`p\mid h`$ add up to $`-2\log p\, R^i(n)`$ since $`\chi(p)=-1`$.

The second line of (7) gives precisely the Green terms of [`marked-green.md`](marked-green.md) with $`N`$ replaced by $`M`$ and $`h=1`$, in the **opposite indexing**. The negative modes of $`X`$ give $`G^2_{1,n}`$ and those of $`Y_p`$ give $`G^1_{1,n}`$. The compact curve construction there uses $`B_M=K+Kj,\ j^2=M`$. This is still a division algebra, since the two remaining inert primes $`2,q`$, with $`q`$ the other of $`5,17`$, occur to odd order. The disjoint split-prime supports and projection proof require no sign hypothesis on the rational newform. Thus these terms are disjoint degree-zero Green pairings on the same fixed surface for every $`n`$, with the $`1/18`$ scale from (7) of that note.

Here are the convergence details. For either $`i`$ and each fixed $`m>0`$,
```math
|d_i(m p^a)|\ll_{A,m}p^a(1+a)^{-A}
                                 \qquad(A>0).                      \tag{8}
```
For the large inert primes this follows from (1) of [`marked-moving.md`](marked-moving.md) at $`Y=\infty`$, since both main terms vanish there. To obtain the opposite orientation at the same index apply that result with $`n_0=mp`$ and exponent $`a-1`$ when $`a\ge1`$. The powers of $`p`$ itself are handled by (5). For the remaining powers and the finitely many small primes use
```math
|Z^i_{h,p}(m p^a)|\ll_{m,\epsilon}
                       (1+a)p^{a/2} h^\epsilon,\qquad p\nmid h ,
```
by the proof in [`marked-moving.md`](marked-moving.md) §4. The uniform norm argument there applies also to these $`h`$, since they are prime to $`b_0`$ and $`p`$. Only $`h<m p^a`$ contribute, and the number of odd inert powers of exponent at least three and powers of 3 up to this bound is $`O_{m,\epsilon}(p^{a(1/3+\epsilon)})`$. Hence the sum of their absolute contributions with logarithms is $`O_{m,\epsilon}(p^{a(5/6+\epsilon)})`$ by adjusting the small powers. This proves (8). By the good-prime Hecke bound on the two fixed cusp forms $`U_i`$, (8) holds also for $`\mathcal G_i`$. In particular all applications of (2) to (7) converge absolutely.

For the prime-order average in (1), apply (4) and (2) at each $`n\le B`$. The finitely many subtractions $`a<s`$ have finite support in $`h`$. For the other terms the powers of exponent at least two can be summed in either order by the last absolute bound. For the large inert primes the exchange after logarithmic averaging is exactly (10) of [`marked-moving.md`](marked-moving.md). At $`n=m p^s`$ the only indices there for $`h>B`$ are $`a\ge s`$, with $`k=a-s`$ and $`n_0=n`$. The factor $`p^{-s-1}`$ in [`marked-local.md`](marked-local.md) gives the coefficient $`p^{-a-1}`$. This proves, using (7),
```math
\mathscr L_p
               =2\log p\ T_B Q_p(d_1,d_2)
                          +4(\log p)^2 T_B Q_p(R^1,R^2).
```
Now $`Q_p(U_1,U_2)`$ is $`p`$-old at level $`L`$ by (3). Its $`T_B`$ value is zero because $`f`$ is $`p`$-new. Thus the two $`d_i`$ can be replaced by the two $`\mathcal G_i`$. This proves (1). In particular the elimination of $`U_i`$ is a statement after applying the rational projection, and does not assert that the two $`U_i`$ vanish.

## 4. A Hecke resolvent on the fixed surface

For completeness we describe the geometry of the absolutely convergent part of (1). Use the order $`\mathcal O_M=\mathcal O_K+\mathcal O_K j`$ and principal subgroup $`\Gamma`$ at $`b_0`$ of [`marked-green.md`](marked-green.md) §3. Denote the corresponding compact curve by $`C_M`$. In the notation of that note, at $`N=M,\ h=1`$ set
```math
\mathfrak D_i(n)=\mathcal D^{3-i}_{1,n},\qquad
                  \mathcal G_i(n)=g_{\mathfrak D_i(n)}(z_0)/18 ,
```
where the Green potential is normalized to have mean zero. For each $`a\ge0`$ let
```math
\mathcal S(a)=\{\beta\in\mathcal O_M:\operatorname{nrd}\beta=p^a,\
       \beta\bmod l=\operatorname{diag}(p^a,1)\text{ for all }l\mid b_0\}.
```
Use the split matrix coordinates of [`marked-green.md`](marked-green.md). Acting on divisors, put
$`\mathcal H_a[z]=\sum_{\beta\in\Gamma\backslash\mathcal S(a)}[\beta z]`$.
Right multiplication by $`\Gamma`$ preserves $`\mathcal S(a)`$, so the operation is well defined. The action also extends to finite measures by the correspondence. We have
```math
\begin{aligned}
     \mathcal H_a\mathfrak D_i(m)&=\mathfrak D_i(m p^a)
                                                     &&(p\nmid m),\\
     \mathcal H_1\mathcal H_a\mathfrak D_i(m)
        &=\mathcal H_{a+1}\mathfrak D_i(m)+p\mathcal H_{a-1}\mathfrak D_i(m)
                                                     &&(a\ge1).     \tag{9}
 \end{aligned}
```

### Local verification of (9)

At $`p`$ the order is the full split matrix order. Indeed $`K_p/\mathbb Q_p`$ is unramified quadratic and $`M`$ is a unit. Write $`j`$ on $`\mathcal O_{K,p}`$ as a unit of norm $`M`$ times conjugation. The four integral basis elements of the order then span the full endomorphism ring, as seen by reduction to $`\mathbb F_{p^2}`$, where $`x\mapsto ax+b x^p`$ gives all linear endomorphisms over $`\mathbb F_p`$. The left orbit at $`p`$ of a matrix of determinant $`p^a`$ is specified by its row lattice of index $`p^a`$. Elsewhere at finite primes a matrix in $`\mathcal S(a)`$ is a unit of the order.

Every such row lattice occurs globally with the required split congruences. We spell out the approximation input. Positive rational norms occur by the Hasse–Minkowski theorem, or Meyer's theorem applied to the indefinite five-variable form $`\operatorname{nrd}(x)-p^a t^2`$, since the quaternion algebra is division. After fixing a rational element of the desired norm, use strong approximation away from infinity for the norm-one group to impose the indicated open local conditions. At primes outside $`p`$ one needs units of norm $`p^a`$. The split and unramified quadratic local norm maps on units suffice away from 3. At 3 use $`j`$ if necessary, of norm $`-M\equiv-1\bmod3`$, followed by a scalar unit whose square gives the remaining unit of class one modulo 3. At $`l\mid b_0`$ the specified diagonal lift has the desired determinant. At $`p`$ a basis of a given row lattice can be chosen of determinant $`p^a`$. Uniqueness modulo $`\Gamma`$ follows by taking the quotient of two matrices with the same row lattice, using the unit conditions elsewhere and the identical congruences at $`b_0`$. Thus $`|\Gamma\backslash\mathcal S(a)|=1+p+\cdots+p^a`$ by the usual count of sublattices. In particular $`\mathcal H_0=1`$.

For the first formula take any quaternion $`\xi`$ in the defining set of $`\mathfrak D_i(m p^a)`$. Locally factor $`\xi=\beta\alpha`$ with $`\beta`$ as above and $`\alpha`$ in the defining ideal for $`\mathfrak D_i(m)`$ of the required norm. At $`p`$ one chooses $`\alpha`$ a unit with the prescribed determinant since $`p\nmid mM`$. Elsewhere choose a unit $`\beta`$ of norm $`p^a`$ with the stated congruences and take $`\alpha=\beta^{-1}\xi`$, which lies in the same left ideal. Use strong approximation as above for $`\alpha`$, taking its norm fixed, to realize these open conditions on $`\alpha,\xi\alpha^{-1}`$ globally. Two such factorizations differ by a middle element of $`\Gamma`$. It is integral and a unit at $`p`$ by the $`\alpha`$'s and elsewhere by the $`\beta`$'s, and is one modulo $`b_0`$. Consequently the successive left-coset sums give exactly the single sum. The split first-column weights are unchanged under the left multiplication by the diagonal reductions of $`\beta`$. This proves the first formula with the same convention for both signs as in [`marked-green.md`](marked-green.md).

For the second, an index-$`p^{a+1}`$ row lattice has exactly one intermediate index-$`p^a`$ lattice if the quotient is cyclic and $`p+1`$ if its $`p`$-torsion has dimension two. This counts precisely the factorizations in $`\mathcal H_1\mathcal H_a`$. Choose the intermediate row lattice to fix the right factor, then the left factor is integral with the required split congruences. The second case is exactly $`\xi\in p\mathcal O_M`$ for the product $`\xi\in\mathcal S(a+1)`$. After removing the scalar $`p`$, the reduction at $`b_0`$ differs from that prescribed in $`\mathcal S(a-1)`$ by the diagonal deck element with entries $`p,p^{-1}`$. Such a norm-one deck element lifts by strong approximation and fixes every $`\mathfrak D_i(n)`$ by invariance of the first-column weights. Conjugation by the same element preserves all the $`\mathcal S(a)`$. The $`p`$ excess copies therefore contribute exactly the last term of (9).

### The Green value

Write $`\mathfrak D_\pm=\mathfrak D_1(m)\pm\mathfrak D_2(m)`$, $`T=\mathcal H_1`$. For real $`0\le t<1/p`$, the identities (9) give
```math
\sum_{a\ge0}(\pm t)^a\mathcal H_a\mathfrak D_\pm
                         =(1\mp t T+p t^2)^{-1}\mathfrak D_\pm .
```
The series converges in total variation and the inverses exist on finite measures by $`\|T\|\le p+1`$ and $`t(p+1)<1+p t^2`$. At $`z_0`$ the Green values of the series can be integrated termwise for $`t<1/p`$. Indeed all supporting points of $`\mathfrak D_i(m p^a)`$ have distance from $`z_0`$ bounded below by the relation $`\cosh d\ge1+2/(m p^a)`$ for each lift, since the zero negative norm coordinate has zero weight. The logarithmic singularity therefore costs $`O_m(1+a)`$ per point on this fixed compact surface. The total variation is $`O_m(p^a)`$ by (9).

The two values at $`t=1/p`$ in the following expression are understood by the indicated limit of Green values, which exists by (8). In terms of the linear functional $`g_{\mathfrak D}(z_0)`$ of the source measure, formula (2) becomes
```math
\begin{aligned}
 Q_p(\mathcal G_1,\mathcal G_2)(m p^s)
    &=\frac1{36p}\lim_{t\uparrow1/p}
           g_{\,(1-tT+pt^2)^{-1}\mathfrak D_+
                     +(-1)^s(1+tT+pt^2)^{-1}\mathfrak D_-}(z_0)\\
    &\qquad -\sum_{a=0}^{s-1}\mathcal G_{i(a-s)}(m p^a).
 \end{aligned}
```
This requires no operator inverse on all measures at the endpoint. The $`18`$ is the Green normalization and the extra $`2`$ comes from the even and odd projections.

The formula concerns the mean of the logarithm contribution. It neither cancels the ordinary cutoff correction of [`marked-jumps.md`](marked-jumps.md) nor gives an evaluation of all the first-derivative terms in [`marked-spectrum.md`](marked-spectrum.md). In particular replacing this fixed Green value by a global height would require local contributions at the other places.
