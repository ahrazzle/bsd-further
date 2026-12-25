# The finite angular spectrum up to the midpoint

This calculation uses [the angular operator](ideal-reflections.md) and [its good-prime quadratic equation](local-spectrum.md) for the abscissa pencil of a global minimal elliptic equation. The normalized Euler product of its leading eigenvalues extends to a complex neighborhood of the whole real interval $`0\le s\le1/2`$. At the midpoint the eigenfunctions, normalized to have mean one, produce a singular product of probability measures. We compute their second moments and their values on rational split directions.

## 1. A finite matrix at every prime

Put
```math
q=p^{-1},\qquad z=p^{-s},\quad z'=p^{s-1},\quad
 R=z'/z,\qquad \beta=\frac{1-z^2}{1-(z')^2}.
```
For now $`0<s<1/2`$. Let $`P_j`$ be conditional averaging on projective classes at depth $`j`$, with $`P_0`$ the full mean for projective probability $`\eta_p`$. Write
```math
D_s=(1-\beta R)P_0+\beta(1-R)\sum_{j\ge1}R^jP_j,
 \qquad K_s f=D_s(W_s f),\qquad
 W_s=\beta R^{-k}\frac{1-\chi z'}{1-\chi z}.
```
Here $`k`$ is the local order index exponent of the discriminant $`\Delta`$, and $`\chi=1,-1,0`$ for split, unramified nonsplit and ramified respectively. Branch points have measure zero. The reciprocal $`1/W_s`$ extends by zero at them.

Partition the slope space into finitely many balls $`B`$ of depths $`n_B\ge1`$. Off the branch points the index and quadratic type are locally constant, so we may take ordinary balls on which $`W_s=w_B(s)`$ is constant. Use one special ball for each $`\mathbb Q_p`$-rational branch point, sufficiently small that in a coordinate $`u\in\mathbb Z_p`$ on that ball the quartic is
```math
\Delta=4p^{2k_B}u .
```
The coordinate preserves conditional Haar probability and sends depth $`n_B+j`$ to depth $`j`$. Indeed in an integral affine chart centered at the simple root $`\theta_0`$, choose $`n_B`$ so large that the linear term dominates in every difference on that ball. Choose its parity so $`v_p(\Delta'(\theta_0))+n_B=2k_B+v_p(4)`$ for an integer $`k_B\ge0`$. Dividing the quartic by $`4p^{2k_B}`$ is then a bijective isometry in the rescaled coordinate by simple lifting. This includes $`p=2`$.

On this ball $`W_s=R^{-k_B}W^0_s(u)`$, where the model is the order of discriminant $`4u`$. Let $`Q_j`$ average on $`u\bmod p^j`$ and $`Q_R=(1-R)\sum_{j\ge0}R^j Q_j`$. Then
```math
Q_R W^0_s=1+\beta R(1-1/W^0_s),\qquad
               \langle W^0_s\rangle=\gamma=\frac{1-q}{1-qR}.      \tag{1}
```
For the proof set $`r_j(u)=\#\{y\bmod p^j:y^2=u\}`$, with $`r_0=1`$. Each $`r_j-r_{j-1}`$ has conditional mean zero at depth $`j-1`$, since the $`p`$ lifts of each old root are counted once across the $`p`$ lifts of $`u`$. The local series $`H_s=1+\sum_{j\ge1}(r_j-r_{j-1})z^j`$ therefore satisfies $`Q_R H_s=H_{1-s}`$ and $`\langle H_s\rangle=1`$. Convergence holds in $`L^1`$. With $`C_1=(1-(z')^2)/(1-R)`$, the affine order identities are
```math
H_s=C_1(W^0_s-\beta R),\qquad
 H_{1-s}=C_1(1-\beta R/W^0_s).
```
These follow by summing the index polynomial, including at two as in [the order calculation](circle-density.md) §1. They prove (1).

Use one basis vector $`e_B=\mathbf1_B`$ per ball and on each special ball add
```math
f_B=e_B\,\frac{1-\gamma/W^0_s}{1-R}.
```
Its conditional mean against $`W_s`$ is zero. The two functions on a special ball are independent since valuations of the index are unbounded there. Define the piecewise constant function
```math
L_B=(1-\beta R)\eta_p(B)
       +\beta(1-R)\sum_{1\le j<n_B}R^j P_j e_B.
```
The term at $`j=0`$ here denotes a constant function. On an ordinary ball the column of the matrix is
```math
K_s e_B=w_B(s)(L_B+\beta R^{n_B}e_B).
```
For special balls put
```math
a=\frac{\beta R}{\gamma}=\frac{R-q}{1-q},\qquad
        b=\frac{1-\gamma}{1-R}=\frac{q}{1-qR},\qquad
        c_B=\beta R^{n_B-k_B}.
```
The other columns are
```math
\begin{split}
 K_s e_B &=\gamma R^{-k_B} L_B+
        c_B\big((1-(1-R)ab)e_B+(1-R)a f_B\big),\\
 K_s f_B &=c_B\big(b(1-a)e_B+a f_B\big).
 \end{split}                                                       \tag{2}
```
Indeed the terms with $`j<n_B`$ use only conditional means, while $`j\ge n_B`$ gives $`c_B Q_R`$ on the model multiplied by $`W^0_s`$. Substitute (1). All identities on special balls use the continuous representatives, justified also by the geometric bound $`O_{p,s}(R^{-j/2})`$ for conditional means of $`W_s`$ at depth $`j`$.

Let $`M_p(s)`$ be this finite matrix and $`\nu_p(s)`$ the spectral radius of $`K_s`$ on continuous functions. The two spectral radii agree. Indeed $`K_s`$ is positive, so its $`n`$-th power has norm $`\|K_s^n1\|_\infty`$. The invariant finite-dimensional space contains one. The spectral radius formula gives equality.

For $`0<s<1/2`$ this matrix has nonnegative entries, with connected indicator columns and positive entries between each extra coordinate and its own indicator. For instance $`b\le q/(1-q)\le1`$ and $`0<a<1`$. Each diagonal is positive. Thus its leading eigenvalue is simple and positive. The corresponding function can be chosen strictly positive by iterating the constant one, using the finite Perron theorem and $`1-\beta R>0`$. The matrix is analytic through both endpoints, even though the functions used as a basis need not be bounded uniformly there. At zero it is a rank-one matrix from the full mean, whose simple nonzero eigenvalue is
```math
\nu_p(0)=\frac{c_p(E)L_p(E,1)^{-1}}{(1+q)^2}.
                                                                    \tag{3}
```
For example this follows by averaging $`W_0`$, which equals $`H_0/(1+q)`$ almost everywhere, with the angular mass formula for $`(1-q^2)H_0`$. The expectation on each special ball also follows directly from $`\gamma R^{-k_B}`$.

At the other endpoint $`M_p(1/2)=1_{\rm mat}`$, the identity matrix. The quotient
```math
\frac{M_p(s)-1_{\rm mat}}{1-R}
```
is analytic through $`1/2`$. Its limiting off-diagonal entries are nonnegative and give a strongly connected directed graph. Indeed $`L_B/(1-R)`$ contains the positive constant $`(1+q)\eta_p(B)/(1-qR)`$, and on the special coordinates $`a\to1`$, $`(1-a)/(1-R)=1/(1-q)`$. Adding a sufficiently large positive multiple of the identity makes the limiting matrix nonnegative and primitive. Its largest real eigenvalue is simple. Simple-root continuation now gives an analytic branch for $`\nu_p(s)`$ through $`1/2`$, with $`\nu_p(1/2)=1`$. This proves local analytic continuation in a neighborhood of the entire interval, with no reduction-type exception.

## 2. A uniform Euler correction

Write $`a_p=p+1-\#E(\mathbb F_p)`$ at good primes. Define
```math
Q_p(s)=\frac{L_p(E,2-s)}{L_p(E,1+s)}
                \left(\frac{1-p^{-1-2s}}{1-p^{-3+2s}}\right)^2.
```
Then
```math
\boxed{\displaystyle \mathcal C(s)=\prod_p\frac{\nu_p(s)}{Q_p(s)}}
                                                                    \tag{4}
```
converges normally to a nonvanishing holomorphic function in a complex neighborhood of $`[0,1/2]`$. Its values at the endpoints are
```math
\mathcal C(0)=\frac{\zeta(2)^2 c}{\zeta(3)^2 L(E,2)},
         \qquad \mathcal C(1/2)=1.
```

For a good odd prime the quadratic equation of the local spectrum calculation gives a convenient change of variable
```math
\nu_p=1-(1-R)X,\qquad U=a_p q z+q(z^2+q),\qquad
 B=1+2q-q(z^2+q+(z')^2).
```
Substitution and cancellation of $`(1-R)^2`$ yield
```math
(1-qR)^2X^2-(B+(1-R)U)X+U=0.                        \tag{5}
```
Indeed with $`T,D`$ its original trace and determinant one has
$`1-T+D=(1-R)^2U/(1-qR)^2`$ and $`1-D=(1-R)B/(1-qR)^2`$.
The smaller root for $`X`$ gives the larger eigenvalue along the real interval. At the midpoint the two $`X`$-values are
```math
X_\pm=\frac{1+3q\ \pm\sqrt{1+6q+q^2-4a_p q^{3/2}}}
                             {2(1-q)},                            \tag{6}
```
which are distinct by Hasse.

For a uniform argument use the strip $`-\delta\le\Re s\le1/2+\delta`$ with $`\delta=1/32`$. There
```math
|U|+|(1-R)U|\ll q^{1/2-\delta},\quad |B-1|\ll q^{1-2\delta},
 \quad |qR|\le q^{1-2\delta},\qquad |R U^2|\ll q^2.
```
The last bound uses $`Rz^2=q`$. For large $`p`$, (5) has one root near zero and the other near one, uniformly throughout this strip, so the root near zero is holomorphic. The polynomial evaluated at $`U`$ equals
```math
U(1-B)+R(1-2q+q^2R)U^2 .
```
It follows by the uniform separation that $`X=U+O(q^{3/2-3\delta})`$. Consequently
```math
\nu_p=1-a_p q(z-z')-q(z^2-(z')^2)+O(q^{3/2-5\delta}).
```
In the first two terms use $`(1-R)z=z-z'`$, $`(1-R)(z^2+q)=z^2-(z')^2`$. Expansion of $`Q_p(s)`$ gives the same estimate, since its elliptic denominator $`1-a_p q z'+q(z')^2`$ differs from one by $`O(q^{1-\delta})`$. This proves normal convergence at large primes. Shrink the neighborhood to deal with the finitely many remaining factors by §1 and positivity on the real interval. Formula (3) gives the stated value at zero.

The corresponding regularized product is
```math
\mathcal V_f(s)
   =\frac{L(E,2-s)\zeta(3-2s)^2}{L(E,1+s)\zeta(1+2s)^2}
                                                      \mathcal C(s).
                                                                    \tag{7}
```
Near zero this agrees with (9) of the angular operator calculation by absolute convergence of the extra Euler factors. It is meromorphic near the full interval. In rank two its limit at zero is $`4\zeta(2)^2c/C_E`$. Its midpoint value is one for $`L(E,3/2)\ne0`$. At conductor 389 the bounded certificate in [the cone calculation](circle.md) excludes noncentral real zeros throughout the denominator interval. Formula (7) does not assert convergence of the uncorrected prime-cutoff product.

One can also differentiate (4) at the midpoint. The good-prime term in the logarithmic derivative is
```math
2X_-\log p-\frac{Q'_p(1/2)}{Q_p(1/2)}
```
by (5)–(6), and the series of these differences converges absolutely by the same uniform bounds and Cauchy's formula.

## 3. The eigenfunction at the midpoint

Use now only good odd primes $`\mathcal P`$, and normalize the positive eigenfunction $`g_{p,s}`$ to mean one. For $`k<\infty`$ its one-sided limit as $`s\uparrow1/2`$ is
```math
\boxed{\displaystyle
  g_{p,*}(\theta)=
    \frac{Y_p+k+\chi/(\sqrt p-\chi)}
         {\left\langle Y_p+k+\chi/(\sqrt p-\chi)\right\rangle},
 \qquad Y_p=X_+-\frac{2q}{1-q}.}                                  \tag{8}
```
Branch directions themselves are null sets and may be assigned any finite values. The limit holds in every fixed finite $`L^j(\eta_p)`$. In particular it specifies a particular midpoint vector, even though the operator there has degenerated to the identity.

To see this use the exact eigenfunction in the local spectrum calculation. Write $`d=\beta R/\nu_p`$. Up to normalization its value is $`1-d R^k(1-\chi z)/(1-\chi z')`$. Divide by $`1-d`$, obtaining
```math
1+\tau\left(\frac{1-R^k}{1-R}
               +R^k\frac{\chi z}{1-\chi z'}\right),\qquad
  \tau=\frac{\beta R}{(1+q)/(1-qR)-X}.
                                                                    \tag{9}
```
This uses $`1-\beta R=(1-R)(1+q)/(1-qR)`$. The denominator in $`\tau`$ is positive for $`0<s<1/2`$ since $`\nu_p>\beta`$. At $`s=1/2`$ it is $`(1+q)/(1-q)-X_-=Y_p`$ by (6), and $`Y_p\ge1`$ by Hasse. At $`s=0`$ the vector has limit one. The expression (9) is bounded by $`O_p(1+k)`$ on the whole interval. Since $`\Pr(k\ge i)\ll p^{-2i}`$ for $`i\ge1`$ by simple reduction, the assertions follow by dominated convergence and the positive mean.

The estimates
```math
\begin{split}
       g_{p,s}&=1+\chi z'+O(q) \quad(k=0),\qquad
                                  g_{p,s}\ll 1+k \quad(k\ge1),\\
       \left\langle g_{p,s}^2\right\rangle
                 &=1+(z')^2+O(q^{3/2})
 \end{split}                                                       \tag{10}
```
are uniform on $`0\le s\le1/2`$, with the endpoint convention (8). For large $`p`$, (5) gives $`X=O(\sqrt q)`$ and hence $`\tau\ll R`$. Also
$`\tau z=\beta z'(1+O(\sqrt q))=z'+O(q)`$ since $`z^2 z'=qz`$. Thus (9) has the asserted first estimate before normalization. Its mean is $`1+O(q)`$, using $`\langle\chi\mathbf1_{k=0}\rangle=-a_p/(p+1)=O(\sqrt q)`$, with $`\chi=0`$ on the ramified classes. The remaining directions have probability $`O(q^2)`$ and the displayed tail estimate bounds their weighted contribution. This proves both individual bounds after normalization. The second moment follows by computing the variance and using $`\Pr(\chi^2=1,k=0)=1+O(q)`$.

Consequently for each $`s<1/2`$ the finite products of $`g_{p,s}`$ converge in $`L^2`$ for the product probability $`\eta=\bigotimes_{p\in\mathcal P}\eta_p`$, with mean one. Indeed they are a martingale with bounded second moments by (10). If $`G_s`$ denotes the limit,
```math
\|G_s\|_2^2=\zeta^{\mathcal P}(2-2s)\,\mathcal B(s),\qquad
 \mathcal B(s)=\prod_{p\in\mathcal P}
                 (1-p^{-2+2s})\left\langle g_{p,s}^2\right\rangle .
```
Here $`\zeta^{\mathcal P}`$ includes only the indicated primes. The correction $`\mathcal B`$ is continuous and strictly positive up to $`1/2`$ by (10). Thus the second moment has a simple divergence even though (4) is regular.

At $`1/2`$ write $`G_{*,X}=\prod_{p\in\mathcal P,\ p\le X}g_{p,*}`$. Its second moment grows as a positive constant times $`\log X`$. More strongly
```math
\int \sqrt{G_{*,X}}\,d\eta
             \sim C_0(\log X)^{-1/8}\quad(C_0>0).
```
Indeed at one prime $`\langle |g_{p,*}-1|^3\rangle\ll q^{3/2}`$ by (10) and the tail for $`k`$. Taylor expansion at one gives $`\langle\sqrt{g_{p,*}}\rangle=1-q/8+O(q^{3/2})`$. The cubic error estimate extends to all nonnegative values by bounding the ratio off a neighborhood of one. Multiply and use Mertens' theorem. The nonnegative martingale $`G_{*,X}`$ converges almost surely to zero by this estimate and Fatou's lemma. The product probability $`\bigotimes_{p\in\mathcal P}g_{p,*}\eta_p`$ is singular with respect to $`\eta`$. For example, under the tilted probability the reciprocal products are also nonnegative martingales with the same square-root expectations, so they tend to zero there.

## 4. Values on rational split directions

For a primitive integral direction $`v`$ of nonzero square discriminant $`\Delta(v)=f^2`$ define
```math
\Lambda_p=Y_p+1/(\sqrt p-1),\qquad
      M_X=\prod_{\substack{p\in\mathcal P\\p\le X}}
             \frac{\Lambda_p}
              {\left\langle Y_p+k+\chi/(\sqrt p-\chi)\right\rangle}.
```
Then the exact identity
```math
\frac{G_{*,X}(v)}{M_X}
     =\prod_{\substack{p\in\mathcal P,\ p\le X\\p\mid f}}
                \left(1+\frac{v_p(f)}{\Lambda_p}\right)            \tag{11}
```
follows from $`\chi=1,\ k=v_p(f)`$ at every prime in the product. Moreover
$`\log M_X\sim 2\sqrt X/\log X`$ by (10) and the prime number theorem. Thus the unnormalized products diverge at every such rational slope, while division by the common split value retains a nonconstant index weight in general. For instance on $`y^2+y=x^3+x^2-2x`$ the points $`(0,0)`$ and $`(-1,1)`$ have respective discriminants $`1`$ and $`9`$. Their ratios in (11) differ by $`1+1/\Lambda_3`$ for every $`X\ge3`$.

The mean-one midpoint product cannot be inserted as an ordinary bounded density in [the non-polar reciprocity](circle-midpoint.md). Even on the rational part, division by the common split factor changes the weights by (11). These calculations give no identification of that product with the symmetric contribution left open by the midpoint identity.

The companion calculation is in [`spectrum-interval.py`](../checks/spectrum-interval.py).
