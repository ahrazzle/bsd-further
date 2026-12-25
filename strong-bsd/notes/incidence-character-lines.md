# A common double pole for the plane cubic and all of its rational lines

Use the global minimal integral Weierstrass cubic
```math
F(X,Y,Z)=Y^2 Z+a_1XYZ+a_3YZ^2-X^3-a_2X^2Z-a_4XZ^2-a_6Z^3
```
of $`E/\mathbb Q`$. Suppose the analytic and rational ranks are two. Write $`C_E=L''(E,1)/2`$, $`R_E`$ for the regulator in the canonical logarithmic $`x`$-height $`H`$, $`d_E`$ for the torsion order, $`c=\prod_p c_p`$ for the product of component numbers and $`\Omega_E`$ for the full real period of the minimal differential.

The following series uses all integral vectors, including the vectors divisible by primes of the modulus. For a frequency $`n\in\mathbb Z^3`$ set
```math
\begin{split}
 D_q(n)&=\frac{q}{\phi(q)}\,q^{-3}
     \sum_{a\bmod q}^{*}\sum_{X\bmod q}
           e\left(\frac{a F(X)+n\cdot X}{q}\right),\\
 \mathcal D(n,s)&=\sum_{q\ge1}D_q(n)q^{-s},\qquad
 \mathcal R(n)=\lim_{s\to0}s^2\mathcal D(n,s).
 \end{split}                                                        \tag{1}
```
Here $`X`$ is a triple, $`e(x)=\exp(2\pi i x)`$, the star selects units and $`D_1(n)=1`$. The limit uses meromorphic continuation. No elliptic RH, twist theorem or Tate–Shafarevich finiteness is used in the calculations of the coefficients. Besides standard elliptic facts we use modular continuation of the elliptic $`L`$-function, the simple nonzero residues at 1 of Dedekind zeta functions of fields of degree at most three and their usual Euler factors.

## 1. The coefficients

For a primitive vector $`m\ne0`$ let $`\ell_m`$ be the line $`m\cdot X=0`$. Call it split when its intersection divisor with $`E`$ is a sum of three rational points, allowing repetitions. Put
```math
u(m)=\begin{cases}
           1/\prod_i\mu_i! &\text{if split, with multiplicities }\mu_i,\\
           0 &\text{otherwise}.
        \end{cases}
```
The series of (1) has at most a double pole at zero at **every** frequency. We show
```math
\boxed{\begin{aligned}
     \mathcal R(0)&=-\frac{c}{2C_E},\\
     \frac1B\sum_{1\le g\le B}\mathcal R(gm)
        &=\frac{u(m)}{\zeta(2)}+O_{E,\epsilon}(B^{-1/2+\epsilon}),\\
     \left.\left(\sum_{g\ge1}\mathcal R(gm)g^{-t}\right)\right|_{t=0}
        &=-u(m)\mathcal R(0).
 \end{aligned}}                                                    \tag{2}
```
The estimate is uniform over *all* primitive $`m`$. The last line is a continued value from $`\Re t>1`$. In particular it is different from the ordinary mean in the middle line. For $`m`$ meeting a singularity modulo a bad prime, $`\mathcal R(m)`$ itself can depend on the line even with multiplicities fixed. Both operations on the full set of multiples remove that dependence.

Choose each primitive vector up to sign once. In any simultaneous limit $`T,B\to\infty`$,
```math
\boxed{\displaystyle
 \frac1{T^2 B}
       \sum_{\substack{m\ {\rm primitive}/\{\pm1\}\\ \|m\|\le e^T}}
         \sum_{1\le g\le B}\mathcal R(gm)
           =\frac{2d_E^2}{3R_E}
              +O_{E,\epsilon}(T^{-1/2}+B^{-1/2+\epsilon}).}         \tag{3}
```
Here the norm is Euclidean. No split or rational-point condition occurs in the sum. For finite $`s_E=\#\operatorname{Sha}(E/\mathbb Q)`$ the strong formula is equivalent to the left side of (3) plus $`4\Omega_E s_E\mathcal R(0)/3`$ tending to zero. This last equality is open. The rank-two curve $`Y^2=X(X-10)(X-17)`$ of [`cassels-full-analytic.md`](cassels-full-analytic.md) has $`d_E=4,c=16`$.

## 2. Frequency zero

The Chinese remainder theorem and scaling $`X`$ by units make $`D_q(n)`$ multiplicative in $`q`$. Indeed the unit factors in the local additive characters may be absorbed by scaling the vector and reindexing $`a`$, by homogeneity. Absolute convergence holds for $`\Re s>2`$ by $`|D_q|\le q`$.

Fix a prime $`p`$, use $`z=p^{-s}`$ and let $`N_k`$ count the projective solutions $`F=0\bmod p^k`$ with a unit coordinate modulo multiplication by units. Put
```math
v_k=N_k/p^k,\qquad U_k=(1-p^{-1})v_k,\qquad
 n_p=\#E_{\mathrm{sm}}(\mathbb F_p).
```
Thus $`N_1=p+1-a_p(E)`$ also at bad primes, since in that case one rational singular point is added to the smooth count $`n_p=p-a_p(E)`$. At good primes $`v_k=n_p/p`$. At every prime
```math
v_k=c_p n_p/p\quad(k\text{ sufficiently large}). \tag{4}
```
This is the projective tube calculation of [`saturated.md`](saturated.md). In a chart normalized by the first unit coordinate, $`v_k`$ is $`p^k`$ times the area of the tube $`F=0\bmod p^k`$, summed over the charts. On boxes meeting the actual zero set one can use the equation and a free coordinate by the inverse function theorem. Take finitely many disjoint boxes with constant Jacobian in these coordinates, shrinking and subdividing as needed. The compact remainder contributes nothing for large $`k`$. The resulting integral of the absolute residue differential is the volume of $`E(\mathbb Q_p)`$ for the minimal differential. Smooth reduction disks have volume $`1/p`$, and translation across components proves (4).

With normalized Haar measure on $`\mathbb Z_p^3`$, put $`A_k=p^k\Pr(F(X)=0\bmod p^k)`$, $`A_0=1`$. For $`k\ge1`$ the primitive part is $`U_k`$, and vectors in $`p\mathbb Z_p^3`$ contribute $`p^{-2},p^{-1},A_{k-3}`$ for $`k=1,2,k\ge3`$, respectively. The sum over units is the difference of two full character sums, so
```math
\begin{split}
 (1-z^3)\sum_{k\ge0} A_k z^k
       &=1+p^{-2}z+p^{-1}z^2+\sum_{k\ge1}U_k z^k,\\
 \mathcal D_p(0,z):=\sum_{k\ge0}D_{p^k}(0)z^k
       &=\frac{p}{p-1}(1-z)\sum_{k\ge0} A_k z^k-\frac1{p-1}.
 \end{split}                                                        \tag{5}
```
At good primes $`(1-z^3)\mathcal D_p(0,z)=1-a_p(E)z/p+z^2/p`$ exactly. At all primes the left hand side is polynomial with value $`c_p n_p/p`$ at one. As $`L_p(E,1)^{-1}=n_p/p`$, this gives
```math
\mathcal D(0,s)=\frac{\zeta(3s)}{L(E,1+s)}J(s),
              \qquad J(0)=c,                                      \tag{6}
```
with $`J`$ a finite correction holomorphic near zero. This proves the first claim using $`\zeta(0)=-1/2`$. The factor $`q/\phi(q)`$ in (1) is important here.

## 3. Local Fourier coefficients including all contents

Fix a primitive $`m`$ and $`h\ge0`$. It is enough to work with $`p^h m`$ locally, since a unit factor makes no difference. Put
```math
A_{k,h}=p^k\int_{\mathbb Z_p^3}\mathbf1_{F(X)\equiv0\bmod p^k}
                    e\left(\frac{p^h m\cdot X}{p^k}\right)\,dX
                       \qquad (k\ge0).
```
Here the exponential uses the reduction modulo $`p^k`$, and $`A_{0,h}=1`$. Set $`A_{k,h}=0`$ for $`h<0`$, in agreement with extending the integral by averaging over lifts. Consequently for $`k\ge1`$,
```math
D_{p^k}(p^h m)=\frac p{p-1}
                                    (A_{k,h}-A_{k-1,h-1}).          \tag{7}
```
Write $`N_{k,b}`$ for the count in $`N_k`$ with $`m\cdot X=0\bmod p^b`$ also imposed, with $`N_{k,b}=N_k`$ for $`b\le0`$. Put
```math
B_{k,h}=p^{-k}N_{k,k-h},\qquad H_k=N_{k,k}\qquad(k\ge1).
```
For primitive $`X`$ sum the character over unit multiples of a projective representative. The contribution to $`A_{k,h}`$ is $`B_{k,h}-p^{-1}B_{k,h+1}`$. For $`X\in p\mathbb Z_p^3`$, substituting $`X=pY`$ gives the full identity
```math
A_{k,h}=B_{k,h}-p^{-1}B_{k,h+1}
 +\begin{cases}
    p^{-2} & k=1,\\
    p^{-1}\mathbf1_{h\ge1} & k=2,\\
    A_{k-3,h-2} & k\ge3 .
  \end{cases}                                                       \tag{8}
```

Two uniform facts will be useful. The restriction of $`F`$ to the line in unimodular integral coordinates is a primitive binary cubic at every prime. Indeed the projective Weierstrass cubic has no line component even over the residue algebraic closure. On the affine chart a factor of degree one in $`Y`$ would give a polynomial solution $`Y(X)`$ of the monic equation, impossible by degree, also in characteristic two. The line at infinity is not a component. It follows that
```math
H_b\ll p^{b-\lceil b/3\rceil}\quad(b\ge1).      \tag{9}
```
For example, factor over an extension into linear forms of unit maximum norm with a unit scalar, by the Gauss norm. In either chart with one coordinate set equal to one, a surviving parameter makes one form have absolute value at most $`p^{-b/3}`$. Its variable coefficient must then be a unit. The possible parameters for this form belong to at most one class modulo $`p^{\lceil b/3\rceil}`$, by subtraction. This proves (9) without a discriminant condition. For $`k=h+b`$, $`N_{k,b}\le p^{2h}H_b`$. Equations (7)–(9) give absolutely convergent local series $`\mathcal D_p(p^h m,z)`$ in a neighborhood of one for each $`h`$, by induction on $`h`$.

Second, for all $`b\ge1`$ and $`h\ge h_p`$ the quantity
```math
p^{-h-b}N_{h+b,b}                           \tag{10}
```
is independent of $`h`$, with $`h_p`$ depending only on the model at $`p`$. Indeed in the boxes for (4) the coordinate map back to the chart from the equation and a free coordinate is Lipschitz with fixed constant by shrinking to compact power series boxes. Use boxes mapping onto products of balls. Once $`h`$ exceeds a fixed constant, setting the equation to zero preserves the coordinates modulo $`p^b`$ throughout the tube of depth $`b+h`$. The test by the integral linear form is then constant in the transverse direction. This proves (10), with $`h_p=0`$ at good primes by smooth lifting.

For $`Z_h=\sum_{k\ge1}B_{k,h}`$, we have
```math
Z_h=\sum_{k=1}^{h}v_k+\sum_{b\ge1} p^{-h-b}N_{h+b,b},\qquad
 Z_0=\sum_{k\ge1} H_k p^{-k}.
```
The tail is independent of $`h`$ for $`h\ge h_p`$, and at each fixed prime it is bounded uniformly in $`h,m`$ by (9)–(10). In particular $`Z_h`$ is eventually affine in $`h`$ of slope $`v_\infty=c_p n_p/p`$, uniformly in $`m`$. For a split line we have exactly
```math
Z_0=3/(p-1).                          \tag{11}
```
To see this, on primitive pairs in $`\mathbb Z_p^2`$ the Haar integral of the valuation of the restricted cubic equals $`(1-p^{-1})Z_0`$ by counting projective classes at all depths. Each of its three primitive linear factors, with multiplicity, contributes $`(1-p^{-1})\sum_{k\ge1}p^{-k}`$. This works even when the reductions of the roots coincide.

Let
```math
K_{p,h}=\mathcal D_p(p^h m,1),\quad
       V_p(y)=\sum_{h\ge0}K_{p,h}y^h,\quad Z(y)=\sum_{h\ge0} Z_h y^h .
```
Writing $`W_h=\sum_{k\ge0}A_{k,h}`$, with negative subscripts interpreted as zero, (7)–(8) give
```math
\begin{split}
 W_h&=1+p^{-2}+p^{-1}\mathbf1_{h\ge1}+Z_h-p^{-1}Z_{h+1}+W_{h-2},\\
 K_{p,h}&=\frac{p(W_h-W_{h-1})-1}{p-1},\\
 (1-y^2)V_p(y)&=1+\frac1{p(p-1)}
       +\frac{1-y}{p-1}\left((p-y^{-1})Z(y)+y^{-1}Z_0\right).
 \end{split}                                                        \tag{12}
```
Thus $`P_p(y)=(1-y)(1-y^2)V_p(y)`$ is polynomial of bounded degree with bounded coefficients at each fixed prime, uniformly in $`m`$. For a split line (11)–(12) give
```math
P_p(p^{-1})=(1+p^{-1})^2,\qquad
       P_p(1)=v_\infty .                                            \tag{13}
```
At a good prime $`Z_h=Z_0+h n_p/p`$, and for a split line we get
```math
P_p(y)=K_p+(n_p/p-K_p)y,\qquad
       K_p=1+\frac2{p-1}+\frac{a_p(E)}{p(p-1)}.                     \tag{14}
```
In particular $`K_{p,2j}=K_p+j n_p/p`$ and $`K_{p,2j+1}=(j+1)n_p/p`$. The even and odd contents do not have the same local multiplier.

## 4. The pole at a nonzero frequency

For $`p\nmid g`$ good, (7)–(8) and smooth lifting give
```math
\mathcal D_p(gm,z)
    =1+\frac p{p-1}\left(\frac z{p^2}-\frac{z n_p}{p^2}
           +(1-z/p)\sum_{k\ge1} H_k(z/p)^k\right).                 \tag{15}
```
Outside a finite set depending on $`m`$, distinct geometric points of the intersection reduce separately, and the residue degrees of its orbits give the factorization pattern. If the three points are distinct, then $`H_k=H_1`$ there for all $`k`$. For each rational Galois orbit take one field of definition $`K_i`$ of a point, of degree its orbit size. The product of (15) factors as
```math
\frac{\prod_i\zeta_{K_i}(1+s)}{\zeta(1+s)}
                      \times\text{a holomorphic factor near zero}.  \tag{16}
```
Indeed the term of order $`1/p`$ in (15) is $`(H_1-1)z/p`$, up to $`O(p^{-3/2}|z|)`$ by Hasse. The degree-one factors of the Dedekind zeta functions count precisely the same roots. The remaining errors are absolutely locally summable for $`\Re s>-1/20`$ near zero, by a geometric bound on the higher degrees. Exceptional local coefficients at the finitely many other primes are holomorphic by §3. This proves the asserted continuation from the original half-plane, using the standard local factors to remove exceptions. In particular a nonsplit line has at most a simple pole, so $`\mathcal R(gm)=0`$ for every $`g`$.

For a split divisor, including repeated roots, at the nonexceptional primes
```math
H_k=\sum_i p^{k-\lceil k/\mu_i\rceil}.
```
For each root $`i`$, the sum in (15) contributes $`\sum_{j=1}^{\mu_i} z^j/p`$ to first order. Its remaining terms have a geometric majorant with ratio $`|z|^{\mu_i}/p`$. Hence the meromorphic factor replacing (16) is
```math
\frac{\prod_i\prod_{j=1}^{\mu_i}\zeta(1+js)}
                                      {\zeta(1+s)}.                \tag{17}
```
This argument also includes a double or triple rational root by itself, with the same summability estimate. There is no nonsplit divisor with a repeated root in degree three. The coefficient of $`s^{-2}`$ in (17) is $`u(m)`$, and the inverse local factor at zero is always $`(1-p^{-1})^2`$. Equations (12) and (14) now give for split lines
```math
\mathcal R(gm)=u(m)
                    \prod_p (1-p^{-1})^2 K_{p,v_p(g)}.              \tag{18}
```
The notation $`v_p(g)`$ here denotes the ordinary exponent. The product converges because at good primes away from $`g`$ the factor differs from one by $`O(p^{-3/2})`$, including the primes of root collisions. No division by a possibly vanishing exceptional factor is used.

## 5. The two operations on the contents

For a split line put $`H_m(t)=\sum_{g\ge1}\mathcal R(gm)g^{-t}`$. By (12)–(14) and (18),
```math
\begin{split}
 H_m(t)&=u(m)\zeta(t)\zeta(2t)\,M_m(t),\\
 M_m(t)&=\prod_p(1-p^{-1})^2P_p(p^{-t}).                           \tag{19}
 \end{split}
```
For $`\Re t>1/2`$, the product for $`M_m`$ converges absolutely, also in the norm summing absolute values of Dirichlet coefficients weighted by $`g^{-\Re t}`$. Indeed its good constant factors are $`1+O(p^{-3/2})`$, and the coefficients of $`p^{-t}`$ are $`O(p^{-1/2})`$. The finitely many other polynomials have bounded coefficients uniformly by (12). This proves (19) initially for $`\Re t>1`$ by absolute convergence. Write $`\zeta(2t)M_m(t)=\sum_j b_j j^{-t}`$. The ordinary sum is then $`u(m)\sum_{j\le B} b_j\lfloor B/j\rfloor`$. The coefficient norm on $`1/2+\epsilon`$ bounds both the floor error and the extension of the main term to the infinite sum by $`O_{E,\epsilon}(B^{1/2+\epsilon})`$, uniformly. By (13)
```math
\zeta(2) M_m(1)=
                 \zeta(2)\prod_p(1-p^{-2})^2=\zeta(2)^{-1}.
```
This proves the middle line of (2).

For the continued value form the local factors
```math
J_{p,m}(t)=
 \frac{(1-p^{-1})^2P_p(p^{-t})}
 {(1-p^{-1-t})(1-p^{-1-2t})L_p(E,1+t)^{-1}} .
```
At good primes, with $`x=p^{-t}`$, the constant numerator coefficient is $`1+O(p^{-3/2})`$, and the linear coefficient is $`-a_p(E)/p-1/p+O(p^{-3/2})`$. The denominator has the same terms to this precision and no surviving $`x^2/p`$ term. Expanding the remaining polynomial terms shows a summable difference $`O(p^{-3/2+5/20})`$ on $`\Re t\ge-1/20`$, for large primes. All denominators are nonzero there by the good and bad Euler parameters. Thus
```math
H_m(t)=u(m)\frac{\zeta(t)\zeta(2t)}
             {\zeta(1+t)\zeta(1+2t)L(E,1+t)}
                \prod_p J_{p,m}(t).
```
At zero, $`J_{p,m}(0)=c_p`$ by (4) and (13). The product of the two reciprocal zeta factors is $`2t^2+O(t^3)`$. This proves the last line of (2), using $`\zeta(0)^2=1/4`$. For a nonsplit line both formulas are immediate from the vanishing of (18)'s left side.

## 6. Counting the line directions

The divisor of any split line is $`P+Q+U`$, in divisor notation, with $`P+Q+U=O`$ in the elliptic group. Conversely every ordered pair gives exactly one such line, using the tangent when needed. The line occurs $`6u(m)`$ times. Its logarithmic coefficient height satisfies
```math
\log\|m\|=\tfrac12\left(H(P)+H(Q)+H(P+Q)\right)+O_E(1).          \tag{20}
```
Here is one justification of uniformity, including the diagonal. The map from $`E^2`$ to the complete linear system $`|3O|`$ sends a pair to the sum divisor just described, a morphism by the symmetric power description. Pull back the hyperplane of divisors containing $`O`$. Its pullback is the sum of $`P=O,\ Q=O,\ P+Q=O`$, each with multiplicity one as seen at generic points by a local parameter on the corresponding factor. This computes the line bundle also at the intersections. Height functoriality and additivity give (20) since the height for $`[O]`$ is $`H/2+O_E(1)`$. For primitive coefficients the ordinary projective height differs from the log Euclidean norm by a bounded amount.

In orthonormal real coordinates on the rank-two free space let $`v,w`$ represent $`P,Q`$. The quadratic form in (20) is $`|v|^2+v\cdot w+|w|^2`$, of determinant $`(3/4)^2`$. The four-dimensional sublevel set of parameter $`T`$ has volume $`2\pi^2 T^2/3`$. The product lattice has covolume $`R_E`$ with $`d_E^2`$ torsion choices. Covering by bounded fundamental cells costs $`O_E(T^{3/2})`$ boundary volume, including the bounded height errors. Therefore
```math
\sum_{\substack{m\ {\rm primitive}/\{\pm1\}\\\|m\|\le e^T}}
                 u(m)=\frac{\pi^2 d_E^2}{9R_E}T^2+O_E(T^{3/2}).
```
Only split lines contribute to the error in the middle line of (2), and each has $`u(m)\ge1/6`$. Combining the two estimates proves (3).

The two limits in (2) cannot simply be interchanged or equated. The last line is an exact per-line relation to the original analytic constant. Upon summing, that relation still includes the number of split lines. To identify the arithmetic leading term one needs an independent estimate for the specified linear combination of the nonzero and zero frequencies. In particular the support on split lines and the known content law by themselves do not establish that estimate.

## 7. Finite checks

The accompanying [`incidence-character-lines-check.py`](../checks/incidence-character-lines-check.py) uses ordinary integer and rational operations on $`Y^2=X(X-10)(X-17)`$. It checks 160 finite Fourier evaluations from the full three-variable residues at prime-power moduli up to 32 in the selected set, with powers of a prime in the frequency. It independently lifts the projective curve at $`2,3,5,7,11,17`$ through depths $`11,7,5,4,3,3`$, respectively. For the lines $`X=Z`$ and $`Y=0`$ it checks the valuation sum (11), including collisions, and tests initial coefficients of (12). For example the two values $`K_{2,0}`$ are $`3`$ and $`2`$, whereas both polynomial evaluations in (13) agree. These finite checks do not test the asymptotic comparison with $`s_E`$.
