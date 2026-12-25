# Interpolating the origin of a quadratic pencil while preserving its primitive data

Use the determinant Fourier transform of [`pencil-reflection.md`](pencil-reflection.md) and the continuation method of [`pencil-continuation.md`](pencil-continuation.md). The pencil is $`|2[O]|`$ on an elliptic curve $`E/\mathbb Q`$ with a global minimal Weierstrass model. Write $`H`$ for the full canonical abscissa height. Let $`S`$ be a finite set of primes containing two, all bad primes and all primes through 13. Enlargements of $`S`$ are allowed. A superscript $`S`$ on Euler products omits those primes.

We give a family of Fourier-invariant coefficient tables. All members have **identical primitive coefficients**, including at higher prime powers. The origin series can be $`1/L^S(E,2s-1)`$, or identically one, or a product for a different elliptic curve. At the same value of the parameter, the reflected split residue divided by the origin is exactly a universal scalar times the Mordell–Weil theta series, after a fixed choice of test. This holds at all positive scales as an identity of separately continued polar coefficients. It does not use an elliptic leading formula or RH.

The freedom here exceeds a scalar multiplication of the entire two-variable series. It shows a limitation of using just Fourier symmetry, primitive coefficients and the two normalized residues to identify the elliptic normalization. We explain also which further symmetry the tables need not preserve.

## 1. The tables

For a vector $`v=(A,B)`$ let
```math
F(v)=(a_1 A+a_3 B)^2 B^2+
                4 B(A^3+a_2 A^2B+a_4 AB^2+a_6 B^3)
```
be the discriminant quartic. Its integral projective directions give the abscissas of the degree-two pencil, and its reduction has simple roots at $`p\notin S`$. Write $`a_p=p+1-\#E(\mathbb F_p)`$. Partition $`\mathbb P^1(\mathbb F_p)`$ by $`\chi(v)=(F(v)/p)`$ into the three sets of sizes $`n_+,n_0,n_-`$ for $`1,0,-1`$. Then $`n_+-n_-=-a_p`$ by counting points. Both $`n_+`$ and $`n_-`$ are $`\gg p`$ by Hasse and $`n_0\le4`$, with the stated exclusions. Define on nonzero vectors modulo $`p`$
```math
f_p(v)=\chi(v)+\frac{a_p}{n_-}\mathbf1_{\chi(v)=-1},
   \qquad
    g_p(v)=1-\frac{p+1}{n_-}\mathbf1_{\chi(v)=-1},
```
and set $`f_p(0)=g_p(0)=0`$. Each has projective sum zero. On a branch direction $`f_p=0,\ g_p=1`$.

At each $`p\notin S`$ choose a polynomial
```math
J_p(z)=\sum_{j=0}^{d} c_{p,j} z^j,\qquad
       c_{p,0}=1,\qquad |c_{p,j}|\le C p^{j/2}                     \tag{1}
```
for some fixed $`d,C`$, setting coefficients beyond $`d`$ to zero. Define $`\beta_{p,j}=\sum_{i=0}^j(-1)^{j-i} c_{p,i}`$. Take $`b_1=1`$ and $`b_p=f_p`$. At every depth $`k\ge2`$ on primitive vectors modulo $`p^k`$ use
```math
b_{p^k}(v)=R_k(v)-R_{k-1}(v),\quad
       R_k(v)=\#\{y\bmod p^k:y^2\equiv F(v)\bmod p^k\}.
```
On imprimitive vectors $`v\equiv0\bmod p`$ put
```math
\boxed{\begin{aligned}
   b_{p^{2j}}(v)&=p^j c_{p,j}\mathbf1_{p^j\mid v},\\
   b_{p^{2j+1}}(v)&=p^j\beta_{p,j}\mathbf1_{p^j\mid v}\,g_p(v/p^j),
                         \qquad j\ge1 .
 \end{aligned}}                                                     \tag{2}
```
Here a function at $`v/p^j`$ with zero indicator is understood as zero. Use multiplicativity for integers $`q`$ prime to $`S`$.

For $`e(z)=\exp(2\pi i z)`$ these tables satisfy
```math
q^{-1}\sum_{v\bmod q} b_q(v)e(\det(v,y)/q)=b_q(y).         \tag{3}
```
For $`q=p`$ this follows by summing on each line. At a nonzero $`y`$ the unnormalized sum for a function of projective sum zero and value zero at the origin is $`p`$ times its value on the line of $`y`$. At zero it vanishes. This proves the assertion for $`f_p,g_p`$. For the primitive term at depth $`k\ge2`$, the sum of the weight over the $`p`$ lifts of each projective direction from depth $`k-1`$ is zero. This is simple lifting for a unit quartic value. On a branch disk the derivative is a unit in the local chart, so each old root has $`p`$ lifts distributed among the $`p`$ quartic lifts, counted once each in the sum. The sum of characters over unit multiples of a direction is
```math
p^k\mathbf1_{p^k\mid\det(v,y)}
                    -p^{k-1}\mathbf1_{p^{k-1}\mid\det(v,y)}.
```
The second term cancels and the first reproduces precisely the primitive term, with zero at imprimitive $`y`$.

At level $`2j`$ the subgroup of vectors divisible by $`p^j`$ is its own annihilator. At level $`2j+1`$, the normalized transform of $`\mathbf1_{p^j\mid v}g_p(v/p^j)`$ is the same function. In fact summing the lifts of $`v/p^j\bmod p`$ gives zero unless $`p^j\mid y`$, then reduces to the normalized transform at $`p`$. This verifies (2) under the transform. All functions are scalar-unit invariant, so the Chinese remainder theorem proves (3).

## 2. The origin and the split coefficient

Put $`U=\mathbb Z[1/p:p\in S]`$. For $`v\in U^2`$ use reduction at $`q`$ prime to $`S`$ to define
```math
B_v(s)=\sum_{(q,S)=1}b_q(v)q^{-s},\qquad
             C_J(u)=B_0(1+u).
```
Then
```math
\boxed{\displaystyle C_J(u)=
                         \prod_{p\notin S}J_p(p^{-1-2u}).}         \tag{4}
```
Indeed at zero only the even imprimitive terms survive. This product converges absolutely for $`\Re u>1/4`$. In particular one may use
```math
J_p(z)=1-a_p z+pz^2,\qquad
                      C_J(u)=1/L^S(E,1+2u).
```
Using $`J_p=1`$ gives $`C_J=1`$. The elliptic choice can also use the traces of another elliptic curve with bad primes in $`S`$, leaving all the $`f_p,g_p,R_k`$ tied to the original curve.

For nonzero $`v`$ write $`v=h v_0\prod_{p\in S}p^{e_p}`$ with $`v_0`$ a primitive integral vector, $`h>0`$ prime to $`S`$ and $`e_p`$ integers. For the moment $`e_p`$ here denotes a valuation. Define $`\kappa(v_0)=1`$ for a nonzero square quartic value, $`1/2`$ for a zero and zero otherwise. Put
```math
B_*=\frac{\operatorname{Res}_{s=1}\zeta^S(s)}{\zeta^S(2)},\qquad
                   r_J(v)=\operatorname{Res}_{s=1}B_v(s).
```
We claim
```math
\begin{split}
      r_J(v)&=B_*\,\kappa(v_0)\prod_{p^j\parallel h}r_{p,j},\\
 \sum_{j\ge0} r_{p,j}x^j&=
                   \frac{J_p(x/p)}{(1-x)(1+x/p)} ,
                      \qquad r_{p,0}=1.                           \tag{5}
 \end{split}
```

First consider a primitive local vector. With $`z=p^{-s}`$ the original primitive series using $`\chi`$ at depth one is
```math
\Phi_p(v_0,s)=(1-z^2)\left(
           \sum_{i=0}^{k-1}(pz^2)^i+
                    \frac{(pz^2)^k}{1-\chi_D(p)z}\right),
```
where $`k=\lfloor v_p(F(v_0))/2\rfloor`$ and $`D`$ is the fundamental discriminant of the nonzero quartic value's squareclass, allowing $`D=1`$. For a zero value the series is $`(1-z^2)/(1-pz^2)`$. These follow by counting quadratic roots as in §2 of the continuation note. The change to $`f_p`$ only affects unramified nonsplit directions modulo $`p`$. There it replaces $`1-z`$ by $`1-z+(a_p/n_-)z`$. Its multiplicative correction is $`1+O(p^{-1/2-\Re s})`$ uniformly on closed substrips of $`\Re s>1/2`$, giving an absolutely convergent product. Before the finite imprimitive changes, $`B_v(s)`$ for nonzero quartic values therefore has the factor $`L^S(s,\chi_D)/\zeta^S(2s)`$ with the usual finite order corrections and this extra holomorphic product. For zero values use $`\zeta^S(2s-1)/\zeta^S(2s)`$ instead. The imprimitive changes involve only the finitely many primes dividing $`h`$. Their omission from the old products can always be made first, without dividing by a possible zero of a finite correction polynomial. Thus there is no residue at one in the nonsplit case.

In both split cases, including a branch, the original local series at $`s=1`$ is $`1+1/p`$. In the nonzero case this follows by summing the finite geometric series for $`\chi_D(p)=1`$, also when the quartic is divisible by $`p^2`$. The change to $`f_p`$ has no effect. At $`p^j\parallel h,\ j\ge1`$, (2) instead gives at one
```math
\sum_{i=0}^j c_{p,i}p^{-i}
                                      +p^{-j-1}\beta_{p,j},
```
since $`g_p(v_0)=1`$. For $`j=0`$ this expression is likewise $`1+1/p`$. Its generating series is exactly
```math
\frac{J_p(x/p)}{1-x}
                    +\frac1p\frac{J_p(x/p)}{1+x/p}
           =\left(1+\frac1p\right)\frac{J_p(x/p)}{(1-x)(1+x/p)} .
```
The residue for a zero quartic value has the extra factor $`1/2`$ from $`2s-1`$, proving (5). In particular
```math
\boxed{\displaystyle
 G_J(u):=\sum_{(h,S)=1}\frac{\prod_{p^j\parallel h}r_{p,j}}{h^{2u}}
         =C_J(u)\frac{\zeta^S(2u)\zeta^S(2+4u)}{\zeta^S(1+2u)}.}  \tag{6}
```
The initial domain is $`\Re u>1/2`$, by the uniform bounds in (1) and (5). The factor on the right is meromorphic wherever $`C_J`$ has a meromorphic continuation. There is no residual Euler product in (6).

## 3. The joint series on its initial and continued domains

For clarity we verify that these genuinely are the origin and ray coefficients of a single Poisson formula. Let $`T=T_\infty\prod_{p\in S}T_p`$ be a Schwartz test on the indicated two-dimensional vector spaces, real-place even and finite-place scalar-unit invariant. Use the determinant transform with the standard global additive character and self-dual measures. Write
```math
\begin{split}
      \theta_{T,q}(t)&=\sum_{v\in U^2}b_q(v)
                           T_\infty(\sqrt t\,v)\prod_{p\in S}T_p(v),\\
      M_T(v,w)&=\int_0^\infty T_\infty(\sqrt t\,v)t^w\,\frac{dt}t
                                  \prod_{p\in S}T_p(v),\\
      2\mathcal Z_{T,J}(w,s)&=
              \sum_{(q,S)=1} q^{-s}
                 \int_0^\infty\big(\theta_{T,q}(t)-b_q(0)T(0)\big)
                                                  t^w\,\frac{dt}t .
 \end{split}
```
Initially take $`\Re w>1,\ \Re s`$ sufficiently large. The bound now is
$`\|b_q\|_\infty\ll_\epsilon q^{3/4+\epsilon}`$, by (1)–(2), the uniform boundedness of $`f_p,g_p`$, the elementary quadratic root bound and multiplicativity. Formula (3) and lattice Poisson summation give
```math
\theta_{T,q}(t)=(qt)^{-1}\theta_{\widehat T,q}(1/(q^2t)).
```
As in §2 of the reflection note, split each integral at $`1/q`$, substitute this identity below the split and continue the individual integrals in $`w`$. The elementary polar term for each $`q`$ is
$`b_q(0)q^{-w}(\widehat T(0)/(w-1)-T(0)/w)`$. The remaining two integrals above the split are entire, with weights $`1,q^{1-2w}`$ and Mellin arguments $`w,1-w`$, and with the corresponding origins subtracted. The coefficient bound gives normal convergence on bounded real $`w`$-strips for sufficiently large $`\Re s`$, away from the poles.

Set $`u=w+s-1,\ s'=s+2w-1`$, and define
```math
\begin{split}
   P_{T,J}(u)&=\sum_{v\in U^2\setminus\{0\}}r_J(v)M_T(v,u),\\
   I_{T,J}(u,s;\eta)&=
       \frac1{2\pi i}\int_{\Re z=\eta}
               \frac{\sum_{v\ne0} B_v(z) M_T(v,1+u-z)}{s-z}\,dz .
 \end{split}
```
For $`\Re u>3/4,\ \Re s,\Re s'>1/2`$, take
$`1/2<\eta<\min(3/4,\Re s,\Re s',\Re u-1/4)`$. Then
```math
\begin{split}
  2\mathcal Z_{T,J}(w,s)={}& C_J(u)
              \left(\frac{\widehat T(0)}{w-1}-\frac{T(0)}w\right)
           +\frac{P_{T,J}(u)}{s-1}+\frac{P_{\widehat T,J}(u)}{s'-1}\\
        &+I_{T,J}(u,s;\eta)+I_{\widehat T,J}(u,s';\eta).           \tag{7}
 \end{split}
```
In particular the reflection interchanges $`T,w,s`$ with $`\widehat T,1-w,s'`$. The two ray coefficients converge absolutely in this region by (5), lattice sparsity of split directions and Mellin decay.

Here are the estimates to adapt §§3–4 of the continuation note. On $`\Re z=\eta`$ the absolute correction from primitive $`f_p`$ is bounded by a constant depending on $`\eta,S`$. In the factor at $`p^j\parallel h`$, the even terms are bounded by
```math
\sum_{i=0}^j |c_{p,i}| p^{i(1-2\eta)}
                                                \ll_{C,d} p^{j/2},
```
and the odd term has the same bound by (1). To insert these factors into the original expression using the primitive quadratic $`L`$-function, omit those primes first, retaining only the bounded inverse factors of $`(1-p^{-2z})/(1-\chi_D(p)p^{-z})`$. For zero quartic values omit the factors of $`(1-p^{-2z})/(1-p^{1-2z})`$ in the same way. At the other primes the finite order corrections cost $`O_{\eta,\epsilon}((1+\|v_0\|)^\epsilon)`$ by the geometric sums in §2 and the divisor bound. Hence the total imprimitive cost is $`O_{\epsilon,\eta}(h^{1/2+\epsilon})`$, in addition to the original primitive bounds.

More explicitly, the quadratic large sieve argument in §3 of [`pencil-continuation.md`](pencil-continuation.md) gives for primitive vectors of norm at most $`V`$ and nonzero nonsquare quartic values a sum of absolute Dirichlet $`L`$-values of size
$`O_{\epsilon,\eta}(V^{5/2+\epsilon}(1+|\Im z|)^A)`$. This uses the fourth moment over quadratic discriminants and the divisor bound for the multiplicities of each nonzero quartic value. The same bound covers square and branch directions by the ordinary zeta bounds and the count of rational points in logarithmic height balls. The new factors preserve this exponent. After clearing a fixed denominator at $`S`$, write the integral vector as $`g v_0`$, so $`h\le g`$. Apply the primitive estimate with $`V/g`$ and sum over $`g\ll_T V`$, at cost a convergent sum of $`g^{-2+\epsilon}`$. Since $`1+\Re u-\eta>5/4`$, the two integrated sums in (7) converge normally by the rapid Mellin bounds.

Initially Mellin inversion of the two incomplete integrals gives the two $`I`$'s on $`\Re z=2`$ for large $`\Re s`$ at fixed $`w`$, since $`2>1+3/4`$. The transform of the integral with lower limit $`1/x`$ and Mellin argument $`w`$, against $`x^{-\lambda}dx/x`$, is $`M_T(v,w+\lambda)/\lambda`$ for positive $`\Re\lambda,\Re(w+\lambda)`$. Take $`z=s-\lambda`$. Shift for each vector separately to $`\eta`$, crossing just $`z=1`$, and sum with the bounds above. This gives (7) in the initial region and then the indicated continuation by uniqueness. The estimates also allow holomorphic test families of fixed finite support and level with bounded Schwartz seminorms on compact parameter sets.

## 4. Exact normalization of the split residue

For the following test, write $`e_p(P)`$ for the finite duplication correction in §1 of [`incidence-character-mahler.md`](incidence-character-mahler.md), with $`e_p(O)=0`$. The section of the abscissa pencil corresponding to $`v=(A,B)`$ is $`Bx-A`$. Use the positive homogeneous archimedean size $`\mathcal M_*(v)`$ of (2)–(3) of that note in degree two. Its construction applies verbatim to the pencil since a real multiple-root divisor of degree two is supported on a real point. Equivalently restrict its ternary size to the line functions $`Bx-A`$, with the fixed extra zero at $`O`$ contributing no correction. For a primitive representative $`v_P`$ of the abscissa of any rational point,
```math
\log\mathcal M_*(v_P)=H(P)+\sum_{p\in S}e_p(P).  \tag{8}
```
In fact $`v_P`$ for affine $`P`$ has second coordinate up to sign the square of the reduced abscissa denominator parameter, and the two roots are $`P,-P`$. At $`O`$ the line function is constant of unit absolute value.

At each $`p\in S`$ the function $`e_p(P)`$ descends to a locally constant function on the image of $`E(\mathbb Q_p)`$ in $`\mathbb P^1(\mathbb Q_p)`$. It is even and locally constant on the compact group upstairs, hence continuous on the compact quotient with a finite range. Extend it to any locally constant function $`d_p`$ on the whole projective line by separating the disjoint compact level sets by finite-level residue classes. For $`\Re u>0`$ take
```math
T_{p,u}(v)=
 \begin{cases}
   0,&v\notin\mathbb Z_p^2,\\
   1,&v\in p\mathbb Z_p^2,\\
   \displaystyle\frac{\exp(2u d_p([v]))-p^{-2u}}{1-p^{-2u}},
                                       &v\in\mathbb Z_p^2\text{ primitive}.
 \end{cases}
```
This has a removable singularity at $`u=0`$. For primitive $`v_P`$,
```math
\sum_{j\in\mathbb Z}p^{-2ju}T_{p,u}(p^jv_P)
                             =\frac{\exp(2u e_p(P))}{1-p^{-2u}} . \tag{9}
```
Choose a smooth nonnegative compactly supported profile $`f`$ equal to one near zero on $`[0,\infty)`$, with $`f^*(s)=\int_0^\infty f(x)x^s\,dx/x`$. Put $`T_\infty(v)=f(\mathcal M_*(v))`$ and $`T_\infty(0)=1`$. This is smooth and compactly supported. Let $`T_u`$ denote the full product test. Its value at zero is one.

Write
```math
\Theta_E(u)=\sum_{P\in E(\mathbb Q)} e^{-2uH(P)},\qquad
   W_S(u)=2 B_* f^*(2u)
                    \frac{\zeta(2u)\zeta^S(2+4u)}{\zeta^S(1+2u)} .
```
Then
```math
\boxed{\displaystyle
                    P_{T_u,J}(u)= C_J(u) W_S(u)\Theta_E(u).}       \tag{10}
```
The same expression gives the reflected coefficient for input $`\widehat T_u`$ in (7). Indeed the real transform along the ray is $`2 f^*(2u)\mathcal M_*(v_P)^{-2u}`$. Separate the integer content prime to $`S`$ by (6) and insert (9) to cancel the bad-place terms in (8). The geometric denominators restore $`\zeta(2u)`$ from $`\zeta^S(2u)`$. Finally the sum over the two signs of the vector with factor $`\kappa`$ counts exactly the rational points in the fiber, also at branches. This proves (10) initially by absolute convergence for $`\Re u>1/2`$, and then for the separate coefficients by meromorphic continuation in $`\Re u>0`$ wherever (4) continues. In particular it applies for the trivial and elliptic choices of (1).

The scalar $`W_S(u)`$ tends to $`-1`$ at zero, by $`2 f^*(2u)\sim1/u`$, $`\zeta(0)=-1/2`$ and the definition of $`B_*`$. It has a pole at $`u=1/2`$, so (10) is interpreted meromorphically there. If the rank is $`r`$, the rational torsion order is $`d_E`$ and the regulator in $`H`$ is $`R_E`$, then for positive $`u\to0`$
```math
\Theta_E(u)=
        \frac{d_E}{\sqrt{R_E}}\left(\frac\pi{2u}\right)^{r/2}
          \left(1+O_E(e^{-\delta_E/u})\right)
```
for some $`\delta_E>0`$, by lattice Poisson summation. In rank two, the right-angle rotation identifying the dual lattice with the original lattice scaled by $`1/\sqrt{R_E}`$ gives exactly
```math
\Theta_E(u)=\frac{\pi}{2u\sqrt{R_E}}\,
                         \Theta_E\left(\frac{\pi^2}{4R_Eu}\right).
```
Thus the power and all the smaller terms in the normalized residue are fixed across the entire family (1). The quotient in (10) is formed meromorphically before specializing at a pole or zero of a common scalar.

## 5. What changes away from the pole

This interpolation generally changes the full series by more than a common scalar. For primitive $`v_0`$, write $`\Phi'_p(v_0,s)`$ for its primitive local series, including the correction at depth one. Set $`z=p^{-s}, x=p^{-2w}, y=pz^2`$, so $`yx=p^{-1-2u}`$. Summing the possible $`p`$-contents before taking the residue gives
```math
\begin{split}
  &\sum_{j\ge0} x^j\sum_{k\ge0} b_{p^k}(p^j v_0)z^k\\
  &\quad=J_p(yx)
          \left(\frac1{1-x}+\frac{zg_p(v_0)}{1+yx}\right)
                        +\Phi'_p(v_0,s)-1-zg_p(v_0).               \tag{11}
 \end{split}
```
Indeed the even part sums cumulative coefficients of $`J_p`$, and the odd part uses the generating series $`J_p(X)/(1+X)`$ of the $`\beta_{p,j}`$. The last summand corrects the primitive term. On a split direction, with $`k=v_p(F(v_0))/2`$ and $`k=\infty`$ at a branch, that summand is
```math
z(1+z)(pz-1)\sum_{i=0}^{k-1}(pz^2)^i.                   \tag{12}
```
It vanishes at $`s=1`$, with derivative
$`-p^{-1}(1+p^{-1})\log p\sum_{i<k}p^{-i}`$. For example on the rational branch $`v_0=(1,0)`$ it is nonzero at real $`s>1`$. Choosing $`J`$ different from one at just one good prime now changes this ray by more than the scalar $`C_J(u)`$, since the other local factors are nonzero for sufficiently large real $`s,w`$. This also distinguishes the joint series as a family of tests. In the absolute region one may take real angular cutoffs shrinking to this pair of opposite directions on a fixed annulus, with a radial profile of nonzero Mellin integral and finite tests the unit balls. Dominated convergence isolates the ray, including all its scalar multiples.

For the specific elliptic choice, more data than the Fourier and primitive conditions would be needed to distinguish the desired origin from the other examples. In particular changing $`f_p`$ from $`\chi`$ changes the local ratios under $`s\mapsto1-s`$ on nonsplit directions. We have not imposed a second functional equation on all these modifications.

## 6. Exact congruence projections in the split residue

There is an additional freedom with fixed origin, all primitive coefficients fixed, and a direct arithmetic use. For simplicity start with $`J_p=1`$ everywhere. At a good prime $`p\notin S`$ and $`\ell\ge1`$, change just depth $`2+2\ell`$ by adding
```math
\mathbf1_{p\mid v}\,U_{p,2\ell}(v/p),
 \quad
 U_{p,2\ell}(v_0)=
 \begin{cases}
     R_{2\ell}(v_0)-R_{2\ell-1}(v_0),&v_0\text{ primitive at }p,\\
     0,&\text{otherwise}.
 \end{cases}                                                       \tag{13}
```
This is Fourier invariant by (3) at depth $`2\ell`$ and the lifting argument used for (2). It vanishes at zero and has exact content $`p`$ at this prime. On a rational split direction $`v_P`$,
```math
U_{p,2\ell}(v_P)=(p-1)p^{\ell-1}
                         \mathbf1_{2P\equiv O\bmod p^\ell}.        \tag{14}
```
In fact when $`k\ge\ell`$, both root counts are those for a zero, and for $`k<\ell`$ the two counts are both $`2p^k`$. The condition $`k\ge\ell`$ is the indicated reduction condition. Around a finite two-torsion point the coordinate $`2y+a_1x+a_3`$ is a local parameter at the good odd prime, and the quartic at a primitive affine lift has valuation twice its valuation. Near $`O`$, the simple root of $`F`$ at infinity and the pole of $`x`$ of order two give the same statement. At a ramification point modulo $`p`$ the two-torsion point lifts uniquely by étaleness. Doubling in its local parameter has unit linear coefficient, proving the equivalence at every depth, including exact torsion.

To state the resulting projection, use a finite list of distinct such primes with one exponent $`\ell_p`$ each, and write $`q_0=\prod_p p^{\ell_p}`$. Let $`\nabla P_{T_u}`$ be the mixed difference of the ray coefficients with and without the individual changes (13), using a plus sign for the full subset. Put
```math
\begin{split}
   D_p(u)&=\frac{1+1/p}{(1-p^{-2u})(1+p^{-1-2u})},\\
   L_{p,\ell}(u)&=\frac{(p-1)p^{\ell-1}p^{-2-2\ell}p^{-2u}}{D_p(u)}.
 \end{split}
```
The denominator $`D_p(u)`$ is (11) at $`s=1,w=u`$ for a split direction in the initial family $`J_p=1`$. The numerator of $`L_{p,\ell}`$ is precisely the change there when the indicator in (14) is one. Thus from (10) by multiplication at the selected primes,
```math
\boxed{\displaystyle
  \frac{\nabla P_{T_u}}{W_S(u)\prod_{p\mid q_0}L_{p,\ell_p}(u)}
                         =\sum_{\substack{P\in E(\mathbb Q)\\
                                      2P\equiv O\bmod q_0}}
                                               e^{-2uH(P)}.}       \tag{15}
```
The finite changes preserve the analytic estimates, with constants depending on the list. Formula (15) first holds for $`\Re u>1/2`$ and continues the quotient to $`\Re u>0`$. Dividing the right side by $`\Theta_E(u)`$ and taking $`u\downarrow0`$ gives the reciprocal of the order of the image of $`2E(\mathbb Q)`$ modulo $`q_0`$. Indeed the subgroup in (15) has that finite index, and each coset has its uniform Gaussian share by Poisson summation on the free lattice with the torsion translates included.

More generally any locally constant function on the projective directions over $`\mathbb Q_p`$ can be inserted on the split directions by finitely many such changes and a scalar normalization. Decompose it into its projective mean and successive differences of the conditional means at each depth. Each difference is a primitive wave of zero mean on lifts at that depth, also at depth one using the projective mean. The scalar component on split directions is supplied by $`g_p`$. Lift each wave by one content step as in (13), compensating its fixed power of $`p^{-1}`$ at $`s=1`$. The common content factor is $`p^{-2u}`$. This proves the assertion by the same Fourier argument. The congruence projections use the observed image sizes in the rational group and impose no adelic independence assumption.

## 7. A stronger ambiguity preserving every split ray and arbitrary finite lists of endpoint derivatives

One might ask if fixing the full split residue, with no division by the origin, removes this ambiguity. It does not. We now construct a different modification preserving the split residue **before any normalization**, including after arbitrary tests. This works on top of the elliptic choice in (1) or on the original uncentered tables of §1 of [`pencil-reflection.md`](pencil-reflection.md). The latter choice leaves the original primitive quadratic ideal series intact.

Let $`K,L\ge1`$ be any two integers. At every sufficiently large prime outside $`S`$ define symmetric coefficients by
```math
D_p(X,Y)=(-1)^K p^{-K}XY
                  (1-pX)^K(1-pY)^K(1-X)^L(1-Y)^L
                              =\sum_{i,j\ge1} d_{p,i,j} X^i Y^j .
```
For a fixed real $`\lambda`$, replace the table at that prime by adding
```math
\boxed{\displaystyle
       \Delta b_{p^k}(v)=
          \lambda\sum_{i+j=k}p^i d_{p,i,j}\mathbf1_{p^i\mid v}.}  \tag{16}
```
Extend the resulting tables multiplicatively. No change is made at the other primes. Then the following hold.

* The Fourier identity (3) persists and all primitive coefficients are unchanged. Every local generating series changes by a function vanishing to order at least $`K`$ at $`s=1`$ and $`L`$ at $`s=0`$, including at the origin.
* Every individual nonzero global ray has the same residue at $`s=1`$, hence also the entire separately continued split coefficients in (7) are unchanged. The difference of the individual global series is $`O_v((s-1)^{K-1})`$ there. For the original uncentered tables it is also $`O_v(s^{L-1-|S|})`$ at zero. Thus any fixed finite number of terms of both Laurent expansions on **every nonzero ray** can be retained by increasing $`K,L`$.
* If $`C_{\rm old}(u)=B_0(1+u)`$ before (16) and $`C_{\rm new}(u)`$ is the new origin, their quotient extends holomorphically and without zeros in a neighborhood of zero, with
```math
\boxed{\displaystyle
     \lim_{u\downarrow0}\frac{C_{\rm new}(u)}{C_{\rm old}(u)}
      =\exp\!\left(\lambda\int_0^\infty
               e^{-(2+K)t}(1-e^{-t})^{K+L}\,\frac{dt}{t}\right).}   \tag{17}
```
In particular the order of the origin singularity is unchanged while its leading coefficient can be multiplied by any prescribed positive constant. For rational $`\lambda`$ the tables remain rational. The integral is strictly positive. For $`K=L=1`$ the multiplier is $`(16/15)^\lambda`$.

**Local and ray assertions.** At level $`p^{i+j}`$ the normalized transform of the indicator of divisibility by $`p^i`$ is $`p^{j-i}`$ times the indicator of divisibility by $`p^j`$, by summing on the subgroup. Symmetry of $`d_{p,i,j}`$ proves (3), and $`i\ge1`$ shows primitivity is unaffected. If $`v`$ has $`p`$-content exponent $`h`$, allowing $`h=\infty`$ at zero, the change of its local series at $`z=p^{-s}`$ is
```math
\lambda\sum_{i\le h}(pz)^i\sum_j d_{p,i,j} z^j.           \tag{18}
```
Every row polynomial in $`z`$ has the factor $`(1-pz)^K(1-z)^L`$, proving the two local vanishing orders.

For a nonzero global $`v`$ only finitely many local factors change. Near $`s=1`$ the remaining product has at worst a simple pole by §2 or §2 of the continuation note in the uncentered case, and hence the asserted individual bound follows. To check the second endpoint for the uncentered tables, use that note's expression as $`L^S(s,\chi_D)/\zeta^S(2s)`$ times the finite corrections, or $`\zeta^S(2s-1)/\zeta^S(2s)`$ in the zero quartic case. At primes dividing the content the original factor $`(1-z)(1+(1-a_p)z)`$ vanishes at $`s=0`$. After restoring the omitted primitive factor, the correction is this polynomial times $`(1-\chi_D(p)z)/(1-z^2)`$, or times $`(1-pz^2)/(1-z^2)`$ for a branch. Thus all these corrections are regular at zero and change by $`O_v(s^{L-1})`$. All other finite corrections are regular, and the common denominator $`\zeta^S(2s)`$ has a zero of order $`|S|`$. This proves the asserted bound. It makes no assertion of uniformity as $`v`$ varies.

The modification still allows the continuation argument of §3. To check size, in a term contributing to $`d_{p,i,j}`$ let $`a,b\le K`$ count the exponents selected from $`(1-pX)^K,(1-pY)^K`$, respectively. We have $`a\le i-1,\ b\le j-1`$. Its contribution to $`p^i d_{p,i,j}`$ is $`O_{K,L}(p^{i-K+a+b})=O_{K,L}(p^{i+j-1})`$. The largest $`i+j`$ is $`2(1+K+L)`$, so the resulting coefficient bound is $`O_\epsilon(q^{1-\delta+\epsilon})`$ for some fixed $`\delta>0`$. At $`\Re s\ge1/2`$ the bound in (18) is $`O_{K,L,\lambda}(p^h)`$ for finite $`h`$, since
```math
a+b\le K+(i+j-2)/2
```
by averaging $`a+b\le2K`$ and $`a+b\le i+j-2`$. Consequently in the imprimitive sum in §3 one may replace $`g^{1/2+\epsilon}`$ by $`g^{1+\epsilon}`$, still giving a convergent sum against $`g^{-5/2}`$ for small $`\epsilon`$. At $`\Re u>3/4`$ the origin change is absolutely summable by the formula below. Thus these are changes of admissible Fourier tables in the continued region of (7).

**The origin.** At $`s=1+u`$, the change at zero is exactly $`\lambda D_p(p^{-u},p^{-1-u})`$, namely
```math
\frac{\lambda}{p}p^{-(2+K)u}(1-p^{-u})^{K+L}
                           (1-p^{u-1})^K(1-p^{-1-u})^L .           \tag{19}
```
For the elliptic or original uncentered choice the old local value at $`1+u`$ is $`1+O(p^{-1/2+2\epsilon})`$ in a sufficiently small disk $`|u|\le\epsilon`$ by Hasse. For $`\Re u>0`$ near zero, the log of the local quotient is therefore
```math
\frac{\lambda}{p}
           \sum_{i=0}^{K+L}(-1)^i\binom{K+L}{i}p^{-(2+K+i)u}
                                         +O(p^{-1-\delta_1})
```
for some $`\delta_1>0`$. The remainder is holomorphic and summable on the entire small disk, upon shrinking it in terms of $`K,L`$, by (19), the estimate on the old value, and the log expansion. Start the modifications above a fixed sufficiently large prime so that the required branches of the logarithm are the ones near zero for the local logs. Every remainder vanishes at $`u=0`$.

To continue the first terms use
$`\sum_{p}p^{-1-z}=\log\zeta(1+z)+H_0(z)`$ on $`\Re z>0`$ near zero, with $`H_0`$ holomorphic across zero by summation of the higher prime powers. Omitting the finitely many unchanged primes adds another holomorphic term. The alternating binomial coefficients sum to zero. Thus the holomorphic terms contribute zero at $`u=0`$, and the $`-\log u`$ terms cancel. The remaining value of the log quotient is
```math
-\lambda\sum_{i=0}^{K+L}
                           (-1)^i\binom{K+L}{i}\log(2+K+i).
```
Writing differences of logarithms by the integral of differences of exponentials proves (17). This proves the claim for the continued quotient. No interchange of the endpoint limit with the full prime sum was made.

One can also preserve all coefficients through any fixed finite prime-power depth. Replace $`XY`$ in $`D_p`$ by $`p^{b-1}(XY)^b`$, $`b\ge1`$. This delays the first change until depth $`2b`$. In (19) and (17) replace $`2+K`$ by $`2b+K`$. The same size estimates hold, since $`a\le i-b,\ b'\le j-b`$ for the two selected exponents $`a,b'`$ and the extra factor is $`p^{b-1}`$. The integral is still strictly positive.

The modification cannot preserve a separate prescription fixing the entire origin Euler product as a function of $`s`$. Nor have we required an independent global comparison of the nonpolar part of (7). The result identifies exactly why even retaining finite endpoint data on every individual ray and the full split residue cannot replace such a comparison.

The companion [`incidence-character-pencil-exact-check.py`](../checks/incidence-character-pencil-exact-check.py) tests the local formulas on $`y^2=x(x-10)(x-17)`$. It checks 87 Fourier target vectors using the full projective direction sums through depth four at 11 and depth three at 19, including the projection (13) at depth four. The local formulas at 11 are defined since both sign sets are nonempty, even though this prime is omitted from the global product. It also checks 624 content coefficients in (5), 4,680 derivative conditions for (16) including delayed depths, and four exact binomial multipliers. These are finite arithmetic checks and do not certify analytic continuation or a leading formula.
