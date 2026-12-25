# Finite pencil shapes and the entire smoothed polynomial in rank two

The prime factor statistic of [`incidence-character-high-factors.md`](incidence-character-high-factors.md), called the factor note, admits a test for which **all three coefficients** in rank two are explicit with a remainder decreasing faster than any power of the logarithmic scale. The only new constants are finite congruence averages, two moments of a one-dimensional test and regularized sums on finitely many fixed plane lattices. In particular, no rate of real equidistribution of rational points is needed. The analytic assumption for the prime factor statistic is Dedekind RH in degrees at most three, as in the factor note. The geometric statements and smoothed analysis of its function $`G`$ are unconditional.

The main ingredient is an archimedean size of a section given by a logarithmic integral, with a smooth correction at multiple zeros. In a pencil of degree $`m`$ sections with contact of order $`m-2`$ at a rational point $`P`$, the integral lattice and this size, rescaled by a quadratic function of $`P`$, have only finitely many shapes. We prove this for every $`m\ge3`$ in §3. The factor statistic uses $`m=3`$. We do not assume any elliptic leading formula.

## 1. Heights and an integral on the complex curve

Use a global minimal Weierstrass equation of $`E/\mathbb Q`$, origin $`O`$, invariant differential $`dz=dx/(2y+a_1x+a_3)`$, and the canonical logarithmic $`x`$-height $`H`$, twice the convention with a factor $`1/2`$. We assume positive rational rank. Choose
```math
E(\mathbb C)=\mathbb C/(\omega_1\mathbb Z+\omega_2\mathbb Z),
 \qquad \omega_1>0,\quad b=\Im\omega_2>0.
```
Complex conjugation acts by $`z\mapsto\bar z`$. In particular the imaginary coordinate of any real point belongs to $`(b/2)\mathbb Z`$. Write $`\mu`$ for Haar probability. Use the real even Green function $`g`$ with
```math
\Delta g=2\pi/(\omega_1 b)\ \text{away from }O,\qquad
                         g(z)+\log|z|\to0\quad(z\to0),
```
where $`\Delta=\partial_x^2+\partial_y^2`$ in flat complex coordinates. One construction starts from a smooth cutoff of $`-\log|z|`$ and solves the remaining smooth mean-zero Poisson equation by Fourier series, fixing the additive constant as indicated. Uniqueness gives the evenness and invariance under conjugation.

Here are details of the height normalization. Write $`\phi_2,\psi_2^2`$ for the homogeneous degree-four forms defining duplication on the $`x`$-line, with $`\psi_2=2y+a_1x+a_3`$ on the affine curve and $`\phi_2`$ monic. At a finite prime $`p`$, evaluate on a primitive $`\mathbb Z_p`$-representative of the $`x`$-coordinate and put
```math
d_p(P)=\min(v_p(\phi_2),v_p(\psi_2^2))\log p,\qquad
 e_p(P)=\sum_{j\ge0}4^{-j-1}d_p(2^jP).
```
These are zero at $`O`$ and everywhere at good primes. The forms have no common projective zero in characteristic zero. Consequently $`d_p`$ is locally constant on the compact group $`E(\mathbb Q_p)`$, hence factors through a finite group quotient. Indeed one may refine a finite cover by open cosets to cosets of a single open subgroup. The same quotient suffices for $`e_p`$ by the group law. For an affine rational point with $`x=a/B^2`$ in lowest terms, $`B>0`$, we have
```math
\frac12 H(P)=\log B+g(P)-\frac12\sum_{p\ {\rm bad}}e_p(P).
                                                                    \tag{1}
```

To see this, use the corresponding real correction
$`d_\infty=4\log\max(1,|x|)-\log\max(|\phi_2(x,1)|,|\psi_2|^2)`$, extended continuously at $`O`$. It is enough that
```math
2g(P)=\log\max(1,|x(P)|)
                            -\sum_{j\ge0}4^{-j-1}d_\infty(2^jP),
```
by telescoping $`4h_x(P)-h_x(2P)=d_\infty(P)+\sum_p d_p(P)`$ for the ordinary projective height. Both sides $`h`$ satisfy $`4h(P)-h(2P)=2\log|\psi_2(P)|`$ away from $`E[2]`$. For $`g`$, compare the singularities of $`4g(P)-g(2P)`$ with the divisor of $`\psi_2`$, then use harmonicity of the difference and $`|\psi_2|\sim 2/|z|^3`$ at $`O`$. The difference of the two proposed $`h`$'s extends continuously at $`O`$ by the expansions there and $`d_\infty(O)=0`$. The homogeneous recurrence therefore holds for the difference everywhere and forces it to vanish by boundedness.

For $`m\ge3`$ take $`L=(m-1)[O]+[T]`$ with $`T\in E(\mathbb Q)`$. Any rational line bundle of degree $`m`$ on an elliptic curve is of this form up to rational isomorphism by the identification of $`{\rm Pic}^0`$ with $`E`$. Regard a nonzero real section $`s`$ as a rational function with
```math
{\rm div}(s)=\sum_{i=1}^m[D_i]-L,\qquad \sum_iD_i=T .
```
The $`D_i`$ include multiplicities. Write $`\sum_L`$ for summation with multiplicity over $`L`$. Define the positive homogeneous size
```math
\log\mathcal M(s)=\int_{E(\mathbb C)}
                                                   \log|s|\,d\mu .
```
The logarithmic singularities are integrable. By the divisor and the mean, for $`X`$ outside these supports
```math
\log\mathcal M(s)=\log|s(X)|+\sum_i g(X-D_i)
                                               -\sum_L g(X-D).     \tag{2}
```
Indeed the right hand side is harmonic after removal of the singularities, and the Green terms cancel on averaging.

Choose a smooth even real function $`\beta`$ of period $`b/2`$ agreeing with $`\pi y^2/(\omega_1 b)`$ for $`|y|`$ sufficiently small. Use
```math
\log\mathcal M_*(s)
                        =\log\mathcal M(s)-\sum_i\beta(\Im z(D_i)).
                                                                    \tag{3}
```
It agrees with $`\mathcal M`$ for real split sections, and scales by $`|a|`$ under $`s\mapsto as`$. It is smooth near every real section whose repeated roots are real. To verify this, take a fixed real $`X`$ outside the supports in (2). For a cluster at a repeated real root, the function
$`g(X-D)-\beta(\Im z(D))`$ is harmonic in $`D`$ on a sufficiently small disk about that root, since the subtracted term removes the constant Laplacian. Its sum over the cluster is smooth even at collisions. In fact it is the real part of the sum of a holomorphic function over the cluster, given by integrating that function against the logarithmic derivative of a local section around the disk boundary, divided by $`2\pi i`$. Simple roots are smooth locally by the implicit function theorem. This proves the assertion. In degree three this covers all real sections, since a nonreal repeated root would also have a repeated conjugate. In higher degree it covers every real section with at least $`m-2`$ marked copies of one real point, because the remaining pair has degree two. On a neighborhood of this compact projective set the size can be kept unchanged and extended smoothly and positively to the rest of projective space by a cutoff applied to the log of its ratio to any Euclidean norm. We use no assertion of global smoothness for the unmodified (3) in higher degree.

## 2. The exact correction for primitive split sections

Fix a full integral lattice $`\mathcal L\subset H^0(E,\mathcal O(L))`$ in the rational section space. For a primitive section with ordered rational zeros $`D_i`$, there is a function $`e`$ on those tuples, depending only on each point modulo $`N E(\mathbb Q)`$ for one fixed $`N\ge1`$, such that
```math
\log\mathcal M_*(s)=
             \tfrac12\left(\sum_i H(D_i)-H(T)\right)+e(D_1,\ldots,D_m).
                                                                    \tag{4}
```
The function is symmetric. In the ternary cubic case with $`L=3[O]`$, $`\mathcal L=\mathbb Z x+\mathbb Z y+\mathbb Z`$, it is explicitly
```math
e=\tfrac12\sum_{p\ {\rm bad}}\sum_i e_p(D_i).
                                                                    \tag{5}
```

We first prove (5). Write $`s=m_xx+m_yy+m_z`$ for a primitive integral line. For $`m_y\ne0`$ none of the $`D_i`$ is $`O`$, and sending $`X`$ to $`O`$ in (2) gives $`\log\mathcal M(s)=\log|m_y|+\sum_i g(D_i)`$. If $`B_i`$ are the denominators in (1), then $`|m_y|=\prod_i B_i`$. Indeed use the primitive factorization in §5 of [`incidence-character-single-prime.md`](incidence-character-single-prime.md) on the vector $`v=(m_y,-m_x,0)`$. For the primitive point vector $`U_i=(a_iB_i,c_i,B_i^3)`$, $`v\times U_i=-B_i^3(m_x,m_y,m_z)`$. Thus $`|F(v)|=|m_y|^3=\prod_i B_i^3`$. If $`m_y=0,\ m_x\ne0`$ the zeros are $`O,D,-D`$ and $`|m_x|=B(D)^2`$, with leading pole of order two in (2). Finally the primitive constant section has size one and zeros $`3[O]`$. Formula (1) now proves (5) in every case.

For the general assertion choose a finite set $`S`$ containing the bad primes such that at every $`p\notin S`$ the given lattice localized at $`p`$ is the full section lattice for $`\mathcal O(L)`$ on the good smooth proper model, using the closures of $`O,T`$. Such $`S`$ exists by extending the fixed basis over an open part of $`{\rm Spec}\,\mathbb Z`$ and clearing the finitely many indices, or by coherence of the direct image of the line bundle there. Put
```math
g_p(Y)=\frac12\log\max(1,|x(Y)|_p)-\frac12 e_p(Y)
                                               \qquad(Y\ne O).
```
For rational $`X`$ avoiding all $`D_i`$ and the support of $`L`$, insert (1) into (2) and apply the product formula. The sum of the height differences
$`\sum_i H(X-D_i)-\sum_L H(X-D)`$ is $`\sum_i H(D_i)-H(T)`$ by the quadratic law and $`\sum_i D_i=T`$. The remaining term in (4) is the sum over finite primes of
```math
-\log|s(X)|_p-\sum_i g_p(X-D_i)+\sum_L g_p(X-D).         \tag{6}
```
Outside $`S`$ this is zero. In fact the rational function $`s`$ has the indicated horizontal divisor on the good model with zero vertical part, since it is primitive in the full section lattice and the special fiber is irreducible. Pulling the divisor back along $`X`$ computes $`v_p(s(X))`$ as the difference of the intersection multiplicities. The multiplicity for a point $`D`$ is $`\log\max(1,|x(X-D)|_p)/(2\log p)`$ by translation on the smooth group and the order-two pole of $`x`$ at the origin.

On the compact closure of the admissible rational tuples in $`\prod_{p\in S} E(\mathbb Q_p)^m`$, fix locally one rational $`X`$ avoiding all the indicated points at every $`p\in S`$. This is possible by positive rank and the finite number of exclusions at any given tuple. At each such prime the projective section varies continuously with the tuple, including collisions, by the identification of the complete linear system with the corresponding fiber of the sum map on the symmetric power. Equivalently the unique section up to scale is obtained by imposing vanishing on the length $`m`$ divisor, a linear kernel of constant dimension one. A primitive local lift in the given lattice can be chosen continuously in a projective coordinate chart, and any two primitive lifts differ by a unit. Hence (6) is locally constant. The sums over $`S`$ for different choices of $`X`$ agree on overlaps by (4) for rational tuples and density. They give a locally constant function on the compact closure, constant on classes of some common finite quotient of the ambient product. Taking $`N`$ divisible by its exponent proves (4). The case $`S=\varnothing`$ has zero correction.

## 3. Transport on the contact pencils

Put $`k=m-2`$. For $`P\in E(\mathbb Q)`$, let $`V_P`$ be the two-dimensional rational subspace of sections with at least $`k`$ zeros at $`P`$, and $`\Lambda_P=\mathcal L\cap V_P`$. Dimension two follows from Riemann–Roch for the residual bundle of degree two. Choose representatives $`P_0`$ of $`E(\mathbb Q)/2E(\mathbb Q)`$. Write $`P=P_0+2Q`$. Under translation of the residual pair the divisors correspond by
```math
k[P_0]+[R_1]+[R_2]\ \longmapsto\
                          k[P]+[R_1-kQ]+[R_2-kQ].                 \tag{7}
```
Indeed their sums are both $`T`$. This correspondence is projective linear on the pencils. On rational functions it lifts to
```math
(A_Qs)(X)=h_Q(X)s(X+kQ)
```
with a fixed rational function $`h_Q`$ independent of $`s`$. Its divisor must be
```math
k[P]-k[P_0-kQ] -L+\sum_L[D-kQ],
```
which has degree and group sum zero, so a function exists over $`\mathbb Q`$ by the degree-zero divisor criterion on $`E`$. Haar invariance and the periodicity of $`\beta`$ show
```math
\mathcal M_*(A_Qs)/\mathcal M_*(s)=\mathcal M(h_Q)       \tag{8}
```
for all nonzero real sections of the pencil, with the right hand side defined by the same logarithmic integral. The marked points have zero correction in (3), and $`kQ`$ is real.

For each $`P_0`$ choose one primitive $`s_0\in\Lambda_{P_0}`$ having rational residual pair $`R_1,R_2`$. Such a pair exists by choosing $`R_1`$ arbitrarily and $`R_2=T-kP_0-R_1`$. Fix the scalar of $`A_Q`$ up to sign by requiring $`A_Qs_0`$ primitive in $`\Lambda_P`$. There is a fixed $`N\ge1`$ and for each
$`\sigma=(P_0,Q\bmod N E(\mathbb Q))`$ a lattice $`\Gamma_\sigma`$ in $`V_{P_0}`$ and a real constant $`b_\sigma`$ such that
```math
\boxed{\begin{aligned}
                 A_Q^{-1}\Lambda_P&=\Gamma_\sigma,\\
                 \mathcal M_*(A_Qs)&=
             \exp\!\left(\frac{m(m-2)}4 H(P-T/m)+b_\sigma\right)
                                                     \mathcal M_*(s).
 \end{aligned}}                                                     \tag{9}
```
The height in the formula is the quadratic form on $`E(\mathbb Q)\otimes\mathbb R`$. The statement is independent of the sign of the chosen lift.

For the scale, apply (4) to the image of $`s_0`$ and use the parallelogram law for $`R_1-kQ,R_2-kQ`$, whose sum is $`T-kP`$. This gives
```math
\begin{split}
  b_\sigma={}&\tfrac14 H(R_1-R_2)-\tfrac{m-1}{2m}H(T)
                -\log\mathcal M_*(s_0)\\
             &+e(P,\ldots,P,R_1-kQ,R_2-kQ),
 \end{split}                                                       \tag{10}
```
with $`k`$ copies of $`P`$. Formula (8) gives the same scale for every section.

For the lattices, at every $`p\notin S`$ the local contact lattice consists of the global sections of the extended bundle $`\mathcal O(L-k[P])`$ on the good model. Indeed a section integral in $`\mathcal O(L)`$ with the required generic vanishing already vanishes along the horizontal divisor $`k[P]`$, as can be checked by the divisor inequality on a regular model. Translation by $`kQ`$ extends over the smooth proper group. The bundle isomorphism defined by $`h_Q`$ on the generic fiber extends up to a power of $`p`$, since its discrepancy divisor is vertical and the special fiber is irreducible. Hence the lattices agree under this map up to homothety, which is fixed up to a unit by primitivity of the reference sections. This proves $`A_Q^{-1}\Lambda_P=\Lambda_{P_0}`$ locally at every such prime.

At the finitely many remaining primes the projective map in (7) varies continuously with $`Q\in E(\mathbb Q_p)`$. For example use three distinct fixed split sections of the initial pencil, available by positive rank. Their image projective sections vary continuously by the same divisor description as in §2 and stay pairwise distinct. These determine the projective isomorphism in local linear frames and give continuous lifts locally, normalized by the primitive image of $`s_0`$. The pulled back lattice is locally constant. Explicitly in lattice coordinates a full rank matrix $`B`$ for a lift defines $`\{v\in\mathbb Q_p^2:Bv\in\mathbb Z_p^m\}`$. A sufficiently small perturbation is left multiplication by an element of $`{\rm GL}_m(\mathbb Z_p)`$, using a fixed left inverse $`C`$ of $`B`$ to write the perturbation as $`(I+\Delta C)B`$ where $`\Delta`$ is the matrix increment. This leaves the lattice unchanged. A change of normalized lift is a unit. Compactness and open subgroups now give finite congruence dependence at these primes, as in §2. A rational lattice is determined by all its localizations. Enlarging $`N`$ over the finitely many $`P_0`$'s and over (10) proves (9).

This argument also applies to a rationally soluble genus-one curve with a fixed rational degree $`m`$ system and integral section lattice, after a choice of rational origin and rational bundle isomorphism. It does not give rational marked points on insoluble coverings or a bound uniform in the covering or in $`m`$.

## 4. Application to the prime factor statistic

Return to the minimal plane cubic with $`L=3[O]`$, using (5). In the remainder let $`L`$ instead denote a **real averaging parameter** tending to infinity. Use $`B,B_0,D,G`$ as in §§1–2 of the factor note with the following change of test on the three-dimensional frequency space of lines,
```math
\Phi(n)=f(\mathcal M_*(n)),
                   \qquad \varphi=\mathcal F^{-1}\Phi .
```
Here $`f`$ is the compactly supported profile in §1 there, equal to one near zero, or the profile (12) there, which is flat to all orders relative to one at zero. In either case
$`f^*(1)=(f^*)'(1)=f^*(2)=0`$, where $`f^*(s)=\int_0^\infty f(x)x^s\,dx/x`$. Smoothness of the homogeneous size off zero and compactness of the unit sphere show $`\Phi`$ is even and Schwartz with $`\Phi(0)=1`$. For clarity the statistic is
```math
\begin{split}
 B(V,P)&=\sum_{v\in\mathbb Z^3,\ F(v)\ne0}\varphi(v/V)
             \log\frac{|F(v)|}{\gcd(|F(v)|,{\rm lcm}(1,\ldots,\lfloor P\rfloor))},\\
 B_0(V,P)&=V^3\left(3\log V+\int\varphi(x)\log|F(x)|\,dx
                      -\sum_{p^j\le P}\gamma_{p^j}\log p\right),\\
 \gamma_q&=q^{-3}\#\{v\bmod q:q\mid F(v)\}.
 \end{split}
```
Use the factor note's convention of one primitive representative $`a`$ up to sign for each rational line, with $`u(a)=1/\prod_i\mu_i!`$ from the multiplicities of the roots. In this notation
```math
\begin{split}
 D(M)&=\sum_{P\in E(\mathbb Q)}\sum_{n\in\Lambda_P\setminus\{0\}}\Phi(n/M)
              -\sum_{a\ {\rm split}}u(a)\sum_{j\ne0}\Phi(ja/M),\\
 G(t)&=\int_0^\infty e^{-y}D(e^{t+y})\,dy .
 \end{split}
```
Here the $`P`$'s in $`D`$ are points, and the second argument $`P`$ of $`B`$ is a prime power cutoff.

We record why (3) of the factor note continues to hold. Every plane and every line through the origin has zero integral of $`\Phi`$, by ordinary polar coordinates and the Mellin conditions at two and one. By Fourier inversion every line through the origin has zero integral of $`\varphi`$. These are the integral cancellations used in the Poisson estimates and the deletion of the rational cone. All Schwartz bounds and scaled derivative bounds used for (5)–(11) there hold unchanged. For its §5 one takes $`a=V\mathcal M_*(n)`$ in the Mellin estimate instead of $`V\|n\|`$, which is comparable with constants uniform in $`n`$.

For the cancellation $`\int_0^\infty D(M)\,dM/M^2=0`$ used there, consider
```math
Z_\sigma(s)=\sum_{n\in\Gamma_\sigma\setminus\{0\}}
                                             \mathcal M_*(n)^{-s}
                     \qquad(\Re s>2).
```
These are finitely many functions. To continue each near the real interval from zero to three, take any smooth nonnegative compactly supported profile $`f_0`$ equal to one near zero. The Mellin integral for $`f_0^*(s) Z_\sigma(s)`$ is that of the lattice sum of $`f_0(\mathcal M_*(n)/M)`$ over $`n\ne0`$, with measure $`M^{-s}dM/M`$. At $`M=0`$ this sum vanishes in a neighborhood, and at infinity it is $`c_\sigma M^2-1+O_J(M^{-J})`$ for all $`J`$, by plane Poisson summation. Thus the integral continues with only simple poles at two and zero. Division by $`f_0^*(s)`$, positive on the positive real axis with residue one at zero, gives continuation near the stated interval, with $`Z_\sigma(0)=-1`$ and no pole at one. By (9) the plane series for a point $`P`$ is $`e^{-s(3H(P)/4+b_\sigma)}Z_\sigma(s)`$. The scale factors are locally summable over the points for $`\Re s>0`$. The split line sum $`\sum_a u(a)\mathcal M_*(a)^{-s}`$ is likewise locally absolutely convergent there by (4). The Mellin identity for $`D`$ in the factor note therefore continues along the real axis to one, where the double zero of $`f^*`$ kills also the possible pole of $`2\zeta(s)`$ from the nonzero multiples of split lines. The direct integral is holomorphic for $`\Re s>0`$ by the polynomial log bound for $`D`$, also immediate from (9) and the kernels below. This proves the cancellation.

Consequently under the stated Dedekind RH input, $`P=V^{1+\delta}`$ with $`0<\delta<1/6`$, or $`0<\delta<1/5`$ with profile (12) there, one has for some $`\eta>0`$
```math
\frac P{V^3}(B(V,P)-B_0(V,P))
                         =G(\delta\log V)+O(V^{-\eta}).           \tag{11}
```
In particular this transfer retains the tangent and flex weights of the prime square and cube terms.

## 5. All coefficients in rank two

Write $`r=2`$, $`d_E=\#E(\mathbb Q)_{\rm tors}`$, $`R_E`$ for the regulator in $`H`$, and $`A=\pi^2 d_E^2/(9R_E)`$. Define
```math
\begin{split}
 W(x)&=-\sum_{j\ne0} f(|j|e^{-x}),\qquad
             \overline W(x)=\int_0^\infty e^{-y}W(x+y)\,dy,\\
 R_\sigma(x)&=\int_0^\infty e^{-y}
        \sum_{n\in\Gamma_\sigma\setminus\{0\}}
                 f(\mathcal M_*(n)e^{-x-y})\,dy,\\
 \kappa_j&=\int_{\mathbb R} x^j(\overline W(x)-\mathbf1_{x\ge0})\,dx
                                                      \qquad(j=0,1),\\
 \lambda_\sigma&=\int_{\mathbb R}(R_\sigma(x)+\mathbf1_{x\ge0})\,dx .
 \end{split}
```
Both differences inside the moments decay exponentially at either end. Indeed before the $`y`$-integrals, the line and plane sums tend rapidly in $`e^x`$ to $`1,-1`$ respectively as $`x\to+\infty`$ by Poisson summation and the zero integrals. They decrease rapidly in $`e^{-x}`$ at the opposite end by the direct sums. The $`y`$-integrals leave $`O(e^x)`$ at $`-\infty`$. These statements justify all polynomial moments. In the notation of the factor note $`\kappa_0=1+\kappa`$.

Write $`\overline e,\overline{e^2}`$ for the uniform means of (5) and its square over ordered rational pairs modulo $`N E(\mathbb Q)`$, with the third point the negative of their sum. Enlarge $`N`$ as necessary to handle (5) and (9). Write $`\overline{\lambda+b}`$ for the uniform mean of $`\lambda_\sigma+b_\sigma`$ over $`P_0`$ and $`Q\bmod N E(\mathbb Q)`$ in (9). Let $`\psi`$ be a smooth probability density compactly supported in $`(1,2)`$, with $`\psi_j=\int u^j\psi(u)\,du`$. Then, unconditionally for any fixed $`J>0`$,
```math
\boxed{\begin{aligned}
 \int \psi(u)G(Lu)\,du={}& A\psi_2 L^2
           +[2A(\kappa_0-\overline e)-4\sqrt A]\,\psi_1 L\\
   &+4\sqrt A\,\overline{\lambda+b}
         -2A\left(\kappa_1+\kappa_0\overline e
                                    -\tfrac12\overline{e^2}\right)
         +O_J(L^{-J}).
 \end{aligned}}                                                    \tag{12}
```
Under the hypotheses of (11) the same formula holds with $`G(Lu)`$ replaced by the normalized statistic on the left of (11), taking $`V=\exp(Lu/\delta)`$ and $`P=V^{1+\delta}`$. Constants may depend on the fixed curve, lattice, tests and $`\delta`$.

To prove (12), the point term of $`G(t)`$ is exactly the sum over $`P`$ of $`R_\sigma(t-3H(P)/4-b_\sigma)`$ by (9). It can be written as a sum over $`P_0,Q`$ divided by $`\#E(\mathbb Q)[2]`$, since this is the multiplicity of each $`P=P_0+2Q`$. The split line term is
```math
\tfrac16\sum_{P_1,P_2}
                    \overline W(t-H_*-e),\qquad
             H_*=\tfrac12(H(P_1)+H(P_2)+H(-P_1-P_2)),
```
by (4) and the multiplicity weights $`u`$. The sums over points and lines after grouping the multiples or plane vectors are absolutely integrable against the averaging kernel, by the bounds on the individual kernels and ordinary polynomial growth of the number of points or pairs in height balls. This justifies the integrations above without requiring absolute convergence over all individual multiples before grouping.

For either contribution on any one congruence class write the shifted kernel as $`K(x)=c\mathbf1_{x\ge0}+J_0(x)`$, with $`J_0`$ exponentially decreasing at both ends. Put $`q=H_*`$ or $`3H(P)/4`$, and $`\Psi(v)=\int_v^\infty\psi(u)\,du`$. The integral of $`K(Lu-q)\psi(u)`$ equals
```math
c\Psi(q/L)+\sum_{j=0}^{h}
          \frac{\psi^{(j)}(q/L)}{j!L^{j+1}}
                    \int_{\mathbb R} x^j J_0(x)\,dx
                    +O_h(L^{-h-2}).                              \tag{13}
```
Use Taylor expansion after $`x=Lu-q`$. Only $`q\le3L`$ needs this error, and terms beyond that bound have exponentially small total by the tails. The number of retained terms is $`O_E(L^2)`$, so $`h`$ may be taken large enough for any $`J`$.

The terms displayed in (13) are smooth compactly supported functions of scaled lattice coordinates, on finite unions of translates of a fixed full sublattice. Poisson summation gives their volumes with rapid error in $`L`$. Each congruence class has its uniform share of the volume, including torsion cosets. In the point sum using $`P_0,Q`$, the change $`Q\mapsto P_0+2Q`$ has determinant four on the free part. The number of $`P_0`$'s is $`4\#E(\mathbb Q)[2]`$, so after the multiplicity division the total volume agrees with that for all $`P`$. The cumulative volumes through $`q\le x`$ are $`4\sqrt A\,x`$ for points and $`A x^2`$ for pairs including the divisor six. Indeed the point ellipse has area $`4\pi x/(3\sqrt{R_E})`$ before the torsion factor, and the pair form has matrix the tensor product of the height matrix with $`\left(\begin{smallmatrix}1&1/2\\1/2&1\end{smallmatrix}\right)`$, of determinant $`9R_E^2/16`$. These volumes give constant density for points and density $`2Ax`$ for pairs.

For the points $`c=-1`$ and $`\int J_0=\lambda_\sigma+b_\sigma`$. Terms of order $`j\ge1`$ integrate to zero against the constant density. For split lines $`c=1`$ and translation of the step gives
```math
\int J_0=\kappa_0-e,\qquad
            \int xJ_0(x)\,dx=\kappa_1+e\kappa_0-e^2/2.
```
Terms with $`j\ge2`$ vanish against the linear density, and $`\int u\psi'(u)\,du=-1`$. This proves (12).

The plane constants also have a formula independent of any cutoff for regularizing a lattice sum. If $`f^*(s)=1/s+h_0+O(s)`$ at zero, then
```math
\lambda_\sigma=Z_\sigma'(0)-h_0-1,\qquad
          \kappa_0=h_0+1+\log(2\pi).                              \tag{14}
```
Indeed the bilateral Laplace transforms with kernel $`e^{-sx}`$ of $`R_\sigma,\overline W`$ are $`f^*(s)Z_\sigma(s)/(1-s)`$ and $`-2f^*(s)\zeta(s)/(1-s)`$ in $`0<\Re s<1`$ near the real axis, using continuation of the transforms **before** the $`y`$-integral from $`\Re s>2`$ and $`\Re s>1`$ respectively. The rapid estimates above justify continuation for the unaveraged sums and the final integration in the strip. Compare constant terms at zero, using $`Z_\sigma(0)=-1`$ and $`\zeta'(0)=-\tfrac12\log(2\pi)`$. In particular $`\lambda_\sigma+\kappa_0`$ is independent of the radial profile for the fixed homogeneous size.

The change of archimedean test removes the continuously varying real correction to the logarithmic line height and leaves a finite set of pencil constants. Formula (12) is an arithmetic evaluation of the smoothed factor statistic. It leaves open the independent comparison with the absolute elliptic leading coefficient and the order of the Tate–Shafarevich group.

## 6. Explicit shapes for $`y^2=x(x-10)(x-17)`$

Take the rank-two example of [`cassels-full-two.md`](cassels-full-two.md). Write $`\mathcal B=\{2,5,7,17\}`$. For $`p\in\mathcal B`$ let $`\chi_p(D)\in\{0,1\}`$ be one for reduction to the singular point of the displayed plane model, zero otherwise. Choose the singular-reducing torsion point $`S_p=(0,0)`$ for $`p=2,5,17`$, and $`S_7=(10,0)`$.

Each $`\chi_p`$ is a homomorphism modulo two. In a rational split triple the reductions cannot contain exactly one singular point. The restriction of $`F`$ to the primitive line factors into the three primitive linear forms, also after reduction, so a line through a singular point has at least two copies there by the vanishing gradient. In particular smooth reduction defines a subgroup, closed also under negation. If $`D`$ reduces to the singular point, $`D+S_p`$ has smooth reduction. For $`D=S_p`$ this is $`O`$, and otherwise use
```math
x(D+S_p)=a+\frac{(a-a')(a-a'')}{x(D)-a},
```
where $`a=x(S_p)`$ and $`a',a''`$ are the other roots. The numerator has valuation one and the denominator has valuation at least one. Thus the singular points form exactly the other coset.

For $`x=A/B`$ in lowest terms the duplication forms are
```math
(A^2-170B^2)^2,\qquad
                         4AB(A-10B)(A-17B).
```
The minimum valuation at $`p`$ is $`2\chi_p`$. This is immediate at smooth reductions, including infinity. At $`p=2,5,17`$ in the singular residue class the first form has valuation two and the second at least two. At seven the two factors $`A-10B,A-17B`$ have valuation at least one. If both have valuation one the second form has valuation two and the first at least two. Otherwise substitute $`A=10B`$ or $`17B`$ modulo $`49`$ into the first form before squaring to see that it has valuation two after squaring. Since $`2D`$ has smooth reduction,
```math
e_p(D)=\tfrac12\chi_p(D)\log p,\qquad
         e(D_1,D_2,D_3)=\tfrac12\sum_{p\in\mathcal B}
          \mathbf1_{\chi_p(D_1)=1\ {\rm or}\ \chi_p(D_2)=1}\log p. \tag{15}
```
The four points $`(1,12),(8,12),(0,0),(10,0)`$ have respective signatures in prime order $`2,5,7,17`$ given by $`0000,1000,1101,1110`$. The last three are independent. The first point is not a double since its $`x`$-coordinate minus 10 is negative, whereas the translated duplication numerator for $`x(2D)-10`$ is a square over the square denominator. Thus these four generate modulo two by rank two and full two-torsion. The signature image is exactly the space $`\chi_5=\chi_7+\chi_{17}`$ modulo two. All pairs of distinct coordinates on this space are independent under the uniform law. Applying (15) to a uniform ordered pair gives
```math
\overline e=\tfrac38\log1190,\qquad
         \overline{e^2}-(\overline e)^2
                       =\tfrac3{64}\sum_{p\in\mathcal B}\log^2p.    \tag{16}
```

For each representative $`P_0`$ take the reference line with residual pair $`O,-P_0`$, including the line at infinity when $`P_0=O`$. Put
```math
J(P_0,Q)=\{p\in\mathcal B:\chi_p(P_0)=0,\ \chi_p(Q)=1\},
```
and for $`p\in J(P_0,Q)`$ let $`m_p`$ be the primitive line through $`P_0,S_p`$. Then in (9)
```math
\boxed{\displaystyle
    \Gamma_\sigma=\Lambda_{P_0}+
               \sum_{p\in J(P_0,Q)}\mathbb Z\,\frac{m_p}p,\qquad
    b_\sigma=-\frac34 H(P_0)+\frac12\sum_{p\in J(P_0,Q)}\log p .}   \tag{17}
```
In particular the finite groups in (12) can use $`N=2`$.

For the scale use (10), noting that the reference section has log size $`H(P_0)+e(P_0,O,-P_0)`$. For the lattice, let $`a`$ be any primitive split line through $`P_0`$ with residual pair $`U,-P_0-U`$. Let $`a'`$ be the primitive image line from (7). Comparing (4) and (8) for $`a`$ and the reference shows that $`A_Qa=c_a a'`$ with
```math
|c_a|=\prod_{p\in J(P_0,Q)}p^{\chi_p(U)}.     \tag{18}
```
Indeed the height shift is the same for both lines. If $`\chi_p(P_0)=1`$, the correction in (15) is already $`\tfrac12\log p`$ before and after, and if $`\chi_p(Q)=0`$ it is unchanged. At a prime in $`J`$ the two residual bits, equal to one another, flip. The reference with $`U=O`$ gains $`\tfrac12\log p`$, and the general line gains that amount for $`\chi_p(U)=0`$ or loses it for $`\chi_p(U)=1`$. This proves (18).

At a bad prime outside $`J`$ the primitive split lines span the local pencil integrally, both before and after translation. In fact $`O,S_p`$ and a two-torsion point with distinct smooth affine reduction give three noncollinear reductions, so two of them give independent directions through the marked reduction. Their primitive lines form a local basis. Translation is bijective on split lines and (18) gives unit factors there, hence the lattices agree. At $`p\in J`$ the reference and $`m_p`$ form a local basis. The first line has three smooth reductions and cannot contain the singular point, while the second contains it. In the image these roles reverse, giving again a basis for the primitive image lines. The scalar for $`m_p`$ has valuation one by (18), and the reference has unit scalar. This gives exactly the local enlargement by $`m_p/p`$. At good primes use §3. This proves (17).

For a given $`P_0`$, every possible $`J`$ yields a distinct lattice by its local indices, and each such $`J`$ occurs equally often as $`Q`$ varies modulo two by linearity of the projected signature. For the eight signatures of $`P_0`$ the number of choices is eight for $`0000`$, four for $`1000`$, four for each signature with first bit zero and two other bits set, and two for each with first bit one and two other bits set. Each signature occurs twice among the sixteen $`P_0`$'s. Thus the mean in (12) involves sixty labeled plane lattices in total, counted with the indicated conditional probabilities.

The companion [`incidence-character-mahler-check.py`](../checks/incidence-character-mahler-check.py) uses rational arithmetic on all sixteen initial pencils and one hundred translations for each. It checks the leading coefficients and projective scales of 14,700 split sections, the pulled back lattices in (17) via their dual row bases and the signature pair counts in (16). The duplication data sample 424 distinct points. These finite checks do not verify an analytic hypothesis or the absolute elliptic leading formula.
