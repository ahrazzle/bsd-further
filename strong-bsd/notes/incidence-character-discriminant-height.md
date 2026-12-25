# A discriminant height on contact sections and an exact theta identity

Fix an elliptic curve $`E/\mathbb Q`$ with a global minimal Weierstrass model, rational rank $`r`$, full canonical abscissa height $`H`$, regulator $`R_E`$ in that height, and torsion order $`d_E`$. Write $`\mathcal X=\operatorname{Sha}(E/\mathbb Q)`$, without assuming finiteness. Use the Selmer coverings and contact sections of [`incidence-character-covers.md`](incidence-character-covers.md), called the covering note.

We give an intrinsic local normalization of the section height that works at arbitrary collisions, even when a section has all its zeros at one point. The sum of the local terms for rational split sections depends exactly on the **differences** of the zeros. This removes the dependence on the chosen model, including the bounded finite-place corrections of [`incidence-character-mahler.md`](incidence-character-mahler.md). Averaging over all Selmer classes then gives an exact theta series of two unrestricted Mordell–Weil vectors. In rank two it satisfies a self-duality identity at every scale. The counting results are unconditional. A comparison with the real elliptic leading coefficient remains open.

## 1. The discriminant as a product of diagonal equations

Let $`m\ge5`$ and let $`C`$ be a genus-one torsor under $`E`$ with a rational line bundle $`\mathcal L`$ of degree $`m`$, with a fixed rational basis of sections. Write $`[s]\in\mathbb P^{m-1}`$ for a nonzero section up to scalar. Let $`\mathcal I`$ be the projective incidence variety of $`([s],D_1,\ldots,D_m)`$ where the zero divisor of $`s`$ is the given ordered tuple with its multiplicities. Geometrically this is the fiber of the sum map on $`C^m`$ for the specified bundle class. After choosing an origin over an algebraic closure, the first $`m-1`$ points determine the last, so $`\mathcal I`$ is smooth and geometrically integral. Forgetting the ordering gives the complete linear system as the quotient by the symmetric group.

Let $`\Delta_{\mathcal L}(s)`$ be a reduced homogeneous rational equation for the locus of sections with a repeated zero. This is an irreducible hypersurface. Indeed that locus is the image of any one pair diagonal $`D_i=D_j`$ on the incidence variety by the finite map to the linear system. A generic point there has only a single double root. In the sum fiber, imposing two independent coincidences has codimension two, as is seen by choosing the distinct points and imposing the single sum condition with their multiplicities. At a generic diagonal point the stabilizer has order two and interchanges the two coinciding coordinates. It acts by reflection in a local transverse coordinate, hence the pullback of the reduced equation has order two there. Equivalently a local coordinate downstairs is the square of the difference of two nearby parameters, with their sum fixed. Thus
```math
{\rm div}_{\mathcal I}(\Delta_{\mathcal L})
                       =2\sum_{i<j}\{D_i=D_j\}.                    \tag{1}
```
Here divisors refer to the pullback of the indicated section of a projective line bundle. The equation can be obtained by elimination and taking the reduced equation, and is unique up to a rational scalar.

Its degree is $`2m`$. Fix $`m-2`$ distinct general zeros and vary the remaining pair with fixed sum. The parameter curve for the first of this pair maps with degree two onto the resulting projective pencil. The variable pair coincides at four simple points by multiplication by two, and each of the two variable points meets each fixed point once. The degree of (1) on this curve is therefore $`2(4+2(m-2))=4m`$, proving the degree assertion.

Put
```math
Y_{ij}=D_i-D_j\in E,\qquad
      Z_{ij}=x_E(Y_{ij})=[u_{ij}:v_{ij}]\in\mathbb P^1,\quad i<j,
```
using the abscissa map with $`x_E(O)=[1:0]`$. Differences on the torsor are intrinsic. On the graph of these maps the pullback of $`v_{ij}=0`$ is exactly twice the pair diagonal. Indeed $`x_E`$ has pole order two at $`O`$, and the difference map is smooth, as one may vary an entry of the pair and compensate in a third entry.

Consequently on any projective coordinate charts with specified nonzero coordinates of $`s,D_i,Z_{ij}`$ normalized to one, the rational expression
```math
\rho=\frac{\Delta_{\mathcal L}(s)}
                                      {\prod_{i<j}v_{ij}}           \tag{2}
```
extends to a regular **unit**, including at all multiple intersections of diagonals. This follows from (1) and normality, since the divisor on the chart is zero. The same rule defines a nonzero scalar for arbitrary nonzero vector lifts of $`s,Z_{ij}`$, with scaling law
```math
\rho(a s,(b_{ij}Z_{ij}))=
                           a^{2m}\!\prod_{i<j}b_{ij}^{-1}\,
                                      \rho(s,(Z_{ij})).            \tag{3}
```
The extension and this law follow on overlaps by equality on the distinct-root locus. In particular (2) means evaluation of its unit extension, never division by zero on a multiple-root section.

For an explicit way to evaluate it, the graph is closed in a product of projective spaces. Its intersection with the indicated charts is affine, and both $`\rho`$ and its inverse are polynomials in the chart coordinates modulo the graph ideal. They can be obtained by increasing the degree and solving linear equations over $`\mathbb Q`$ for a polynomial whose product with the denominator in (2) equals the numerator in the coordinate ring, and conversely. On every nonempty chart the denominator is nonzero in the function field. One may obtain the graph equations by closing the graph on the distinct-root locus, where the section through the points is unique, and using the torsor difference maps. All these statements depend only on the algebraic model. They require no global choice of an origin on $`C`$.

## 2. A local formula and a computable ambient box

Use the standard absolute values at places $`w`$ of $`\mathbb Q`$ and sup norms on homogeneous coordinates. For a local split section choose coordinates of maximal absolute value in each projective vector, normalize them to one, and write $`\rho_w`$ for (2) on this chart. Its absolute value is independent of ties by (3). Permuting the points has no effect, since $`x_E(-Y)=x_E(Y)`$. For $`Y\in E(\mathbb Q_w)`$ let $`d_w(Y)`$ be the negative log of the sup norm of the homogeneous duplication forms on a norm-one lift of $`x_E(Y)`$. Set
```math
e_w(Y)=\sum_{j\ge0}4^{-j-1}d_w(2^jY).
```
This is the duplication correction of §1 of the Mahler note, including at the real place. It is bounded and continuous, with value zero at $`O`$, and vanishes identically at good finite primes. For any rational $`Y`$ one has $`H(Y)=h(x_E(Y))-\sum_w e_w(Y)`$ by telescoping duplication for the usual projective log height $`h`$.

For a rational split section define
```math
\widehat h_{\mathcal L}(s)= h([s])+
              \frac1{2m}\sum_w\left(\log|\rho_w|_w
                              -\sum_{i<j}e_w(Y_{ij})\right).
```
Then
```math
\boxed{\displaystyle
          \widehat h_{\mathcal L}(s)=
                    \frac1{2m}\sum_{i<j} H(D_i-D_j).}             \tag{4}
```
Indeed choose global nonzero rational lifts of $`s,Z_{ij}`$. Their scalar $`\rho`$ is rational and nonzero by §1. Formula (3) gives
```math
\log|\rho_w|_w=\log|\rho|_w-2m\log\|s\|_w
                                      +\sum_{i<j}\log\|Z_{ij}\|_w.
```
Sum using the product formula and then insert the duplication corrections. This also proves independence of the rational normalization of $`\Delta_{\mathcal L}`$, the choice of section basis and the chosen order. The local terms are defined on any locally split tuple, including for a torsor with no rational point.

Here is an effective bound
```math
|h([s])-\widehat h_{\mathcal L}(s)|
                                                    \le C_{\mathcal L}. \tag{5}
```
For all the chart polynomials of §1 representing $`\rho,\rho^{-1}`$, let $`M_\infty\ge1`$ dominate their coefficient 1-norms, and $`M_p\ge1`$ their maximum coefficient absolute values at $`p`$. Then $`|\log|\rho_w|_w|\le\log M_w`$ on norm-one charts, and all but finitely many $`M_p`$ can be one. This gives the finite support property regardless of reduction collisions. Likewise choose $`B_w`$ bounding $`|d_w|`$, zero at good finite primes. Such bounds can be computed on the two affine charts of the $`x`$-line by coefficient bounds for the duplication polynomials and for Bézout identities expressing one as a polynomial combination of each dehomogenized pair. These identities exist by the absence of common projective zeros in characteristic zero. Thus one can use
```math
C_{\mathcal L}=\frac1{2m}\sum_w
                  \left(\log M_w+\tbinom m2 B_w/3\right).
```
Any larger rational upper bound also works. This supplies finite ambient boxes even for very large models. No uniform bound for $`C_{\mathcal L}`$ as $`m`$ varies is asserted.

## 3. Averaging the contact weights exactly

Use the actual degree-$`m`$ pair $`(C_\xi,\mathcal L_\xi)`$ attached to each $`\xi\in\operatorname{Sel}_m(E)`$ by twisting $`E,\mathcal O(m[O])`$ as in §1 of the covering note. In particular, on the soluble classes the bundle sums $`T`$, after a choice of rational origin, run once through $`E(\mathbb Q)/mE(\mathbb Q)`$. Indeed a cocycle represented by a Kummer point is trivialized by translating by an $`m`$-division point, and the resulting divisor class has sum that Kummer point up to the common sign convention and a multiple of $`m`$. Keeping this specific bundle class is important for the exact identity.

Put $`a=m-2`$. Count only split sections
```math
a[P]+[Y]+[Z]
```
with $`P,Y,Z`$ rational on the covering. The marked point $`P`$ is unique since $`2a>m`$, and is allowed to occur in the residual pair. Give the section weight $`j(s)=2`$ for $`Y\ne Z`$ and $`j(s)=1`$ for $`Y=Z`$, and all other sections weight zero. These are twice the limiting weights of the covering note. Use primitive integral representatives once up to sign. For $`t>0`$ put
```math
\begin{split}
     h_m&=\#\operatorname{Sel}_m(E),\\
     A_m(t)&=\frac1{h_m}\sum_\xi\sum_{s:\,j(s)>0}
                 j(s)\exp\!\left(\frac{-2\pi\,\widehat h_{\mathcal L_\xi}(s)}
                                      {t\sqrt{m(m-2)}}\right).
 \end{split}
```
For $`U,V\in E(\mathbb Q)`$ put
```math
Q_m(U,V)=
             \frac{(m-2)(H(U)+H(V))+H(U-V)}{2m}.
```
The exact identity is
```math
\boxed{\displaystyle
       A_m(t)=\frac1{m^r\#\mathcal X[m]}
                \sum_{U,V\in E(\mathbb Q)}
                   \exp\!\left(\frac{-2\pi Q_m(U,V)}
                                     {t\sqrt{m(m-2)}}\right).}     \tag{6}
```

Indeed on the soluble classes take $`U=Y-P,\ V=Z-P`$. Formula (4) equals $`Q_m(U,V)`$ by listing the pairs of distinct labels, including contributions of height zero at any coincidences. For each ordered $`U,V`$ the equation for the section is $`mP+U+V=T`$. Exactly one soluble class contributes, and it gives $`\#E(\mathbb Q)[m]`$ choices of $`P`$. The ordered-pair count is exactly $`j(s)`$, also when a residual point coincides with the mark. There are no rational split sections on the other coverings. Finally
```math
h_m=m^r\#E(\mathbb Q)[m]\,\#\mathcal X[m]
```
by the Selmer exact sequence. This proves (6). All sums converge absolutely, since
```math
\frac{m-2}{2m}(H(U)+H(V))\le Q_m(U,V)
                                              \le\tfrac12(H(U)+H(V)).
```
The same argument works with any absolutely summable function of (4). In particular imposing $`\widehat h_{\mathcal L_\xi}(s)=0`$ instead gives precisely $`d_E^2/(m^r\#\mathcal X[m])`$, accounting for rational torsion in both differences.

## 4. The two-vector theta and its rank-two symmetry

Let $`\Lambda`$ be the free Mordell–Weil lattice with Euclidean norm squared $`H`$ and covolume $`\sqrt{R_E}`$. For an ordered pair $`z=(u,v)`$ of vectors in this space write
```math
B_m=\frac1{\sqrt{m(m-2)}}\begin{pmatrix}m-1&-1\\-1&m-1\end{pmatrix},
 \qquad
   B_m[z]=\frac{(m-1)(\|u\|^2+\|v\|^2)-2\langle u,v\rangle}
                                        {\sqrt{m(m-2)}} .
```
Put $`\tau=mt`$. The matrix has determinant one, its inverse changes the signs of the off-diagonal entries, and its eigenvalues are
$`\sqrt{(m-2)/m}`$ and $`\sqrt{m/(m-2)}`$. In particular both it and its inverse are uniformly positive definite as $`m\ge5`$ varies. From (6) and Poisson summation,
```math
\begin{split}
 A_m(t)&=\frac{d_E^2}{m^r\#\mathcal X[m]}
                         \sum_{z\in\Lambda^2} e^{-\pi B_m[z]/\tau}\\
       &=\frac{d_E^2 t^r}{R_E\#\mathcal X[m]}
                      \sum_{w\in(\Lambda^*)^2} e^{-\pi\tau B_m[w]} .
 \end{split}                                                       \tag{7}
```
For the second line replace the second vector by its negative to return from $`B_m^{-1}`$ to $`B_m`$. Thus the last sum is at least one and is $`1+O_E(e^{-c_E mt})`$ for some $`c_E>0`$ whenever $`mt\ge1`$, by the uniform eigenvalue bound and a fixed convergent Gaussian sum on the dual lattice. Here $`c_E`$ denotes a decay constant, unrelated to the component orders. There is no small-eigenvalue dependence on the covering models.

In rank two every Euclidean lattice satisfies $`\Lambda^*=J\Lambda/\sqrt{R_E}`$ for a right angle rotation $`J`$. This follows by applying $`J`$ to a basis and using the determinant formula for the dual basis. Consequently
```math
\boxed{\displaystyle
          A_m(t)=\frac{(mt)^2}{R_E}\,
                         A_m\left(\frac{R_E}{m^2t}\right).}          \tag{8}
```
In particular $`t A_m'(t)=A_m(t)`$ at $`t=\sqrt{R_E}/m`$, by differentiation, justified by locally uniform Gaussian convergence. This symmetry determines the scale in the following sense. If (8) holds at all $`t>0`$ with a positive constant $`R'`$ in place of $`R_E`$, then comparing at $`t\to\infty`$ and using the zero-height term at $`t\to0`$ forces $`R'=R_E`$. The common multiplier involving $`\#\mathcal X[m]`$ cancels from this symmetry.

For any rank, at the smaller scale $`t=\rho/m`$ with fixed $`\rho>0`$,
```math
\frac{A_m(\rho/m)}{A_m(0^+)}
            =\left(\sum_{u\in\Lambda}e^{-\pi\|u\|^2/\rho}\right)^2
                                                          +O_{E,\rho}(m^{-2}).
                                                                    \tag{9}
```
Indeed the diagonal entries of $`B_m`$ are $`1+O(m^{-2})`$. Averaging over the sign of the second vector cancels the first-order off-diagonal term. Taylor's theorem on the segment from the identity to $`B_m`$, with any fixed polynomial moment dominated by a slightly larger Gaussian, gives the indicated error, uniformly for $`\rho`$ on compact subintervals of $`(0,\infty)`$. In this normalization no rank, torsion order or Sha order is needed as a multiplier.

## 5. Finite approximations and the period comparison

For rational $`t\ge1`$, (5) gives a finite calculation with exponentially small relative error uniform in $`m,t`$ and the models. On each covering enumerate the primitive vectors up to sign in the box
```math
\|s\|_\infty\le U_\xi,\qquad
              \log U_\xi\ge (mt)^2+C_{\mathcal L_\xi}.             \tag{10}
```
Any integer upper cutoff satisfying the inequality suffices. Keep the exact split contact weights. They are decidable for each vector by factoring the finite zero divisor with multiplicities, for example using its univariate coordinate projections, testing the rational combinations and computing local lengths. One may instead use the exact sieve of §6 of the covering note with the prime bound chosen for the given finite box. The height of every retained section can be computed with a certified rational interval by (4) and successive duplications. The error of $`4^{-j}h(x_E(2^jD))`$ as an approximation to $`H(D)`$ is at most $`4^{-j}\sum_w B_w/3`$ by the same telescoping as in §2.

For definiteness approximate each positive exponential factor in the retained sum by a rational number with relative error at most $`2^{-\lceil mt\rceil}`$, using convergent series and interval bounds for the elementary functions. This terminates since each factor is positive. Call the resulting finite average $`A_m^{\rm fin}(t)`$. Every omitted split section has $`\widehat h_{\mathcal L_\xi}(s)>(mt)^2`$. One half of its exponential is at most $`e^{-\pi mt}`$, since $`t\sqrt{m(m-2)}\le mt`$. Bound the remaining half by summing over all sections at $`2t`$. By (7) the ratio $`A_m(2t)/A_m(t)`$ is at most $`2^r`$, since the dual sum decreases. The finite positive approximation therefore satisfies
```math
\begin{split}
  \left|\frac{A_m^{\rm fin}(t)}{A_m(t)}-1\right|
                     &\le 2^{-\lceil mt\rceil}+2^r e^{-\pi mt},\\
  A_m^{\rm fin}(t)&=
       \frac{d_E^2 t^r}{R_E\#\mathcal X[m]}
                                  (1+O_E(e^{-c'_E mt}))
 \end{split}                                                       \tag{11}
```
for a constant $`c'_E>0`$. This is a uniform relative error even if the soluble fraction tends to zero. It places no practical bound on the enumeration cost. It uses finite Selmer and covering data as inputs and does not require Mordell–Weil generators.

In the notation of [`incidence-character-diagonal.md`](incidence-character-diagonal.md) let $`b`$ be the order of vanishing at one and $`C_E=L^{(b)}(E,1)/b!`$. Write $`c`$ for the product of rational component orders, $`\Omega_E`$ for the full real period and $`K=2^k`$. Use the finite origin statistic $`B(k)`$ of (8) there, with its standard modularity input. Then
```math
B(k)A_m^{\rm fin}(K)=
         \frac{C_E d_E^2}{cR_E}\,
                   \frac{K^{r-b}}{\#\mathcal X[m]}(1+O_E(K^{-1})).
                                                                    \tag{12}
```
The algebraic counting factor itself has the much smaller error in (11). In particular the diagonal choice $`m=n!`$, $`k=\max(6,n+\lceil\log_2 h_m\rceil)`$ has limit $`\Omega_E`$ precisely under the simultaneous rank, finiteness and leading-formula assertions. Indeed $`K\ge 2^n\#\mathcal X[m]`$ excludes cancellation when $`r>b`$, $`r<b`$ gives zero, and with equal ranks the increasing $`\mathcal X[n!]`$ exhaust $`\mathcal X`$. This last fact follows from finite splitting of any torsor and restriction followed by corestriction. The calculation gives no independent evaluation of that limit. In particular (8) alone cannot determine the missing mass.

## 6. Exact finite-place factors for the minimal system

On $`E`$ itself take $`\mathcal L=\mathcal O(m[O])`$, with the minimal integral monomial basis of pole orders $`0,2,3,\ldots,m`$. In (2) normalize the rational scalar of the discriminant so that the unit equals one for the section $`1`$ with $`m`$ copies of $`O`$, using $`Z_{ij}=[1:0]`$. This is possible by the nonvanishing extension. For a primitive split section $`s`$, take primitive integer lifts of the $`Z_{ij}`$, and write $`\rho_{\mathbb Q}`$ for the resulting nonzero rational scalar. Then
```math
\boxed{\displaystyle
         \log|\rho_{\mathbb Q}|=
            \sum_{p\ {\rm bad}}
                     \left(m\sum_i e_p(D_i)
                                     -\sum_{i<j}e_p(D_i-D_j)\right).} \tag{13}
```
This determines every valuation, since the coefficients of $`\log p`$ on the right are rational by the finite group property of $`e_p`$ in §1 of the Mahler note. In fact a sequence of doubles in a finite quotient is eventually periodic. After clearing denominators, uniqueness of prime factorization applies.

To prove (13), use the Green function $`g`$ and the unmodified integral $`\log\mathcal M(s)=\int\log|s|\,d\mu`$ of that note. On distinct complex roots,
```math
2m\log\mathcal M(s)=\log|\Delta_{\mathcal L}(s)|
                                      +2\sum_{i<j}g(D_i-D_j).       \tag{14}
```
Here $`s`$ is the meromorphic function with poles bounded by $`m[O]`$. The difference of the two sides is invariant under rescaling the section. The integral is smooth on ordered tuples with a local holomorphic lift of the section. Indeed choose a fixed $`X`$ avoiding $`O`$ and the roots and write
$`\log\mathcal M(s)=\log|s(X)|+\sum_i g(X-D_i)-m g(X)`$ locally. Across a pair collision the singularities on the right of (14) cancel, including at simultaneous collisions by (2). In the chart with $`u_{ij}=1`$, the term $`\log|v_{ij}|+2g(D_i-D_j)`$ extends smoothly with value zero at a collision, since $`1/x_E(z)=z^2(1+O(z))`$ and $`g(z)+\log|z|\to0`$.

The difference is harmonic on the compact ordered sum fiber. To see this in flat complex coordinates, vary the roots along any local complex line with velocities $`w_i`$ of sum zero, using a nonvanishing holomorphic local lift of $`[s]`$. The terms from the logarithms of nonvanishing holomorphic functions are harmonic. The constant Laplacian of $`g`$ gives the same Laplacian on the two sides of (14) by
```math
\sum_{i<j}|w_i-w_j|^2=m\sum_i |w_i|^2 .
```
This extends across the collisions by smoothness. The difference is constant by compactness and vanishes at the constant section by the normalization. This proves (14).

For $`D\ne O`$ write $`x(D)=a/b_E(D)^2`$ in lowest terms with $`b_E(D)>0`$, and put $`b_E(O)=1`$. For primitive split $`s`$ one has
```math
\log\mathcal M(s)=
            \sum_{i:D_i\ne O}\big(\log b_E(D_i)+g(D_i)\big)
                  =\tfrac12\sum_i\left(H(D_i)+\sum_p e_p(D_i)\right).
                                                                    \tag{15}
```
Indeed write $`s=A(x)+yB(x)`$ in the monomial basis, of actual pole order $`n\le m`$ and leading coefficient $`\ell`$ at that pole, up to sign. Its norm to the abscissa line is
```math
A^2-(a_1x+a_3)AB-(x^3+a_2x^2+a_4x+a_6)B^2.
```
This is a primitive integral polynomial of degree $`n`$, with leading coefficient $`\pm\ell^2`$. For primitivity reduce modulo any prime. Among $`A,B`$ at least one survives, and the terms $`A^2,-x^3 B^2`$ when present have different degree parities, the larger degree exceeding that of the mixed term. Its roots with multiplicity are the abscissas of the finite $`D_i`$, by the divisor of a function norm. Gauss's lemma gives $`|\ell|=\prod_i b_E(D_i)`$. Apply the Green identity at $`X\to O`$ and (1) of the Mahler note. This also covers the primitive constant section.

On primitive lifts one has $`v_{ij}=b_E(Y_{ij})^2`$ up to sign for $`Y_{ij}\ne O`$. Thus (14), with its collision convention, becomes
```math
2m\log\mathcal M(s)=\log|\rho_{\mathbb Q}|
                   +\sum_{i<j}\left(H(Y_{ij})+\sum_p e_p(Y_{ij})\right).
```
Insert (15) and use $`\sum_{i<j}H(Y_{ij})=m\sum_i H(D_i)`$, since the group sum of the zeros is $`O`$. This proves (13).

For $`E:y^2=x(x-10)(x-17)`$, let $`n_p`$ count the zeros reducing to the singular point at $`p\in\{2,5,7,17\}`$ with multiplicity. By §6 of the Mahler note $`e_p`$ is $`\tfrac12\log p`$ times the singular-reduction homomorphism to $`\mathbb Z/2`$. There are $`n_p(m-n_p)`$ pairs with singular-reducing difference. The sum-zero condition forces $`n_p`$ even. Hence
```math
\boxed{\displaystyle
       |\rho_{\mathbb Q}|=\prod_{p=2,5,7,17}p^{n_p^2/2}.}           \tag{16}
```
This formula includes all contacts at bad primes and every degree in the stated range.

## 7. Quintic checks including repeated roots

For the base curve of (16) in degree five write
```math
s=A(x)+yB(x),\quad A(x)=a+bx+dx^2,\quad B(x)=c+ex,\quad
           F_5(x)=A(x)^2-x(x-10)(x-17)B(x)^2 .
```
The normalized discriminant in §6 is
```math
\Delta(s)=\frac{{\rm disc}(F_5)}
                                      {(ae^2-bce+dc^2)^2},         \tag{17}
```
with the quintic convention for the discriminant of the polynomial. To see this, the numerator is homogeneous of degree sixteen in the section variables. It vanishes on the degree-ten section discriminant by considering a generic double zero with unramified abscissa. The irreducible resultant $`ae^2-bce+dc^2`$ has degree three and occurs at least twice. At its generic zero the section contains a pair of distinct points with equal abscissa and no other coincidence of abscissas. Both points vary locally holomorphically with the section, hence the squared difference of their abscissas vanishes to order at least two. These are distinct hypersurfaces and exhaust the degree. Irreducibility of the resultant follows also by primitivity and linearity in $`a`$.

For its normalization let $`s=1+\epsilon xy`$, $`\epsilon=h^5\to0`$. In the invariant parameter $`z`$ near $`O`$ one has $`x\sim z^{-2}, y\sim-z^{-3}`$. The five zeros have $`z_i/h\to\zeta_i`$, the distinct fifth roots of unity, by the simple-root limit after rescaling. In the chart with $`u_{ij}=1`$, $`v_{ij}/h^2\to(\zeta_i-\zeta_j)^2`$. The right side of (17) is $`\epsilon^{12}\prod_{i<j}(x_i-x_j)^2`$, and divided by $`h^{20}`$ tends to $`\prod_{i<j}(\zeta_i^{-2}-\zeta_j^{-2})^2`$. The ratio in (2) thus tends to one since the fifth roots are permuted by $`\zeta\mapsto\zeta^{-2}`$. This proves (17) with the asserted scalar.

For finite zeros $`D_i=(x_i,y_i)`$ with $`y_i\ne0`$, nonzero resultant and $`e\ne0`$, use the following evaluation of (2) on primitive abscissa lifts,
```math
\rho_{\mathbb Q}=
       \frac{e^{16}}{(ae^2-bce+dc^2)^2}
        \prod_{\substack{i<j\\D_i\ne D_j}}
                   \frac{(x_i-x_j)^2}{b_E(D_i-D_j)^2}
        \prod_{\substack{i<j\\D_i=D_j}}(2y_i)^2 .                 \tag{18}
```
Here $`b_E(D_i-D_j)`$ in the denominator is the positive denominator parameter of §6. The collision value follows from
$`(x_i-x_j)^2 x_E(D_i-D_j)\to (2y_i)^2`$ as two points approach one another, since $`dx/dz=2y`$. This argument works simultaneously for all pairs.

The companion [`incidence-character-discriminant-height-check.py`](../checks/incidence-character-discriminant-height-check.py) computes 100 primitive rational quintic sections in five multiplicity patterns, including triple and quadruple roots. It forms the section by vanishing with derivatives, checks the quintic root polynomial and compares (18) exactly with (16). It also checks 5,772 sample Kummer fibers and contact identities, and compares truncated rank-two theta sums at twelve parameter pairs for a test lattice. The largest absolute numerical difference was below $`10^{-12}`$. These finite checks do not certify the asymptotic or the independent period comparison.
