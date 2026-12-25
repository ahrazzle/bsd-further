# A reflected angular law that separates the two split fibers

We use the height specialization and the notation $`t=p^{-u},\lambda=p^{-1},C=t/\lambda`$ of [`incidence-height-law.md`](incidence-height-law.md), called the height law below. Here $`u>0`$ is real and tends to zero. After the divisor reflection and local normalization the adelic density tends to one in every fixed positive integral moment. Its values on nonbranch rational off-incidence pairs have a different limit. They tend to $`1,3,9`$ according as zero, one or both of the two fibers split.

A single nonnegative polynomial in the density then isolates the two split fibers together, with vanishing ambient mass. We also prove local uniform convergence of the associated meromorphic height series in a fixed open strip through both independent height poles. This last assertion uses a zero-density estimate proved below by elementary character orthogonality. It requires no hypothesis on zeros of Dirichlet or elliptic $`L`$-functions.

## 1. Definition and results

Let $`E/\mathbb Q`$ have positive rank, let $`x`$ be the standard $`x`$-pencil and use the embedding $`P\mapsto(x(P),x(P-T))`$ of §6 of [`incidence-discriminant.md`](incidence-discriminant.md), with $`2T\ne O`$. Write $`F`$ for the incidence form and $`\Delta_i`$ for its two discriminant quartics. The finite set $`S`$ contains the primes excluded in the height law. Use primitive integral directions $`v,w`$ modulo separate signs, $`L(v)=\|v\|_2`$. Write
```math
J(v,w)=|F(v,w)\Delta_1(v)\Delta_2(w)|.
```
We take $`J\ne0`$ for the rational sums, with no square condition. The two discriminants have the same respective square classes as the quartic of the standard $`x`$-pencil in their variables, by the rational isomorphisms given by $`P`$ and $`P-T`$. Equivalently this follows by comparing their quadratic function fields over each pencil. The isomorphism identifies the branch loci, so the square factors here are constants once coordinates are fixed.

At $`p\notin S`$ use the angular probability $`m_p`$ on the pair of projective lines. Put $`D=v_p(F(v,w))`$ and
```math
K_{p,u}(v,w)=\frac{C^{-D}H_p(1,1,u;v,w)}
                       {\int C^{-D}H_p(1,1,u)\,dm_p},\qquad
 K_u=\prod_{p\notin S} K_{p,u}.                                    \tag{1}
```
The notation $`H_p`$ uses the three exponents as in the discriminant note. For $`D<\infty`$ its numerator in (1) is exactly $`H_p(u,u,2-u;v,w)`$ by the divisor equation. Use the continuous reflected value at $`D=\infty`$. We take $`0<u\le u_0`$ for a sufficiently small absolute constant $`u_0\le1/16`$.

Let $`\mathbb E_{\rm ang}`$ denote expectation on the angular product. Then $`K_u`$ is a positive density there and for each positive integer $`l`$,
```math
\mathbb E_{\rm ang}K_u^l=1+O_l(u^2),\qquad
                 \|K_u-1\|_{L^2}=O(u).                            \tag{2}
```
At every rational pair with $`J\ne0`$ the product in (1) converges absolutely and instead gives
```math
K_u(v,w)\longrightarrow
       (1+2s_1(v))(1+2s_2(w)),\qquad
 s_i(z)=\mathbf1_{\Delta_i(z)\in\mathbb Q^{\times2}} .              \tag{3}
```
Consequently the nonnegative test
```math
P(X)=\left(\frac{(X-1)(X-3)}{48}\right)^2       \tag{4}
```
satisfies $`\mathbb E_{\rm ang}P(K_u)=O(u^2)`$ and tends on rational pairs to $`s_1(v)s_2(w)`$. A monotone version is $`\max(X-3,0)^2/36`$, with the same rational limit and expectation at most $`\|K_u-1\|_2^2/36`$. The meromorphic assertion below concerns polynomials.

For a fixed angular test $`f`$, smooth at infinity and locally constant at $`S`$, and a fixed polynomial $`Q`$ of degree at most four, put
```math
\mathcal J_{Q,f}(A,B;u)=
      \sum_{J(v,w)\ne0}
        f(v,w)\,L(v)^{-2A}L(w)^{-2B}Q(K_u(v,w)).
                                                                    \tag{5}
```
These exponents are independent of those in (1). The series converges absolutely on $`\Re A,\Re B>1`$. There exists $`\delta>0`$ such that
```math
(A-1)(B-1)\mathcal J_{Q,f}(A,B;u)
```
continues holomorphically to $`|A-1|,|B-1|<\delta`$ and converges locally uniformly there to the corresponding expression with $`K_u`$ replaced by the right side of (3). The double residue of (5) is exactly
```math
\left(\frac{\pi}{2\zeta(2)}\right)^2 (P_1P_2 f)\,
                                     \mathbb E_{\rm ang} Q(K_u),    \tag{6}
```
using angular probability averages at infinity and $`S`$. For $`Q(X)=X`$ the full ambient double residue is unchanged. For $`Q=P`$ the limit series itself is holomorphic throughout $`\Re A,\Re B>0`$, by the rational-point height bound. Its positive-real small-height asymptotic is given in §7.

## 2. Local estimates

Suppress $`u`$ and put $`V_p=C^{-D}H_p/(f_0 G_0)`$ in the notation of (15) of the height law. Its proof gives
```math
\begin{split}
 V_p&=1+(\rho_p-1)(1-C^{-D})+\eta_p(U'_v+U'_w),\\
 |\rho_p-1|&\ll\sqrt\lambda(1-t),\qquad
      0\le\eta_p\ll\lambda t(1-t),\qquad
      |U'_v|+|U'_w|\ll 1/t,\\
 \eta_p&=(a_1-c_1)/(f_0G_0),\qquad
      \gamma\eta_p=\lambda t(1-t^2)+O(\lambda^{3/2}),
 \qquad \gamma=(1+\lambda)^{-1}.
 \end{split}                                                       \tag{7}
```
The last estimate uses (10) there and $`G_0/\mu=1+O(\lambda)`$ with $`\mu`$ of that note. For the finitely many small primes it suffices to use a larger absolute constant. The reflected series are continuous, by the uniform tail estimates below. Positivity follows from (7) for large primes, and for the remaining primes by reducing $`u_0`$ if necessary. In particular $`V_p`$ and its reciprocal are uniformly bounded.

Use $`\varphi_i`$ for the Legendre symbol of $`\Delta_i`$ at $`p`$, with value zero at a root. Put $`g_p=\lambda t(1-t^2)`$. Since $`D=0`$ makes $`U'_v=U_v`$ depend only on $`v`$, and then $`U'_v=\gamma(\varphi_1(v)-1)`$ if $`\varphi_1(v)\ne0`$, we have
```math
V_p=1+g_p(\varphi_1+\varphi_2-2)+
 O\!\left(p^{-3/2}+p^{-1}\mathbf1_{p\mid\Delta_1\Delta_2}
                          +p^{-1/2}\mathbf1_{p\mid F}\right).
```
For either variable the angular mean of $`\varphi_i`$ is $`-a_p/(p+1)`$ by counting points in the quadratic fibers. The branch probability is at most $`4/(p+1)`$ in that variable. The incidence probability modulo $`p`$, even conditional on one direction, is at most $`2/(p+1)`$ by finiteness of the projections. Dividing by $`\int V_p\,dm_p`$ yields
```math
\begin{split}
 K_{p,u}&=1+g_p(\varphi_1+\varphi_2)+
 O\!\left(p^{-3/2}+p^{-1}\mathbf1_{p\mid\Delta_1\Delta_2}
                          +p^{-1/2}\mathbf1_{p\mid F}\right),\\
 |K_{p,u}-1|&\ll (1-t)(p^{-1}+p^{-1/2}\mathbf1_{p\mid F}).
 \end{split}                                                       \tag{8}
```
The second bound follows directly from (7), without the first-order expansion.

For later use we give a level estimate. If both directions are fixed modulo $`p^j`$, $`j\ge1`$, the oscillation of $`K_{p,u}`$ is $`O(p^{-(j+1)/3})`$. Indeed $`C^{-D}`$ varies by at most $`C^{-j}\le p^{-15j/16}`$. For $`U'_v`$ in the proof of (15) of the height law the counts $`N_{i,l}`$ with $`i\le j`$ are fixed. For $`i>j`$ they are bounded by $`2p^{i/2}`$. Since the argument in that series is $`C^{-1}=\lambda/t`$ and the prefactor is $`O((\lambda t)^{-1})`$, multiplication by $`\eta_p`$ bounds the tail by
$`O((p^{-1/2}/t)^{j+1})`$. Here the geometric sum over $`l`$ is canceled by $`1-t^2`$, and the $`L_{C^{-1}}`$ term satisfies the same bound. This proves the oscillation assertion also for the transposed term. All bounds allow either or both of the directions to be averaged.

## 3. Angular moments and rational values

By (8) and the incidence probability, the local second moment of $`K_{p,u}-1`$ is $`O(p^{-2}(1-t)^2)`$. The local first moment is zero. All higher centered moments are bounded by a constant depending on the order times the same bound. Independence and $`\sum_p p^{-2}(1-t)^2\ll u^2`$ prove (2) for the finite products. Their tails converge to one in every fixed integral $`L^l`$ by expanding an even centered power and using the same estimates. The infinite product is positive almost everywhere, since its logarithm is a sum of independent variables with summable variances and summable expectations, by the uniform positive lower bound and a Taylor expansion. This proves the asserted angular statements.

For $`J\ne0`$ let $`\chi_i`$ be the primitive quadratic Dirichlet character of the corresponding discriminant square class, including the trivial character for a square. Outside the prime divisors of $`2\Delta_i`$, its value is $`\varphi_i`$. The two first-order terms in (8) therefore give
```math
K_u(v,w)=
 \prod_{i=1}^2
  \frac{L^S(1+u,\chi_i)}{L^S(1+3u,\chi_i)}\ E(v,w;u),\qquad
 E(v,w;u)\longrightarrow1.                                         \tag{9}
```
Indeed the local factors of the remainder are $`1+O(p^{-3/2})`$ for $`p\nmid J`$ and tend individually to one for every $`p`$. At the divisors of $`J`$ they are $`1+O(p^{-1/2})`$. The same estimates give $`|E|\ll_\epsilon J^\epsilon`$ for every $`\epsilon>0`$. Each displayed Dirichlet ratio is positive and at most $`Z(1+u)/Z(1+3u)`$, $`Z=\zeta^S`$, by comparing its local factors. This bound tends to three. At each fixed nonsquare the limit is one by nonvanishing of quadratic $`L`$-functions at one. Thus (3) holds and dominated convergence proves the limiting assertion for (5) in the original domain. In particular the discontinuity on rational pairs in (3) is compatible with the $`L^2`$ convergence in (2).

## 4. A uniform exclusion of few directions

We give details for the uniform strip. The next two elementary estimates will be applied at a dyadic height $`V\ge2`$ in one variable.

**Multiplicity.** For each square class $`d`$, at most $`O_{E,\epsilon}(V^\epsilon)`$ nonbranch primitive directions of length at most $`2V`$ have that class of discriminant, uniformly in $`d`$. Take a signed squarefree representative. The standard $`x`$-pencil identifies these directions with images of rational points of $`E^{(d)}`$ over $`\mathbb Q`$, or equivalently of points on $`E`$ anti-invariant over $`\mathbb Q(\sqrt d)`$. The translated pencil has the same description after translation. Heights are measured on the fixed curve $`E`$. In particular
```math
h(P)=2\widehat h(P)=\log L(x(P))+O_E(1),\qquad
   |d|\ll_E L(x(P))^4
```
at a nonbranch point. The anti-invariant group has bounded torsion and each nonzero free vector has squared length at least $`c_E\log(2|d|)`$. For the first fact use Northcott's theorem in degree at most two. For the second, the displayed estimates prove it at large $`|d|`$, and the finitely many other cases use discreteness of the positive definite height lattice.

The rank of $`E^{(d)}(\mathbb Q)`$ is $`O_E(1+\omega_0(d))`$, where $`\omega_0`$ counts distinct prime divisors. For completeness the two-descent Kummer classes take values in $`E[2]`$ since the twist acts trivially on that module. They are unramified outside primes dividing $`2dN_E`$, by properness and étaleness of multiplication by two at the other good primes. Restrict to the fixed field $`\mathbb Q(E[2])`$, losing a bounded dimension by inflation-restriction. Over that field the classes lie in two copies of its square classes of even valuation outside the indicated places. Such a space has dimension bounded by the number of allowed prime ideals plus a fixed constant by the unit theorem and finiteness of the class group. This proves the rank bound. Since the product of the first $`m`$ primes is at least $`m!`$, the rank is $`O_E(1+\log(2|d|)/\log\log(3|d|))`$.

Packing balls of half the shortest lattice length now bounds the point count by a constant times
```math
\left(1+C_E'\sqrt{\frac{\log(2V)}{\log(2|d|)}}\right)^{
                  O_E(1+\log(2|d|)/\log\log(3|d|))}.
```
This is $`V^{o(1)}`$ uniformly. For $`\log(2|d|)\le\sqrt{\log(2V)}`$ take logarithms directly. Otherwise use $`\log\log(3|d|)\gg\log\log(3V)`$ and boundedness of $`x\log(1+C_E'/\sqrt x)`$ for $`0<x\le O_E(1)`$.

**Zero density.** Fix $`\eta=1/1000`$. Among nonprincipal primitive Dirichlet characters of conductor at most $`Q_0=C_E''V^4`$, at most $`O_E(V^{1/8})`$ have a zero in
```math
1-\eta\le\Re s\le1,\qquad |\Im s|\le 2\log^2(3V).            \tag{10}
```
Here and below constants can absorb bounded $`V`$. To prove this take $`X=\lceil V^{20}\rceil,\ Y=\lceil V^{24}\rceil`$. The error in truncating $`L(s,\chi)`$ at $`Y`$ is $`O(Q_0(1+|s|)Y^{-\Re s})`$ by periodic partial sums. Multiply the truncation by $`\sum_{m\le X}\mu(m)\chi(m)m^{-s}`$. At a zero in (10) the product is $`o(1)`$, even using the absolute bound $`O_\eta(X^\eta)`$ for the multiplier. Thus
```math
\sup_{s\text{ in }(10)}
     \left|\sum_{X<n\le XY}c_n\chi(n)n^{-s}\right|\ge 1/2,
 \qquad |c_n|\le\tau(n),
```
because the coefficients up to $`X`$ are those of the constant one. The $`c_n`$ are independent of the character.

On a dyadic block of length at most $`N`$ starting at $`N\ge X`$, for arbitrary coefficients $`a_n`$,
```math
\sum_{\chi}\left|\sum_n a_n\chi(n)\right|^2
               \ll (N+Q_0^4)\sum_n|a_n|^2 .                      \tag{11}
```
Indeed the character vectors have squared norms at most $`N+1`$, and the inner product of any two distinct ones is bounded by $`Q_0^2`$ since the product with the conjugate is nonprincipal and its period is at most $`Q_0^2`$. The Gram matrix row sum bound proves (11) by duality since there are $`O(Q_0^2)`$ characters.

Apply (11) with $`a_n=c_n n^{-s}`$ and with up to two logarithmic factors for differentiating once in each real coordinate. On (10) this costs
$`O(N^{2\eta}\log^{C}(3V))`$, using $`N\gg Q_0^4`$ and $`\sum_{n\le 2N}\tau(n)^2\ll N\log^3(2N)`$, the latter by domination by the fourfold divisor function. Applying the one-dimensional Sobolev bound in each variable on fixed-size rectangles covering (10) bounds the sum over characters of the squared suprema by the same estimate with a larger logarithmic power. The strip width $`\eta`$ is fixed. Summing the blocks by Cauchy–Schwarz gives $`O((XY)^{2\eta}\log^{C'}(3V))`$, which proves (10) since $`88\eta<1/8`$.

For every other nonprincipal primitive character in this range, and any $`\epsilon>0`$,
```math
|L(s,\chi)|+|L(s,\chi)^{-1}|\ll_{E,\epsilon} V^\epsilon
       \quad(\Re s\ge1-\eta/4,\ |\Im s|\le\log^2(3V)).             \tag{12}
```
For a proof choose the logarithm from the Euler product and center disks at $`1+\eta+i\tau`$ with $`|\tau|\le\log^2(3V)`$. The disk of radius $`7\eta/4`$ is zero-free by (10) and absolute Euler convergence. On it the real part of the logarithm is $`O(\log(3V))`$ from above by periodic summation. Borel–Carathéodory bounds the modulus of the logarithm on radius $`3\eta/2`$ by the same order, while on radius $`\eta/2`$ it is bounded. The three-circles theorem on radius $`5\eta/4`$ gives $`O((\log(3V))^\theta)`$ for a fixed $`\theta<1`$, proving (12) together with the ordinary Euler estimates farther right.

Consequently, among directions on the scale $`V`$, the split directions, the branch points and those having a character exceptional in (10) number $`O_{E,\epsilon}(V^{1/8+\epsilon})`$. This uses the multiplicity bound and the conductor estimate $`\operatorname{cond}(\chi_i)\le4|\Delta_i|\ll_E V^4`$. None of these directions is discarded from (5) beyond its stated omissions. They will be bounded directly.

## 5. Conductors in one variable

By linearity use $`Q(X)=X^l`$, $`0\le l\le4`$. Divide each $`K_{p,u}^l`$ by its angular mean. The product of the removed scalars is bounded and tends to one by (2). Denote the normalized local kernel by $`J_p(v,w)`$, and its two marginals by $`J_{1p}(v),J_{2p}(w)`$, integrating the other direction. They have angular mean one. Consider either
```math
H_p(v)=J_{1p}(v)
    \quad\text{or}\quad
        H_p(v)=J_p(v,w)/J_{2p}(w)
```
for a fixed rational second direction $`w`$ of length at most $`2V`$, with $`\Delta_2(w)\ne0`$. These choices both have mean one in $`v`$.

Uniformly in the other direction,
```math
H_p(v)=1+l g_p\varphi_1(v)
   +O\!\left(p^{-3/2}+p^{-1}\mathbf1_{p\mid\Delta_1(v)}
                   +p^{-1/2}\mathbf1_{p\mid F(v,w)}\right),         \tag{13}
```
where the last term is absent for the first choice. To check the conditional case even when $`p\mid\Delta_2(w)`$, in (7) first replace both $`U'`$'s by their values at $`D=0`$ with the corresponding single argument held fixed. Such a value exists since there are at most two incident directions over the residue field. The total error in $`V_p`$ is $`O(p^{-1/2}\mathbf1_{p\mid F})`$. The two one-variable terms are $`O(p^{-1})`$, and away from their respective branches are $`\gamma\eta_p(\varphi_i-1)`$. On taking the $`l`$-th power, cross terms cost $`O(p^{-2})`$ outside the displayed error. Integrating in $`v`$, the incidence error costs $`O(p^{-3/2})`$. Division by that integral cancels the term depending on $`w`$, proving (13). Integration in the second direction proves the marginal version. All factors and their reciprocals have uniform bounds by §2.

Let $`\Delta_j H_p`$ now denote the difference of the angular averages of $`H_p`$ on the cells modulo $`p^j`$ and $`p^{j-1}`$ of $`v`$, with level zero the whole space. These operators are unrelated to the discriminant symbols $`\Delta_i(v)`$. By §2, for $`j\ge2`$,
```math
|\Delta_j H_p|\ll p^{-j/3},\qquad |\Delta_1 H_p|\ll p^{-1/2}.
```
At primes outside the divisors of $`\Delta_1(v)`$ and, in the conditional case, $`F(v,w)`$, the entire residue cell satisfies (13) with error $`O(p^{-3/2})`$. Thus $`\Delta_1 H_p=l g_p\varphi_1(v)+O(p^{-3/2})`$ there and each higher difference is also $`O(p^{-3/2})`$.

Use the generating function
```math
\mathcal A_v(z)=\prod_{p\notin S}
      \left(1+\sum_{j\ge1}p^{-jz}\Delta_j H_p(v)\right)
       =\sum_{n\ge1} c_n(v)n^{-z}.                              \tag{14}
```
It converges absolutely for $`\Re z>1`$, with coefficients of level $`n`$ in the first direction, $`|c_n|\ll_\epsilon n^\epsilon`$. The latter bound follows by multiplying a fixed constant at most once per prime dividing $`n`$. The angular mean of $`c_n`$ is zero for $`n>1`$ by independence and the zero means of the differences. If all indicated discriminants and incidence values are nonzero, the series of local sums at $`z=0`$ converges absolutely for each $`u>0`$, giving $`\mathcal A_v(0)=\prod H_p(v)`$.

Suppose now $`v`$ is a direction in the scale $`V`$ outside the exceptional set in §4 and also with $`F(v,w)\ne0`$ in the conditional case. Put $`\sigma_0=\eta/8`$. Extract from (14)
```math
\left(\frac{L^S(1+u+z,\chi_1)}
                              {L^S(1+3u+z,\chi_1)}\right)^l .
```
For $`\Re z\ge-\sigma_0`$ the remaining local factors are
$`1+O(p^{-4/3})`$ outside the exceptional prime divisors in (13). In fact the first-order term is $`l g_p\varphi_1(v)p^{-z}`$. For $`2\le j\le5`$ use the $`O(p^{-3/2})`$ estimate and for $`j\ge6`$ the bound $`O(p^{-j/3})`$, both before multiplication by $`p^{-jz}`$. At each exceptional prime the remaining factor is bounded by an absolute constant and their product is $`O_\epsilon(V^\epsilon)`$ since all the nonzero integer values involved are $`O_E(V^8)`$. Consequently (12) gives
```math
|\mathcal A_v(z)|\ll_{E,S,\epsilon} V^\epsilon
       \quad(\Re z\ge-\sigma_0,\ |\Im z|\le\log^2(3V)),             \tag{15}
```
with holomorphy on that rectangle. At $`z=0`$ the bound $`O_\epsilon(V^\epsilon)`$ holds even for split or exceptional characters by the positive Euler comparison in (9), with no zero-free hypothesis. The marginal product evaluated on $`w`$ has the analogous bound in its own scale.

Take $`N=V^{1/40}`$, and
```math
b(x)=\frac1{2\pi i}\int_{(2)} e^{z^2}x^z\,\frac{dz}{z}.
```
Then for the good directions used in (15),
```math
\prod_p H_p(v)=
       \sum_{n\le N^2} c_n(v)b(N/n)
                  +O_{E,S,\epsilon}(V^\epsilon N^{-\sigma_0}).      \tag{16}
```
Here and below the products omit $`S`$. Inserting (14) into the integral and shifting to $`-\sigma_0`$ up to imaginary heights $`\log^2(3V)`$ crosses just the pole at $`z=0`$. The horizontal segments and initial tails are smaller than any fixed inverse power by the Gaussian and (15). For $`x<1`$ shifting to $`\tfrac12\log(1/x)`$ gives $`b(x)\ll\exp(-\log^2(x)/4)`$ for small $`x`$, so truncation at $`N^2`$ has the same negligible cost. Shifting left for $`x>1`$ gives $`b(x)=1+O(\exp(-\log^2(x)/4))`$ for large $`x`$. The function is bounded throughout.

## 6. Crossing both height poles

Use a smooth dyadic partition of the lengths on scales $`V,W\in\{1,2,4,\ldots\}`$ with support in $`(1/2,2)`$ after rescaling. One fixed smooth function works even at scale one since the lengths are at least one. Remove $`V^{2-2A}W^{2-2B}`$ from a box. Write $`P_V`$ for the remaining primitive sum in the first variable, normalized by $`V^{-2}`$ with signs identified, and $`P_\infty^v`$ for integration in rescaled real coordinates times $`1/(2\zeta(2))`$, with angular probability on the finite directions. The real dyadic cutoff and the power of the rescaled norm are in the test. Use $`P_W,P_\infty^w`$ in the second variable.

On a finite test of modulus $`n`$ in the first direction, with fixed auxiliary levels at $`S`$, the estimate of (29) of [`incidence-conductors.md`](incidence-conductors.md) is
```math
|P_V-P_\infty^v|\ll_{S,f} n^2 V^{-1/2}
```
in units of a bound on the rescaled test and first real derivatives. Indeed sum over primitive residue classes modulo $`n`$ times the fixed exceptional modulus, and use Möbius inversion on the common divisor prime to it. For each residue class and divisor $`d\ll V`$ the grid-sum error before normalization is $`O(1+V/(dn))`$ by comparison with cell integrals. Summing over $`O_{S,f}(n^2)`$ classes and extending the main term in $`d`$ gives the estimate and the stated primitive density.

Apply this estimate to the sum in (16), including all directions temporarily. The cost is $`O_{S,f,\epsilon}(N^{6+\epsilon}V^{-1/2})`$. In the integral only $`n=1`$ survives at the ordinary places, with multiplier $`b(N)=1+O_L(V^{-L})`$ for every fixed $`L`$. The exceptional directions of §4 and the at most two incident first directions for fixed rational $`w`$ cost
```math
O_\epsilon(V^{-2+1/8+\epsilon} N^{2+\epsilon})
```
for the finite sum, and the same bound suffices for their actual contributions when present by (15) at zero and the subsequent observation. The bound for the test and its derivatives is uniform for exponents in compact sets. We obtain for some fixed $`\delta_1>0`$ a saving $`O(V^{-\delta_1})`$ for replacing the normalized primitive average of the actual one-variable product by its main term. All omissions are as specified in §5. For example take $`\delta_1=10^{-6}`$ by choosing $`\epsilon`$ small in (16).

To detail the two-variable consequence, write $`M_{V,W}`$ for the box average with kernel $`\prod J_p`$ and the omissions of (5). In $`M_{\infty,W}`$ replace the first average by its main term and the kernel by $`\prod J_{2p}(w)`$, omitting only the branch points of the remaining rational variable. Define $`M_{V,\infty}`$ symmetrically, and $`M_{\infty,\infty}`$ with both main terms and kernel one. Every main term retains the same real and exceptional angular test in the indicated rescaled variables. The one-variable marginal calculation gives
```math
M_{V,\infty}-M_{\infty,\infty}=O(V^{-\delta_1}),\qquad
 M_{\infty,W}-M_{\infty,\infty}=O(W^{-\delta_1}).
```
If $`V\ge W`$, the conditional calculation in the first variable gives
```math
M_{V,W}-M_{\infty,W}=O_\epsilon(V^{-\delta_1}W^\epsilon),
```
using the bound on $`\prod J_{2p}(w)`$. If $`W>V`$ reverse the variables. Consequently
```math
M_{V,W}-M_{\infty,W}-M_{V,\infty}+M_{\infty,\infty}
                                =O((VW)^{-\delta_1/4}).
```
The estimate for large scales permits enlarging constants for finitely many small ones. The constants are independent of $`0<u\le u_0`$.

Restoring the dyadic powers, the mixed difference converges normally in a fixed neighborhood of $`A=B=1`$. A variable absent from a main term contributes a geometric sum $`1/(1-2^{2-2A})`$ or $`1/(1-2^{2-2B})`$, with at most the single indicated simple pole in a sufficiently small neighborhood. This proves the claimed uniform holomorphic bound after multiplication by $`(A-1)(B-1)`$. The double coefficient is contributed only by the constant term. For one direction the radial integral in the rescaled test at $`A=1`$ is $`\log 2`$ in logarithmic radius by the dyadic partition, canceling the geometric residue $`1/(2\log2)`$ up to the factor $`1/2`$. With real angle $`2\pi`$ and primitive density $`1/(2\zeta(2))`$, the result is $`\pi/(2\zeta(2))`$. Restore the removed product of moments to get (6).

The pole-cleared family is normal, and on the intersection with the original domain it converges to the asserted limit by §3. Uniqueness of holomorphic continuation gives the same limit locally uniformly on the neighborhood. In particular this argument controls the two residues simultaneously, including the terms where only one height is at its pole.

## 7. The simultaneous correction

For the polynomial in (4) we have proved the following iterated procedure. Start with an angular density with the unaltered ambient double residue at $`Q(X)=X`$. Form the nonnegative polynomial combination of its first four moments and the constant term. Its ambient mass tends to zero. Take its rational boundary limit in (5) with poles cleared as above. On the original domain the resulting series is exactly
```math
\sum_{v,w}^{\circ}
          \frac{f(v,w)}{L(v)^{2A}L(w)^{2B}},                      \tag{17}
```
with the two rational split conditions of the discriminant note and no incidence pairs. The sparse height estimate continues (17) normally to $`\Re A,\Re B>0`$. In fact the pole-cleared limit from §6 equals the pole-cleared (17) by uniqueness. This extends the **limit**, with no assumption of joint continuation of the prelimit series to small heights.

For example fix a Selmer level $`k`$ and use $`f_k`$ of §6 of the discriminant note, with its required exceptional set. At $`A=B=v>0`$ the series (17) is asymptotic as $`v\downarrow0`$ to
```math
\frac{d^2}{4R_E}
          \left(\frac{\pi}{2v}\right)^r
           |\operatorname{Sha}(E/\mathbb Q)[k]| .
```
This is the Gaussian calculation for (13) there with parameter $`2v`$ and no local correction to the weights. With constant test one the same expression holds with torsor factor one. Here $`d`$ is the rational torsion order, $`r>0`$ the rank and $`R_E`$ the regulator of $`h=2\widehat h`$. The meromorphic strip above uses a fixed $`S,f`$ and makes no assertion of uniformity in their levels.

Thus vanishing ambient norm is compatible with a nonzero leading rational double-split mass, even though the unmodified density retains the full double pole. The norm control alone cannot be transferred to that rational restriction. Also (1) divides by the local angular means of the reflected kernel. Their absolute product, compared with the original height means, is a different datum. Recovering (17) by these moments does not evaluate independently the comparison (20) of the height law.

## 8. Mixed monomials with the marginal laws

The same conclusions (5)–(6) hold for any fixed polynomial in $`K_u,K_{1,u},K_{2,u}`$, where $`K_{i,u}`$ is the product of the $`i`$-th marginal densities of $`K_{p,u}`$. At unbranched rational directions $`K_{i,u}\to1+2s_i`$. Indeed integrating (8) in the other variable gives its one-variable analogue with error $`O(p^{-3/2}+p^{-1}\mathbf1_{p\mid\Delta_i})`$, proving the assertion as in (9).

For a monomial $`K_u^l K_{1,u}^m K_{2,u}^n`$ take local angular means of the complete monomial for the scalar normalization in §5. These means are $`1+O_{l,m,n}(p^{-2}(1-t)^2)`$ by (8) and the exact vanishing of each first centered moment. The oscillation estimates persist by boundedness of the finitely many powers. In (13) replace $`l`$ by $`l+m`$ in the first direction, since the $`K_{2,u}^n`$ factor is constant in that direction and disappears upon conditional normalization. In the marginal case integration drops the first-order term depending on $`w`$ by the same Hasse estimate and normalizes away the constant. For the opposite direction use $`l+n`$. The proof of (15) is unchanged except for the fixed exponent of the extracted $`L`$-ratio. This proves the stated continuation and limiting assertion.

In particular the centered expression
```math
B_u=\frac{K_u-K_{1,u}-K_{2,u}+1}{4}
```
has both conditional means zero. At rational pairs $`B_u`$ and its nonnegative square tend to $`s_1(v)s_2(w)`$. Both give (17) as a limit of height series. The cancellation in the two conditional means is exact for every sufficiently small $`u>0`$.
