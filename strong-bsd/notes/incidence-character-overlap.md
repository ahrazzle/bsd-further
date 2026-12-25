# Overlap of quadratic twist masses and the field of the four constituents

This gives a quantitative distinction between **actual** rational curves and a formal rescaling of arithmetic weights. The normalized rank-zero or rank-one twist masses of curves in distinct rational isogeny classes become mutually singular in a common progression. We give an upper bound for all fixed weighted geometric means. In the four-curve example it yields an upper bound for fourth roots of genuine rank-four leading coefficients over one fixed field. A lattice calculation accounts for the regulator and the Tate–Shafarevich group in that comparison.

We assume the uniform progression estimate of [`progression.md`](progression.md) and its stated inputs, modularity, the ordinary Rankin–Selberg residue calculation and the rational isogeny criterion of Faltings. For the arithmetic masses use rank equality, finiteness and the rank-zero and rank-one leading formulas as in [`incidence-character-derivative.md`](incidence-character-derivative.md). We use the finite pairings and isogeny comparison of its §7 and [`cassels-same-twist.md`](cassels-same-twist.md). As before, the results relying on the pinned papers are conditional. The overlap proof needs no elliptic RH or higher-rank leading formula.

## 1. An upper bound for weighted geometric means

Let $`J_1,\ldots,J_l`$ be rational elliptic curves. Fix $`H`$ divisible by 24 and all conductors, enlarging it so $`24N_{J_i}\mid H`$ for every $`i`$, and write $`S`$ for its prime support. Fix $`\sigma=\pm1`$, a nonnegative smooth $`\phi`$ of integral one supported in $`(1,2)`$, and take
```math
m>0\ \text{squarefree},\quad m\equiv\sigma\bmod H,
            \qquad t=\sigma m,\quad
            (-1)^{e_i}=\sigma w_{J_i},\quad e_i\in\{0,1\}.
```
Write $`J_{i,t}=J_i^{(t)}`$ and put
```math
W(J/F)=\frac{R(J/F)\#\operatorname{Sha}(J/F)}{\#J(F)_{\rm tors}^2},
      \qquad
  U_i(m)={\bf1}_{\operatorname{rank}J_{i,t}(\mathbb Q)=e_i}
       \frac{W(J_{i,t}/\mathbb Q)}{\sqrt m}
                           \prod_{p\mid m}\#J_i[2](\mathbb F_p).
```
Here $`R`$ uses full logarithmic $`x`$-heights summed over the field, with $`R=1`$ at rank zero. This $`W`$ includes the torsion denominator, with **no** field discriminant factor. Normalize $`\phi(m/X)U_i(m)`$ to a probability $`\nu_i(m)`$. The normalizing sum is asymptotic to a positive constant times $`X(\log X)^{e_i}`$ by (1) and (5) of the derivative note at the empty test.

For fixed $`b_i>0,\ \sum_i b_i=1`$, put $`b_{\mathcal I}=\sum_{i\in\mathcal I}b_i`$ for each rational isogeny class. Then
```math
\boxed{\displaystyle
   \sum_m\prod_i\nu_i(m)^{b_i}
       \ll\left(\frac{\log\log X}{\log X}\right)^\Delta,\qquad
     \Delta=\frac{1-\sum_{\mathcal I}b_{\mathcal I}^2}{2}.}           \tag{1}
```
The implied constants may depend on the fixed curves, weights, $`H,\phi`$. In particular the Hellinger affinity for two nonisogenous curves has exponent $`1/4`$. Their total variation distance tends to one since the sum of the smaller mass at each index is at most the affinity. For isogenous curves the two normalized laws agree exactly wherever defined, by equal $`L`$-functions and (1) of the derivative note. Thus we may combine isogenous curves in proving (1).

## 2. A uniform formula for polynomial tests

Write $`T=\log X`$, $`Y>1`$ to be chosen later and $`\xi_p=(t/p)`$ outside $`S`$. Let $`a_{i,p}=p+1-\#J_i(\mathbb F_p)`$. Start with the squarefree law
```math
\rho_{0,p}(0)=1/(p+1),\qquad \rho_{0,p}(\pm1)=p/(2(p+1)).
```
For $`p\le Y,\ p\notin S`$ and small real $`v`$ define the probability $`\rho_{i,p,v}`$ proportional to
```math
\frac{\rho_{0,p}(\xi)}
          {1-p^{-1-v}a_{i,p}\xi+p^{-1-2v}\xi^2},
                      \qquad \xi\in\{0,\pm1\}.
```
Write $`\rho_{i,p}=\rho_{i,p,0}`$, $`\mathbb E_i`$ for expectation under their independent product, and
```math
G_i=\sum_{p\le Y,\ p\notin S}
                       \left.\partial_v\log\rho_{i,p,v}(\xi_p)\right|_{v=0}.
```
Each summand has mean zero under $`\mathbb E_i`$ and is $`O((\log p)/\sqrt p)`$ by Hasse. Thus
```math
\|G_i\|_{2,i}\ll\log(2Y)              \tag{2}
```
using Chebyshev and partial summation.

For any polynomial $`Q`$ in these signs expanded into monomials $`\xi(n)=\prod_{p^j\parallel n}\xi_p^j`$ with $`n\le X^{1/50}`$ and coefficient sum in absolute value at most $`X^{1/50}`$,
```math
\sum_m \nu_i(m) Q
            =\mathbb E_i Q+
                   \frac{e_i}{T+c_i}\mathbb E_i[QG_i]+O(X^{-c})      \tag{3}
```
for some fixed $`c>0`$, with $`c_i`$ independent of the tested primes. To check this apply the progression estimate to each monomial with modulus $`H\operatorname{rad}(n)`$ as in (4) of [`incidence-character-cancellation.md`](incidence-character-cancellation.md). At each marked prime the zero sign contributes zero to a positive exponent and the two unit signs give the displayed reciprocal factors. Dividing by the empty diagonal at spectral variable $`v`$ gives exactly $`\prod_{p\mid n}\mathbb E_{\rho_{i,p,v}}\xi_p^{v_p(n)}`$. On the odd-sign progression the derivative of this factor is $`\mathbb E_i[\xi(n)G_i]`$. The derivative of the remaining empty diagonal gives $`T+c_i`$ times that diagonal at zero, as in (5) of the derivative note and including the logarithmic derivative of the empty Euler product. Before division by $`T+c_i`$ the error per monomial after scaling by $`X`$ is $`O(X^{-1/6+\varepsilon} n^{4/3})`$. The empty mass has the analogous error at $`n=1`$. This proves (3), using for instance $`Y\le X`$ in (2) in the application below.

## 3. The product bound

Use henceforth distinct isogeny classes and abbreviate $`\rho_p^*=\prod_i\rho_{i,p}^{b_i}`$, viewed as an unnormalized mass on three symbols. Put
```math
h_p=\sum_{\xi=0,\pm1}\rho_p^*(\xi),\qquad
         H_Y=\prod_{p\le Y,\ p\notin S}h_p .
```
Then
```math
h_p=1-\frac1{2p^2}\sum_{i<j}b_i b_j(a_{i,p}-a_{j,p})^2
                               +O(p^{-3/2}).                         \tag{4}
```
Indeed $`\rho_{i,p}/\rho_{0,p}=1+a_{i,p}\xi/p+O(p^{-1})`$. In the weighted product expansion the first-order deviations have zero total mean exactly by normalization. The quadratic term is minus one half the weighted variance of the linear terms. Now $`\mathbb E_{\rho_{0,p}}\xi^2=p/(p+1)`$, giving (4).

For the estimates on the traces we spell out the sign of the cross-term bound. One has
```math
\sum_{p\le Y,\ p\notin S}\frac{a_{i,p}^2}{p^2}
       =\log\log Y+O(1),\qquad
  \sum_{p\le Y,\ p\notin S}\frac{a_{i,p}a_{j,p}}{p^2}\le O(1)
                        \quad (i\ne j).                             \tag{5}
```
For the second bound only an upper bound is asserted. Remove coefficients supported at multiples of the primes of $`S`$ from the modular forms by the usual finite linear combinations of the forms at $`z,pz,p^2z`$, using their Euler recurrences. The remaining forms are cusp forms at a fixed common level and are orthogonal for different classes by self-adjointness of a good Hecke operator on which their eigenvalues differ. Such a prime outside $`S`$ exists by the isogeny criterion. Rankin–Selberg unfolding as in §3 of [`prime-spectrum.md`](prime-spectrum.md) gives a simple pole for the diagonal and no pole for the cross series
```math
\sum_{(n,\prod_{p\in S}p)=1}
                            \frac{a_{i,n}a_{j,n}}{n^{2+u}}
                                    \quad (u\downarrow0).
```
For $`u>0`$ its good local factor is $`1-p^{-2-2u}`$ divided by the product of $`1-\alpha\beta p^{-1-u}`$ for the two unit-normalized roots of each form. These factors are positive by conjugate pairing. Logarithms therefore give the Abel versions of (5) with $`1/u`$ in place of $`\log Y`$, since higher powers contribute $`O(1)`$. Even a zero of the cross series at the edge would only decrease its logarithm. Taking $`u=1/\log Y`$ gives (5), by Hasse and $`\sum_p p^{-1}|p^{-u}-{\bf1}_{p\le Y}|\ll1`$ by Chebyshev and partial summation. It follows from (4) that
```math
H_Y\ll (\log Y)^{-\Delta}.                  \tag{6}
```

## 4. Passing to a growing family of primes

For $`T=\log X`$ choose $`k=\lceil D_0\log T\rceil`$ with $`D_0`$ sufficiently large and $`Y=X^{1/(400k)}`$. Define
```math
S_i=\sum_{p\le Y,\ p\notin S}
                           \log\frac{\rho_p^*(\xi_p)}{\rho_{i,p}(\xi_p)} .
```
Then $`\sum b_i S_i=0`$ at every index and $`\mathbb E_i e^{S_i}=H_Y`$. Each summand is $`O(p^{-1/2})`$, has $`\mathbb E_i`$-mean $`O(1/p)`$ and squared expectation $`O(1/p)`$, by the expansion used in (4). Here and below constants are independent of $`D_0`$. Thus
```math
\begin{split}
       \mathbb E_i e^{4|S_i|}&\ll(\log Y)^C,\\
       \|S_i\|_{4k,i}&\ll \log\log(3Y)+\sqrt{k\log\log(3Y)} .
 \end{split}                                                        \tag{7}
```
For instance, subtract each mean and use the Gaussian exponential bound for a sum of independent bounded variables, with variance proxy $`O(\sum_{p\le Y}1/p)`$. Also
```math
|\mathbb E_i[G_i e^{S_i}]|\ll H_Y\log(2Y).          \tag{8}
```
Indeed tilting by $`e^{S_i}`$ gives the normalized product law $`\rho_p^*/h_p`$, locally within $`O(p^{-1/2})`$ in total variation of $`\rho_{i,p}`$. The centered derivative summands of (2) therefore have tilted means $`O((\log p)/p)`$. This is the bound that controls the rank-one first-moment correction.

Use $`P(y)=\sum_{j=0}^{2k}y^j/j!`$. This is positive for real $`y`$, by the Taylor remainder when $`y<0`$. It satisfies
```math
|P(y)-e^y|\le2^{-2k}e^{2|y|}.
```
On $`|y|\le k/10`$ the relative error is $`O(e^{-k})`$. The polynomials $`P(S_i)`$ and $`S_i^{2k}`$ are admissible in (3). Indeed any function on the three symbols is quadratic in the sign, with bounded interpolation matrix. Thus the absolute coefficient sum of $`S_i`$ is $`O(\sqrt Y)`$, and after expansion the largest index is at most $`Y^{4k}=X^{1/100}`$, with coefficient norm at most $`(1+C\sqrt Y)^{2k}\le X^{1/50}`$.

For any desired fixed $`B>0`$, take $`D_0`$ large enough in terms of $`B`$ and the fixed curves and weights. By (2)–(3) and (7)–(8),
```math
\begin{split}
       \sum_m\nu_i(m) P(S_i)
          &\le H_Y(1+O(1/k))+O(T^{-B}),\\
       \nu_i\{|S_i|>k/10\}&\ll T^{-B}.                               \tag{9}
 \end{split}
```
For the first line the cost of the Taylor error in the model is $`O(2^{-2k}(\log Y)^C)`$, including the derivative correction by Cauchy–Schwarz and (2). The correction on the actual exponential is $`O(H_Y\log Y/T)`$ by (8). For the second line apply (3) to $`S_i^{2k}`$, bound the derivative by (2) and its $`4k`$-moment, and divide by $`(k/10)^{2k}`$. The resulting bound from (7) is at most $`(C'/\sqrt{D_0})^{2k}`$ for large $`X`$, plus a power saving in $`X`$.

On the set where every $`|S_i|\le k/10`$, the product $`\prod P(S_i)^{b_i}`$ is $`1+O(e^{-k})`$. Hölder's inequality therefore bounds the overlap there by
```math
(1+O(e^{-k}))\prod_i
                    \left(\sum_m \nu_i(m)P(S_i)\right)^{b_i}.
```
For an exceptional set of the $`i`$-th test, Hölder costs at most its $`\nu_i`$-probability raised to $`b_i`$. Using (9) with $`B\min b_i>2`$, followed by (6), gives (1) since $`\log Y\asymp\log X/\log\log X`$.

This proves a consequence about the normalization issue. If two actual curves have normalized twist laws with affinity bounded away from zero along a subsequence on one common progression, the curves are isogenous. Hence the absolute arithmetic quantities $`\Omega_J^+(\prod c_p(J))W(J/\mathbb Q)`$ agree by isogeny invariance with finite Sha. This identifies the arithmetic quantity **among actual curves** from the laws, even though multiplying all formal input weights by one constant leaves every normalized test unchanged. It does not prove that this quantity equals the analytic leading coefficient.

## 5. The four-curve specialization

Let
```math
\begin{gathered}
    E:y^2=x(x-10)(x-17),\qquad D=15121,\qquad
       (d_1,d_2,d_3,d_4)=(1,D,-3,-3D),\\
      J_i=E^{(d_i)},\qquad F=\mathbb Q(\sqrt D),\quad
      L=F(\sqrt{-3}).
 \end{gathered}
```
Use [`cassels-four.md`](cassels-four.md) and its rational inputs. All four signs are even, and the curves are pairwise nonisogenous, for example by the distinct conductors $`19040\,d_i^2`$. Indeed the new odd primes are of good reduction for $`E`$ and ramify in the twisting character, with exponent two on the twist. At each old prime the character is unramified or split, so its conductor exponent is unchanged. In §1 take $`H`$ divisible also by 11. For either $`\sigma`$ all $`e_i=e=(1-\sigma)/2`$. Call $`m`$ admissible if it is in the stated squarefree progression and each rational rank is $`e`$. This is exactly the support of the product of the four masses. Under the separate Goldfeld density input, the other indices have density zero in the progression, by applying it to the four fixed curves.

Let $`J=E^{(t)}`$, $`t=\sigma m`$, and put
```math
k_m=\#\{p\mid m:\ p\text{ does not split completely in }L\},\qquad
                           b_L(m)=4^{\omega(m)}2^{-k_m}.
```
For every such $`m`$ the arithmetic mass satisfies
```math
\boxed{\displaystyle
     W(J/L)=2^{16+4k_m}\prod_{i=1}^4 W(J_{i,t}/\mathbb Q).}          \tag{10}
```
This equality is independent of the ranks, assuming finiteness. We check the local factors.

For any quadratic extension $`M'/M`$ and the two twist partners $`A,A'`$ over $`M`$, the argument of §7 of the derivative note gives
```math
W(A/M')=2^{\Delta_{M'/M}}W(A/M)W(A'/M),
 \quad
 \Delta_{M'/M}=\sum_v\dim_{\mathbb F_2}
                      A(M_v)/N A(M'_v).
```
Use all places above $`v`$ in the norm. The same proof works over $`M`$, by the intersection of the two local Kummer images being the local norm image modulo doubles, and the strict versus relaxed Selmer calculation of [`cassels-tower.md`](cassels-tower.md). For clarity, if $`\alpha,\beta`$ are the orders of the two point cokernels, $`u=\#A(M)[2]`$ and $`n=\operatorname{rank}A(M')`$, then $`\alpha\beta=2^n u^2`$, and the Sha ratio is $`2^{\Delta_{M'/M}}\alpha/\beta`$. The index of the free point image, the rank factor $`2^n`$ in the regulator, and all three torsion orders cancel as in the derivative note.

Apply this formula twice over the rationals with quadratic field $`F`$, to $`J`$ and $`J^{(-3)}`$, then over $`F`$ with extension $`L`$. At every split place the exponent is zero. An unramified quadratic extension gives a surjective norm on connected integral points, by the finite-field norm on the connected group and surjectivity of the residue trace on the formal filtration, also at two. For the first assertion use Lang's theorem to kill $`H^1`$ over the finite field and cyclic cohomology of the finite group of points. Thus at a nonsplit unramified place with constant component group of exponent two the norm codimension is its binary dimension. At a ramified odd good prime the norm on reductions is doubling and the formal group is uniquely 2-divisible. Its codimension here is two by full rational two-torsion.

* In each step over the rationals all fixed exceptional places other than $`D`$ split in $`F`$, including 3 and the real place. At $`D`$ each contributes two. A moving prime $`p\mid m`$ contributes two to each step if inert in $`F`$. Indeed its fiber is $`I_0^*`$ with four rational components, by the good ramified twist and full rational two-torsion.
* In $`L/F`$ the fixed contribution is twice the sum for $`\mathbb Q(\sqrt{-3})/\mathbb Q`$ on $`E`$. At infinity, 2, 3, 5, 7 and 17 the respective codimensions are $`1,1,2,1,0,1`$. The value at infinity uses two real components. At two the original type is III and at $`5,7,17`$ it is $`I_2`$, all with component group of order two by [`cassels-full-analytic.md`](cassels-full-analytic.md) §1. The extension is unramified nonsplit at $`2,5,17`$ and split at 7. The prime $`D`$ splits in the $`-3`$ direction. The fixed contribution to this step is therefore twelve.
* At a moving prime inert in $`F`$, the $`-3`$ direction splits over the unramified quadratic completion. A moving prime split in $`F`$ but inert in the $`-3`$ direction contributes two at each of its two places. Fully split primes contribute zero.

Thus the total exponent is $`2+2+12+4k_m`$ as asserted. The list uses $`D\equiv1\bmod 8`$ and the quadratic residue of $`D`$ at $`3,5,7,17`$.

## 6. The actual field coefficient and its mean

For admissible $`m`$ the curve $`J/L`$ has analytic and algebraic rank $`4e`$. Put $`V_i^\sigma=\Omega_{J_i}^\sigma\prod_p c_p(J_i)`$, with full real or anti-invariant periods as in the derivative note. Artin factorization and the rational low-rank formulas give
```math
\begin{split}
  \frac{L^{(4e)}(J/L,1)}{(4e)!}
     &=\left(\prod_i V_i^\sigma\right)\prod_i U_i(m)\\
     &=\left(\prod_i V_i^\sigma\right)
                   \frac{b_L(m)^4}{2^{16}m^2}\,W(J/L)
        =\Omega_{J/L}\!\left(\prod_v c_v(J/L)\right)W(J/L).         \tag{11}
 \end{split}
```
For the second equality use (10), with local factor four at each moving prime in each rational mass. Here $`\Omega_{J/L}`$ includes the inverse square root of the field discriminant and the component product is finite.

We verify the last equality directly. The fixed rational Tamagawa products in order are $`16,64,64,256`$. At the original bad primes the component numbers two persist under unramified twisting. At two the explicit models $`y^2=x(x-10d_i)(x-17d_i)`$ have discriminant valuation six and remain type III by the substitution $`y=y'+x`$ used in the full analytic note, since $`d_i\equiv1\bmod4`$. At each newly ramified odd prime one gets four components. Over $`L`$ the fixed product is $`2^{10}`$, from two places over each of $`2,5,17`$ and four over 7. The moving prime contribution is $`4^4`$ at fully split primes and $`4^2`$ at all other primes of $`m`$, hence $`b_L(m)^4`$. The finite ratio is $`2^{-14}b_L(m)^4`$.

The minimal differential on the explicit twist model remains minimal over $`L`$. At the ramified primes $`3,D`$ the curve $`J`$ has good reduction, and elsewhere the extension is unramified. Its complex period area is $`\operatorname{Area}(\Lambda_E)/m`$, with $`\operatorname{Area}(\Lambda_E)=\Omega_E^+\Omega_E^-/4`$ by the rectangular period lattice. There are two complex places and $`\sqrt{|\Delta_L|}=3D`$ by conductor-discriminant. Thus
```math
\Omega_{J/L}=\frac{(\Omega_E^+\Omega_E^-)^2}{12D m^2},
                 \qquad
    \prod_i\Omega_{J_i}^\sigma=\frac{(\Omega_E^+\Omega_E^-)^2}{3D}.
```
The second formula follows by the positive and negative twist scalings on the explicit minimal models. The period ratio is $`1/(4m^2)`$. This proves (11).

Take equal weights $`1/4`$ in (1). After removing the four normalizing sums we obtain
```math
\boxed{\displaystyle
   \sum_{m\ {\rm admissible}}\phi(m/X)
          \frac{b_L(m)}{\sqrt m}\,W(J/L)^{1/4}
           \ll X(\log X)^{\,e-3/8}(\log\log X)^{3/8}.}              \tag{12}
```
Equivalently, multiply the summand by the fixed constant $`(\prod_i V_i^\sigma)^{1/4}/16`$ to get the fourth root of the actual leading coefficient in (11). The rank-four case is $`\sigma=-1,\ e=1`$. In rank zero the bound is $`o(X)`$. No assertion of a matching lower bound is made.

## 7. The rational lattice inside the moving rank-four field

Suppose $`e=1`$ and $`m`$ is admissible and sufficiently large. Then all four rational torsion orders and the field torsion order are four. For the field, use a sufficiently large prime $`p\mid m`$. The extension is unramified at $`p`$ and the ramified quadratic twist has an inertia element acting by negation on all prime-to-$`p`$ torsion. Thus fixed prime-to-$`p`$ torsion is killed by two. Torsion at $`p`$ is excluded by reduction at a place over 11, of bounded residue degree and good reduction. Such a large prime divisor always exists eventually since $`m`$ is squarefree. The rational partners embed over $`L`$.

Let $`M=J(L)/J(L)_{\rm tors}`$, and $`M_0`$ be the image of the four free rational lattices, with index $`I`$. We obtain the following formulas without assumptions on the distribution of point classes.
```math
\begin{gathered}
      I\le16,\qquad I\le8\quad\text{if no prime of }m
                                      \text{ splits completely in } L,\\
      R(J/L)=4^4 I^{-2}\prod_i R(J_{i,t}/\mathbb Q),\\
   \#\operatorname{Sha}(J/L)=16^{\,k_m-1} I^2
                            \prod_i\#\operatorname{Sha}(J_{i,t}/\mathbb Q).
                                                                    \tag{13}
 \end{gathered}
```
The last two equalities follow by orthogonality of the four characters, multiplication by four of the heights, and (10). In particular the index cancels from the mean (12).

### 7.1. Testing the elementary two-part

Choose a free generator $`P_i`$ on each rational twist. Use the common pair of square classes $`x,x-10d_i t`$ on $`J_{i,t}`$ in the notation of [`cassels-four.md`](cassels-four.md). At a fixed $`p_0\mid m`$ the two torsion classes
```math
(170,-10d_i t),\qquad (10d_i t,-70)
```
have independent valuation pairs. Add a unique rational torsion point to $`P_i`$ so its Kummer pair $`y_i`$ is unramified at $`p_0`$. Let $`x_i`$ be the image of $`y_i`$ in the quotient of rational square-class pairs by the pairs supported on $`\langle D,-3\rangle`$ in both coordinates. We use additive notation in this binary vector space. Then
```math
(M/M_0)[2]\simeq
             \{v\in\mathbb F_2^4:\ \textstyle\sum_i v_i x_i=0\}.       \tag{14}
```
Indeed doubling identifies the group on the left with the parity sums in $`M_0/2M_0`$ divisible by two in $`M`$. Over $`L`$ the four Kummer pairs restrict using the common two-torsion. A parity sum is divisible in the free lattice exactly when its Kummer class is a torsion class. At $`p_0`$ the extension is unramified, so only the zero torsion class has unramified valuations. The kernel of restriction of a rational square class to $`L`$ is exactly $`\langle D,-3\rangle`$, proving (14).

We have $`x_1,x_3\ne0`$. To see it, if $`x_i=0`$ then $`y_i`$ is supported on $`D,-3`$. A good prime among $`3,D`$ forces its corresponding valuations zero. If $`3\mid d_i`$, use that $`D`$ is square at 3, and $`t\equiv1\bmod 3`$. The local torsion classes on the twist by $`-3`$ span its entire two-dimensional local Kummer space by their independent valuations. Subtracting the torsion combination matching the proposed $`-3`$ powers leaves that combination of the original torsion classes $`(170,-10t),(10t,-70)`$. These have independent local unit bits at 3. The remaining unramified class in the twisted plane must be zero, so the $`-3`$ exponents also vanish. Thus at $`i=1,3`$ the pair $`y_i`$ would be trivial, impossible for a free generator. At $`i=2,4`$ a zero $`x_i`$ requires a pair of powers of $`D`$ alone. Even this is impossible if a moving prime is inert in $`F`$, since the local torsion plane at that prime has zero unramified intersection.

### 7.2. The possible order-four classes

Multiplication by four takes $`M`$ to $`M_0`$, by summing the four undivided character projectors on actual points. Let $`v`$ be a vector in $`2(M/M_0)`$ under (14), so for a representative $`P\in J(L)`$,
```math
4P=\sum n_i P_i+\text{torsion},
                                    \qquad v_i=n_i\bmod 2 .
```
For every pair $`i,j`$ we have the stronger condition
```math
v_i y_i+v_j y_j \text{ is supported on }
             \langle d_i d_j\rangle \text{ in both coordinates}.    \tag{15}
```
Indeed take the nonidentity element $`\tau`$ of $`\operatorname{Gal}(L/\mathbb Q)`$ on which the two characters agree, with common value $`\epsilon`$. Exactly these two characters have value $`\epsilon`$. The point $`P+\epsilon\tau P`$ has eigenvalue $`\epsilon`$ under $`\tau`$. After twisting by $`d_i`$ it is defined over $`\mathbb Q(\sqrt{d_i d_j})`$, the fixed field of $`\tau`$. In its free point lattice its double equals $`n_iP_i+n_jP_j`$, by the fourfold identity. The difference is a torsion point, necessarily from the common rational two-torsion. At $`p_0`$ the same valuation argument makes that torsion correction zero in the Kummer test. Restriction of the two rational pairs to this quadratic field therefore gives sum zero. This proves (15).

In the quotient, (15) says all $`v_i x_i`$ agree. If their common value is zero then $`v_1=v_3=0`$ by §7.1. Comparing any other index with 1 and with 3 in (15) forces its contribution to be zero since the two supporting quadratic lines are distinct. Each $`y_i`$ is nonzero, so $`v=0`$. If the common value is nonzero then $`v=(1,1,1,1)`$ and all $`x_i`$ equal the same nonzero class. Thus $`\#2(M/M_0)\le2`$ while (14) gives $`\#(M/M_0)[2]\le8`$. This proves $`I\le16`$, with $`I\le8`$ unless all four images coincide and are nonzero.

In fact nonzero $`v`$ would imply that one nonzero rational pair occurs as a point class on **all four** twists. By (15) write $`y_i=y_1+(d_i^{b_i},d_i^{c_i})`$ for $`i=2,3,4`$. Comparing indices 2 and 3, then 2 and 4, forces the same $`(b_i,c_i)=(b,c)`$ by independence of the respective quadratic characters. Adding to all four generators the same torsion combination with valuation pair $`(b,c)`$ at $`p_0`$ makes their classes literally equal over $`\mathbb Q`$. This common class stays nontrivial since the free generators have not changed.

At any moving prime not completely split in $`L`$ two of the local torsion planes of the ramified twists differ by twisting by a nonsquare unit. Their intersection is zero. Indeed the two valuation maps are bijective and the local torsion representatives of a valuation pair change by that nonsquare in precisely the indicated coordinates. Thus the common class must localize to zero there. If no moving prime splits completely, this class belongs to both original two-Selmer spaces of $`E`$ and $`E^{(-3)}`$. At the fixed places $`t`$ is locally square except possibly at infinity, where both signs are still represented among the four curves. At all other places the original local tests are good unramified tests. The intersection of these original two-Selmer spaces is zero. By §1 of the four-curve note the latter space is generated by $`(170,30),(-30,-70)`$, and no nonzero combination is unramified at 3, a good prime of $`E`$. This contradiction proves the additional bound in (13).

## 8. Scope

Equations (10)–(13) use a family where the rational constituents have small rank, including four rational rank-one constituents in the rank-four case. For the original $`E/L`$ itself, the untwisted constituents include both rank-two curves $`E`$ and $`E^{(-3D)}`$. Neither (1) nor this moving-family computation identifies their higher-rank rational leading coefficients with their regulator and Tate–Shafarevich factors.

The companion script [`incidence-character-overlap-check.py`](../checks/incidence-character-overlap-check.py) checks the local expansion in (4), the fixed symbols and norm factors, the identity of the moving exponents, and the binary projection constraints in §7. The projection checks are finite algebra tests and make no rank prediction for specific twists.
