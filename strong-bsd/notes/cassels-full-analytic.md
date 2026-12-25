# The real coefficient over a quadratic field with an order-four pair

Interval calculation, pending independent review. Take
```math
E:y^2=x(x-10)(x-17),\quad D=4822161,\quad K=\mathbb Q(\sqrt D).
```
The arithmetic calculations in [`cassels-full-two.md`](cassels-full-two.md) §5 and [`cassels-full-pair.md`](cassels-full-pair.md) give rank two over both fields, trivial two-primary Sha over $`\mathbb Q`$ and $`(\mathbb Z/4)^2`$ over $`K`$. Here I obtain analytic rank two over both fields. For $`F=\mathbb Q,K`$, define
```math
B_F=\frac{L''(E/F,1)\#E(F)_{\rm tors}^2}
                        {2\Omega_F R_F P_F}.
```
Use the full period including the inverse square root of the field discriminant, the regulator for the full logarithmic $`x`$-height summed over the field, and the finite Tamagawa product. The computations give
```math
|B_{\mathbb Q}-1|<10^{-49},\qquad
                |B_K-16|<4.1\cdot10^{-44}.                        \tag{1}
```
I use modularity, the weight-two newform and Atkin–Lehner identities, and the established implication that nonzero central value for a rational elliptic curve forces rank zero. The last implication is used **only** for exact vanishing at the center on $`E`$. Neither interval proves equality or determines the odd part of Sha. There is no input of a positive-rank leading term formula.

## 1. Conductor and Fourier coefficients

The model has discriminant $`16(10\cdot17\cdot7)^2`$, valuation six at 2, and valuation two at $`5,7,17`$. It is minimal. The odd bad fibers are multiplicative of type $`I_2`$, with Tamagawa number two. At 2 substitute $`y=y'+x`$. The new coefficients have $`a_1=2,a_2=-28,a_3=0,a_4=170,a_6=0`$. The cubic reduces to a cusp and $`v_2(b_8)=2`$, giving type III by Tate's algorithm, with two components and conductor exponent five by the conductor formula. Thus $`N=19040`$, $`P_{\mathbb Q}=16`$.

Write $`f(z)=\sum_{m\ge1}a_m e^{2\pi i m z}`$ for the associated normalized form. The program counts
```math
a_p=-\sum_{x\bmod p}(x(x-10)(x-17)/p)
```
at every odd prime through $`20N`$, using forward differences starting with $`0,144,-48,6`$ and a table of quadratic residues. At the odd bad primes this also gives the multiplicative coefficient. All three are $`-1`$. Even coefficients vanish. For composite odd $`m`$ the Hecke recursion at the least prime factor suffices. The bound $`|a_m|\le\tau(m)\sqrt m\le2m`$ follows from the Euler roots.

At $`z=i/\sqrt N`$ the interval for $`f(z)`$ is centered near $`-11.430496`$, strictly negative. Since the Fricke involution at this fixed point acts by a factor $`-1`$ in weight two, the Fricke eigenvalue is $`-1`$ and the functional equation has positive sign. For every exact divisor $`Q`$ of $`N`$ divisible by 32 the Atkin–Lehner eigenvalue is
```math
\lambda_Q=-\prod_{p\in\{5,7,17\},\,p\nmid Q}(-a_p)=-1 .
```
Only these exact divisors occur in §3.

## 2. The rational second derivative

Nonvanishing at one would contradict the rank calculation by the rank-zero implication stated above. So $`L(E,1)=0`$ exactly; even sign disposes of the first derivative. Put $`h=2\pi/\sqrt N`$,
```math
J(x)=\tfrac12\int_x^\infty e^{-t}\log^2(t/x)\,dt .
```
Splitting the completed integral at the fixed point and differentiating twice gives
```math
\frac{L''(E,1)}2=2\sum_{m\ge1}\frac{a_m}m J(hm).
```
The lower derivatives vanish, so the normalizing gamma and conductor factors cancel. For the program use
```math
J(x)=\frac12(\gamma_{\rm Euler}+\log x)^2+\frac{\pi^2}{12}
                         +\sum_{j\ge1}\frac{(-x)^j}{j!\,j^2}.
```
Indeed integration by parts identifies $`J(x)`$ with the derivative at zero of
$`x^{-s}\Gamma(s)-\sum_{j\ge0}(-x)^j/(j!(j+s))`$. Through $`m=3000`$, $`x<150`$; the first omitted absolute term at $`j=651`$ is below $`2^{-440}`$ and the terms thereafter decrease. The code allows radius $`2^{-320}`$ per evaluation. At the outer truncation $`3000h>136`$. Use $`J(x)\le e^{-x}/x^2`$ from $`\log(t/x)\le(t-x)/x`$. The direct series for $`f(i/\sqrt N)`$, the folded central value and the second moment all have tails below $`2^{-165}`$. For example the largest bound needed is $`2\int_{3000}^\infty t e^{-ht}dt`$, which is below this threshold.

The ball for the folded second moment lies within $`10^{-19}`$ of $`6.54706221079229535497`$. In particular the analytic order is exactly two.

## 3. The central value of the twist from odd denominators

Let $`F(z)=\sum_{m\ge1}(a_m/m)e^{2\pi i m z}`$, with radial limits at cusps. Write $`\chi_D`$ for the primitive real character. Gauss summation and analytic continuation give
```math
\sqrt D L(E_D,1)=\sum_{a\bmod D}\chi_D(a)\Re F(a/D).
                                                                    \tag{2}
```
Here $`D=3\cdot227\cdot73\cdot97`$ is squarefree, $`1\bmod4`$, and prime to $`N`$. The period relation is $`\Omega_{E_D}=\Omega_{\mathbb Q}/\sqrt D`$ since $`D`$ is locally square at the bad primes and the twist model is minimal at the new primes. We evaluate the numerator of (2) directly, without assuming an integral modular-symbol denominator.

For an oriented neighboring pair of fractions, take
$`\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in{\rm SL}_2(\mathbb Z)`$
sending $`0,\infty`$ to the initial and terminal fractions. Suppose both denominators are odd. Then $`Q=N/(c,N)`$, $`R=N/(d,N)`$ are exact divisors divisible by 32. Put $`r=d/c\bmod Q,\ s=-c/d\bmod R`$, using modular division. These inverses exist since the odd part of $`N`$ is squarefree. The matrix $`\gamma\left(\begin{smallmatrix}Q&-r\\0&1\end{smallmatrix}\right)`$ is an Atkin–Lehner matrix at $`Q`$: the lower left entry is divisible by $`N`$, both diagonal entries are divisible by $`Q`$ and its determinant is $`Q`$. Hence
```math
F(\gamma z)=F(\gamma\infty)+\lambda_Q F((z+r)/Q).
```
Apply this also to $`\gamma\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$ at $`z=i`$. The difference for one oriented edge is
```math
\Re F(a/c)-\Re F(b/d)=
     \lambda_R\Re F((s+i)/R)-\lambda_Q\Re F((r+i)/Q).              \tag{3}
```
In particular signs of the two denominators may be dropped when accumulating the weights since each cosine is even.

To obtain only such edges, pair $`a,D-a`$ in (2), and use a continued fraction for $`0<a<D/2`$ beginning at $`0/1`$. In the Euclidean pair $`(v,w)=(D,a)`$ take the nearest **odd** quotient at the first step and the nearest **even** quotient thereafter. Pass to $`(w,v-qw)`$ including signs. There is no tie at the first step since $`D`$ is odd. Afterward the two entries have opposite parity, which rules out an odd integer quotient, the only possible tie. Absolute remainders strictly decrease. The denominators begin with $`0,1`$ and obey $`c_{\rm next}=q c_{\rm last}+c_{\rm prev}`$, hence remain odd on the whole path from 0. The first absolute quotient is at least three and subsequent ones at least two, so the absolute denominators increase. Adjacent columns have determinant of magnitude one and sign can be corrected on either column. The initial $`F(0)`$ cancels by the character sum. This leaves exactly (3) summed over the paths.

The code groups the signed integer weights by the width and the smaller of $`r,-r`$ in nonnegative residues. For each of eight widths $`Q`$, fold the terms through $`20Q`$ of
$`\sum (a_m/m)e^{-2\pi m/Q}`$ by the index modulo $`Q`$, then use a length-$`Q`$ complex ball Fourier transform. The real part is independent of the Fourier sign. The discarded tail in each value is at most
```math
(Q/\pi)e^{-40\pi}<2^{-160}.
```
The radius is added **before** applying the integer weights. There are 3,124,224 units modulo $`D`$, and 90,119,762 oriented edges after pairing opposite numerators. The result is strictly positive and
```math
\left|\frac{\sqrt D L(E_D,1)}{\Omega_{\mathbb Q}}-1024\right|
                       <2.6\cdot 10^{-42}.                         \tag{4}
```
Thus the twist has analytic rank zero. For a check independent of the continued fractions, at $`p=29,41,53,101`$ the sign is positive and the direct central series
```math
2\sqrt p\sum_{m\ge1} \frac{a_m\chi_p(m)}m e^{-hm/p}
```
can be truncated at $`3000p`$ with error below $`2^{-160}`$. The four intervals overlap the corresponding path intervals. The first three contain zero, while for 101 both calculations give approximately $`30.06752257502728807`$.

## 4. The actual regulator

Let $`P=(1,12), Q=(8,12)`$. Their sum is $`(18,-12)`$. For any nontorsion rational point $`T`$, $`x(2T)=a^2/b^2>17`$ in reduced terms and $`a^2-10b^2,a^2-17b^2`$ are also squares. This follows from triviality of the two-Kummer class and the unbounded real component. The denominator $`b`$ is even, since squares cannot differ by 2 modulo four. The duplication map in relatively prime coordinates is
```math
(X,Z)\longmapsto
             ((X^2-170Z^2)^2,\ 4XZ(X-10Z)(X-17Z)).
```
At $`X=a^2,Z=b^2`$ these two polynomials are relatively prime. The prime 2 is excluded by parity. Modulo an odd common prime the equations force one of three coincidences: $`X`$ and $`X-10Z`$ vanish at 5, $`X`$ and $`X-17Z`$ vanish at 17, or $`X-10Z`$ and $`X-17Z`$ vanish at 7. In each case two integer squares would vanish modulo a prime but have difference of valuation just one. This is impossible.

Thus from the first double on there is no common-factor loss. Put $`u_j=1/x(2^{j+1}T)`$, with $`u_0=Z/X`$ at the reduced first double. Then
```math
4h_x(T)=\log X+\frac12\sum_{j\ge0}4^{-j}\log(1-170u_j^2),
 \qquad u_{j+1}=\frac{4u_j(1-10u_j)(1-17u_j)}
                            {(1-170u_j^2)^2}.
```
All $`0<u_j<1/17`$, so every log argument exceeds $`119/289`$, and the tail after 88 terms is below $`2^{-176}`$. For every nontorsion $`T`$ the lower bound
```math
h_x(T)>\frac{\log 68+\tfrac23\log(119/289)}4
                      =:\lambda>0.90699
```
uses $`X>17b^2\ge68`$.

Compute the Gram determinant $`R_0`$ on $`P,Q`$, with off-diagonal entry
$`(h_x(P+Q)-h_x(P)-h_x(Q))/2`$. The program gives $`R_0`$ within $`10^{-19}`$ of $`3.48392505938217146539`$ and checks $`R_0<27\lambda^2/4`$. The index modulo torsion is odd by the independence of the Kummer vectors with the torsion generators. In rank two a lattice of minimum squared length at least $`\lambda`$ has area at least $`\sqrt3\,\lambda/2`$, by taking a shortest vector and reducing the other basis vector along it. An index of at least three therefore contradicts the determinant bound. Thus $`R_{\mathbb Q}=R_0`$.

## 5. Passage to the field

The torsion over $`\mathbb Q`$ has order four by reduction at 3 and 11, which have counts 4 and 16, using prime-to-residue-characteristic injectivity. Twisted rational torsion has order four by inertia at two different primes dividing $`D`$. At the quadratic step the rational quotient by the two embedded point groups injects into the trivial intersection of the two-Selmer groups. Hence the field has torsion order four and its entire free lattice comes from the original curve. Since $`[K:\mathbb Q]=2`$, the regulator in the sum convention is $`4R_{\mathbb Q}`$. All bad primes split and the original differential stays minimal. Thus $`P_K=16^2,\ \Omega_K=\Omega_{\mathbb Q}^2/\sqrt D`$. The two normalized expressions are
```math
B_{\mathbb Q}=\frac{L''(E,1)}{2\Omega_{\mathbb Q}R_{\mathbb Q}},
       \qquad
     B_K=B_{\mathbb Q}\frac{\sqrt D L(E_D,1)}{64\Omega_{\mathbb Q}}.
```
The nonvanishing in (4) and the rational second derivative prove the assertion on analytic order. The ball for $`B_{\mathbb Q}`$ printed a radius of $`6\cdot10^{-51}`$ about one, and $`B_K-16`$ a radius of $`3.96\cdot10^{-44}`$ about zero. This gives (1). The arithmetic orders at two were obtained separately by descent and the tangent pairing.

## 6. Reproduction

Use [`cassels-full-analytic.cc`](../checks/cassels-full-analytic.cc) with GCC 16.2.1 and FLINT 3.6.0. Real and complex balls use 512 bits. The checks include the direct control values, the determinant inequality and the final interval. A Bash invocation is

```bash
build=$(mktemp -d "${TMPDIR:-/tmp}/full-analytic.XXXXXXXX")
g++ -O3 -Wall -Wextra -std=c++20 cassels-full-analytic.cc -o "$build/test" -lflint -lgmp -lmpfr
"$build/test"
rm -- "$build/test"
rmdir -- "$build"
```
