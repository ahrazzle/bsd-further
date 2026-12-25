# A common twisting parameter and several higher pairings

Extension of [`cassels-density.md`](cassels-density.md). The simplest case is two curves with the same first pairing related by one fixed three-cycle prime twist. The proposed result gives independence of their higher pairings after a common variable twist, conditional on the shared first pairing. It uses the matrix and prime-pair construction of the preceding notes and needs review.

## 1. A joint law on a set of fixed directions

Use the curve, auxiliary primes, basis, modulus and varying squarefree $`d\in\mathcal F_c(X)`$ of §§1–2 of the density note. Fix additional directions $`u_1,\ldots,u_h`$ with disjoint support on three-cycle primes, split at all fixed places and the auxiliary primes. We can take their primes $`1\bmod H`$, with different directions split at each other's primes. Write $`u_R=\prod_{i\in R}u_i`$. Let $`\mathcal I`$ be a nonempty collection of subsets of $`\{1,\ldots,h\}`$, closed under taking subsets. Let $`l=\max_{T\in\mathcal I}|T|`$ and $`b\ge1`$. Take precision $`J\ge b+l+2`$.

Assume for each $`T\in\mathcal I`$ the matrix over the group ring at precision one on directions $`T`$ is zero. In the notation of [`cassels-matrix.md`](cassels-matrix.md) (6) this is
```math
D_T\bmod2=0\quad(T\in\mathcal I).     \tag{1}
```
The two formulations agree by closure under subsets. For the empty set and the singletons, (1) says exactly that the first pairing does not change under each individual fixed twist, by (4) and (6) of that note. Such individual directions can be selected as primes in positive-density sets by [`cassels-signs.md`](cassels-signs.md). For general $`\mathcal I`$ one can build the directions successively by prescribing zero in all applicable tests as in [`cassels-uniform.md`](cassels-uniform.md) §4.

Using squarefree multiplication $`*`$ as there, take the matrices
```math
Y_T(d)=\frac{1}{2^{|T|+1}}
             \sum_{R\subseteq T}(-1)^{|T|-|R|}D(A_{d*u_R})
                                 \pmod{2^b},\qquad T\in\mathcal I. \tag{2}
```
The symbol $`D(A_v)`$ means the matrix of the single curve at the fixed auxiliary coordinates. The quotient is integral. Indeed the numerator without $`d`$ is $`(-2)^{|T|}D_T`$, and appending $`d`$ contributes a further mixed term divisible by $`2^{|T|+1}`$, also with overlaps by the uniform note §2. The extra precision makes the reduced diagonal zero.

**Claim.** As $`X\to\infty`$, the matrices $`Y_T(d)`$ are jointly uniform and independent in the alternating matrices over $`\mathbb Z/2^b`$. Fixed finite prime divisibility conditions on $`d`$ are allowed as in the density note. For example one may require $`d`$ coprime to the fixed directions.

## 2. Simultaneous coefficient prescription

Use a fresh family of variable directions $`v_i`$ with Boolean coordinates $`w_i`$ for each $`1\le k\le b`$. For old subset $`T`$ and fresh subset $`I`$, use $`D_{T,I}`$ for the coefficient in (6) of the matrix note on their union, with no $`d`$ present. In the $`k`$-th family arrange
```math
\begin{aligned}
    D_{T,I}&=0\bmod2&& (T\in\mathcal I,\ |I|<k),\\
    \sum_{|I|=k}(D_{T,I}\bmod2)_e w_I
        &=\sum_{\nu=1}^B w_{S_{T,e,\nu}} &&(T\in\mathcal I,\ e\text{ an upper entry}).
 \end{aligned}                                                       \tag{3}
```
All blocks $`S_{T,e,\nu}`$ in this family are disjoint sets of $`k`$ fresh variables.

The first line with $`I=\emptyset`$ is (1). In adding a fresh variable, use all preceding subsets $`T\cup I`$ with $`T\in\mathcal I`$ and $`|I|<k`$. For every such subset its entire precision-one group-ring matrix is zero by the first line for all its subsets. Formula (8) of the matrix note thus gives the desired new bits. The same simultaneous independence argument works with the union of old and fresh directions as preceding indices. The tests are indexed by distinct subsets of this union and basis pairs. Their construction has no dependence on how many indices were declared old. Choose a pair of primes for each fresh variable as in §4 of the uniform note. There is still a finite bound on the number of calls fixed before choosing the primes.

For an arbitrary extra twist $`d`$, the coefficient of $`w_I`$ in $`Y_T(d*\prod_i v_i^{w_i})`$ at $`|I|=s\ge1`$ is
```math
(-1)^{|T|+s}2^{s-1}D_{T,I}\pmod {2^s},                  \tag{4}
```
at the available precision, i.e. modulo $`2^{\min(b,s)}`$. This follows by differencing in $`T`$ and $`I`$, then noting that the extra $`d`$ contributes another factor of two. For $`s<k`$ these coefficients are therefore divisible by $`2^s`$. For $`s=k`$ the normalized top bits are exactly (3).

Now use any nontrivial character on the tuple of matrices, of order $`2^k`$, and vary its $`k`$-th family absorbing all other twists into $`d`$. At least one pair $`(T,e)`$ has odd coefficient in the character's numerator. Thus at least $`B`$ disjoint top blocks survive and all lower terms vanish under $`k`$ differences as in §3 of the uniform note. That note's bound (2) controls this character independently of $`d`$. The prime-pair orbit argument of §§3–4 of the density note now applies unchanged to the **tuple**, choosing the fresh primes away from the fixed directions. This proves the claimed joint law subject to the preceding constructions.

## 3. Shared first pairing, independent further matrices

Specialize to $`\mathcal I=\{\emptyset,\{1\},\ldots,\{h\}\}`$. In this case the only hypothesis in (1) beyond the automatic empty one is
```math
B_{1,A_{u_i}}=B_{1,A}.
```
Write $`D_0=D(A_d)`$, $`D_i=D(A_{d*u_i})`$. Equation (2) reads
```math
Y_\emptyset=D_0/2,\qquad Y_{\{i\}}=(D_i-D_0)/4 .
```
Thus all $`D_i/2`$ have the same reduction modulo two, and conditional on this common digit their remaining digits through precision $`b`$ are independent and uniform, including for $`D_0/2`$. Indeed given $`Y_\emptyset`$ the differences add independently uniform even matrices modulo $`2^b`$, with a distribution depending only on the first digit.

By (4) of the matrix note all curves have the same $`B_1`$ and $`V_2`$ at that $`d`$. The limiting first pairing is uniform. Conditional on it, the later pairings and spaces on the different curves evolve independently by §6 of the density note. This is an intrinsic assertion, so splitting of the varying parameter at the auxiliary primes may be removed as in §5 there, provided the fixed directions also split at all the alternative auxiliary sets. Keeping the original auxiliary conditions already suffices for the stated law.

For example suppose $`m=2`$. Half the time all these curves have elementary two-primary group $`(\mathbb Z/2)^2`$. In the other half, for any $`a_0,\ldots,a_h\ge2`$ the conditional probability that the groups are respectively $`(\mathbb Z/2^{a_i})^2`$ is
```math
\prod_{i=0}^h 2^{1-a_i}.
```
All these are relative natural densities in the given subfamily. For $`m=3`$, conditional on the common first pairing vanishing, the corresponding exponents start at two and have independent probabilities $`7\cdot8^{1-a_i}`$, with independently uniform rational Kummer lines under the low-corank input. When the common first pairing has rank two the line is already fixed by its radical. The same reasoning concerns the two-primary factors of the arithmetic weights in the analytic formulas. Independence of the full real weights does not follow.
