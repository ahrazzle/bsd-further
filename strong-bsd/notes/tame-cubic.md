# A relative leading formula with new groups at two and three

Let $`E:y^2=x(x-10)(x-17)`$. In the compositum $`F`$ of the cubic fields of conductors 37 and 157, the leading coefficient calculation of [`tame-plane.md`](tame-plane.md) gives a ratio of 1296. Here is a proposed identification of **all** the new Tate–Shafarevich groups. The factor 16 comes from two cyclic groups of order four over just one of the cubic fields. The factor 81 first appears over the whole compositum.

Use $`\mathcal B`$ as in §3 of that note, including the torsion square and the full real period. We obtain
```math
\begin{aligned}
 E(F)&=E(\mathbb Q),\qquad \mathcal B_F=1296\,\mathcal B_{\mathbb Q},\\
 \mathrm{Ш}(E/F)&\simeq
   \mathrm{Ш}(E/\mathbb Q)\oplus(\mathbb Z/4)^2\oplus(\mathbb Z/3)^4.       \tag{1}
 \end{aligned}
```
The odd-primary part of the second line uses the **proposed integral character bound** of [`prime-selmer.md`](prime-selmer.md) and [`prime-selmer-local.md`](prime-selmer-local.md). The rank and two-primary calculation use the published nonvanishing implication and a separate descent. The computations and proof need independent review. No finiteness assumption on the entire rational group is necessary for (1). In particular the unknown rational factor survives unchanged on both sides of strong BSD.

## 1. The four subfields

Label the characters by the linear form $`a w_{37}+b w_{157}`$ with $`w_{37}(2)=w_{157}(5)=1`$ in $`\mathbb F_3`$. Each nonzero form up to scalar specifies one cubic field. The polynomials in order are
```math
\begin{array}{ll}
 f_1=y^3-y^2-1936y-27539, & f_2=y^3+y^2-52y+64,\\
 f_3=y^3-y^2-1936y-4303, & f_4=y^3+y^2-12y+11 .
 \end{array}
```
Write $`K_i=\mathbb Q[y]/f_i`$ and $`K=K_1`$. The script checks cyclicity, that the field discriminant is the square of the indicated conductor, and the splitting sets. These data identify the fields. Indeed an abelian cubic of prime conductor is unique, while at conductor $`37\cdot157`$ the two primitive lines have different behavior at 5. The following table uses the primitive half sums $`c_i`$ of the plane calculation, with $`D`$ the norm of $`\sum c_i\zeta_3^i`$. Put $`s=\#\{\ell\mid19040:\ell\text{ splits completely}\}`$.

| Field | Direction | Conductor | Split bad primes | Half sums | $`D`$ | $`D/(9\cdot4^s)`$ |
|---|---|---:|---|---|---:|---:|
| 1 | $`(1,1)`$ | 5809 | 5 | $`16,-8,-8`$ | 576 | 16 |
| 2 | $`(0,1)`$ | 157 | 2, 7 | $`4,4,-8`$ | 144 | 1 |
| 3 | $`(1,2)`$ | 5809 | 17 | $`-2,-2,4`$ | 36 | 1 |
| 4 | $`(1,0)`$ | 37 | none | $`1,-2,1`$ | 9 | 1 |

Both primitive twist values on each line are nonzero by Gauss summation. Apply [Kato, Corollary 14.3, p. 235](https://www.numdam.org/article/AST_2004__295__117_0.pdf) separately to each cubic. The curve is a modular quotient of $`J_1(19040)`$. The nontrivial character part of each point group is finite. Thus the rational point space over $`F`$ has no new directions, since every nontrivial character factors through one cubic. The point group equality follows as in §1 of the plane note. In brief the full odd image excludes odd torsion over an abelian extension, the rational two-torsion excludes growth of two-power torsion in odd degree, and the possible differences of conjugate points give a homomorphism from an odd group to a two-group. The base rank is two and $`\mathrm{Ш}(E/\mathbb Q)[2^\infty]=0`$ by [`cassels-full-two.md`](cassels-full-two.md) §5. The last column gives the relative leading coefficients by Artin factorization, the period and component calculation, and regulator ratio nine. The compositum ratio is $`3^4`$ times their product.

## 2. Cubic two-descent

Use the Kummer pair $`(x,x-10)`$, completing it by the third coordinate $`x-17`$ so the product is square. At a zero factor use the derivative of the cubic. On the two-Selmer groups take the projection $`1-\frac13\sum_\sigma\sigma`$ off the rational part. Restriction and corestriction identify the complementary invariant part with the rational group. In squareclasses the projection on a single field element is $`z\mapsto zN(z)`$. The projected Kummer coordinates have even valuations away from the bad primes, by good reduction, and at an inert bad prime, since its valuation is invariant.

The certified ordinary class numbers in field order are $`3,1,3,1`$. In each cubic the two projected fundamental units and $`-1`$ have independent signatures. Thus a basis in each projected coordinate consists of the two projected units together with two entries for each split bad prime. To get the latter, take a generator of one prime ideal raised to the class number, and take the products of successive conjugates, omitting the last of the three products. They give a basis of the even-sum parity vectors. Once valuations have been removed, odd class number leaves only units. The independent signatures certify the required unit classes.

At infinity the first coordinate must be positive. At an odd inert bad prime the local squareclasses are invariant by the uniformizer and residue description, so the projected pair is trivial there. At split primes use the following rational Kummer classes.
```math
T_0=(170,-10),\quad T_{10}=(10,-70),\quad P=(1,-1),\quad Q=(2,-2).
```
The last two come from points $`(1,12),(8,12)`$. At two use $`T_0,T_{10},Q`$, at seven use $`T_{10},P`$, and at five and seventeen use $`T_0,T_{10}`$. Independence is checked by local square tests. These lists have the full local dimensions $`3,2,2,2`$ at the respective primes. Test against a local basis by
```math
(u,t_2)_v (v',t_1)_v=1
 \quad\text{for a candidate }(u,v')\text{ and a basis pair }(t_1,t_2).
```
This is the Weil pairing in the two squareclass coordinates followed by the Hilbert symbol. The local Kummer subspace is its own annihilator by local duality.

When two is inert the projected dyadic Kummer image consists of the entire projected first coordinate with second coordinate trivial. Indeed formula (3) of [`prime-selmer-exact.md`](prime-selmer-exact.md) gives $`((1+S^2)r,(1+S+S^2)r)`$ on the trace-zero subspace of $`\mathbb F_8`$, where $`S`$ is squaring. There $`1+S+S^2=0`$ and $`1+S^2`$ is invertible. The two projected units span the projected local squareclasses. A relation would give a global unit square at two, hence an extension by its square root unramified at all finite places. Full signatures and odd ordinary class number make the narrow class number odd, ruling this out. So testing the second coordinate against these units suffices. The script also includes the other projected generators as redundant tests.

| Field | Variables | Rank of tests | New two-Selmer dimension |
|---|---:|---:|---:|
| 1 | 8 | 6 | 2 |
| 2 | 12 | 12 | 0 |
| 3 | 8 | 8 | 0 |
| 4 | 4 | 4 | 0 |

The two new dimensions are all in $`\mathrm{Ш}(E/K)[2]`$, by the equality of point groups. The descent in [`tame-cubic-four.md`](tame-cubic-four.md) shows
```math
\mathrm{Ш}(E/K)[2^\infty]\simeq(\mathbb Z/4)^2.
```
It works by splitting a class over a quadratic extension of $`K`$ and computing a new pairing over that sextic field. It does not infer an exponent from the analytic ratio.

## 3. Odd primes and assembly

At three the argument of [`tame-plane.md`](tame-plane.md) §§1–2 applies unchanged. The quadratic form modulo three is $`X^2+Y^2`$ and each degree-three field has trivial three-primary Sha, using the integral comparison. The sum of line norms kills the group over $`F`$ by three. The isogeny formula gives its dimension four.

At every prime $`\ell\ne3`$ the additional primary parts over $`F`$ are the direct sum of the additional primary parts from the cubics, by the orthogonal projectors there. This already proves the two-primary assertion. For odd $`\ell\ne3`$, all primitive twisted values in the integral normalization are units at $`\ell`$, since the products on the four lines are $`4D`$. For $`\ell`$ prime to the primitive conductor $`m`$ apply the local character bound with the averaging argument of [`prime-selmer-exact.md`](prime-selmer-exact.md) §4.

For clarity, at $`\ell\mid m`$ the ramified argument in that section also works when $`m`$ is composite. Both 37 and 157 split in the coefficient field. Under any embedding into $`\mathbb Q_\ell`$ the character cuts out a totally ramified cyclic cubic $`V/\mathbb Q_\ell`$, since its inertia image has order three. Its Gauss sum $`\tau(\bar\chi)`$ belongs to $`V`$ by the Galois transformation rule. It is in the maximal ideal. Indeed factor the sum by the Chinese remainder theorem, and reduce the nontrivial factor at $`\ell`$ using $`\zeta_\ell\equiv1`$. The formal logarithm on $`V`$ identifies formal points with that ideal since $`1/3>1/(\ell-1)`$. There are no twisted residual invariants, by reduction and nontrivial inertia. Corestrict the formal point with logarithm $`\tau(\bar\chi)`$, tensored with the inverse character basis. The pairing against Kato's class is a unit times $`3\Theta_\chi`$ by cancellation with the period denominator, the local Euler factor being one. This is a unit. This uses the same proposed integral specialization as at prime conductor. Hence all the new odd summands away from three vanish under that input. This proves (1) with the stated dependencies.

## Reproduction

Use Python 3.11 or later with cypari2 and PARI. Run `python3 -B tame-cubic.py`. It uses the existing modular symbols, calls [`tame-cubic-four.gp`](../checks/tame-cubic-four.gp) and thereby [`tame-cubic.gp`](../checks/tame-cubic.gp), then calls [`tame-cubic-search.gp`](../checks/tame-cubic-search.gp) for the reconstruction and checks the splitting sets, half sums and ratios. In PARI/GP with a sufficiently large stack, read the second descent from the directory containing the three GP files, followed by the reconstruction in the same session. The numerical rank of a real matrix is never used for a Selmer dimension.

The companion calculation is in [`tame-cubic.py`](../checks/tame-cubic.py).
