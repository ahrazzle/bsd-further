# A generation bound for the degree-24 row field

For the field K in [row-five](row-five.md), write D = 2⁴⁸ 5³⁹ 7¹⁶ 17¹⁶
for its absolute discriminant, b = √D / 6¹² and T = 955. The following
argument gives a generating set for the ordinary ideal class group
consisting of all prime ideals of norm at most

    floor(b/T) = 13,841,791,254,548,446,894,640,756.

This remains far beyond [the certified subgroup through norm 500](row-ten.md).
It leaves the five-rank open. The argument uses no conjectural class
number computation. The two scripts below check the field data and finite
inequalities. The analytic and ideal-theoretic steps are given here for review.

## Two lattices

Suppose the subgroup generated up to this cutoff is proper. Take an
integral ideal J outside it. Use all 24 embeddings for squared lengths,
equivalently scaling real and imaginary parts by √2 at complex places.
Multiply by (√D N(J))^(−1/24) for covolume one. By the trace pairing
the Euclidean dual is the same construction on the codifferent times
J⁻¹, up to complex conjugation. That ideal is also outside the subgroup
since the different is supported above 2, 5, 7 and 17. The
prime decompositions at
these four primes have residue degrees at most four, as checked
during the inventory. Clear denominators by a positive integer without
changing the normalized lattice.

Write X = 2π times squared length in the normalized lattice. Use

    F(v) = exp(−X/2) f(X),    f(0) = 1.

The checker constructs f of degree 19 from the odd Laguerre polynomials
of parameter 11. Dividing out X−28 and the squared factors at
38, 52, 68 and 87 leaves positive coefficients in X−28. Thus F is
nonnegative above 28. With kernel exp(−2πi v·w), the Fourier transform
of F is −F. Indeed transforming exp(tX) times the Gaussian and dividing
by the Gaussian gives (1−2t)^(−12) exp(−Xt/(1−2t)). Hence the image
of Xʲ has coefficient at Xᵏ equal to

    (−1)^k 2^(j−k) (j!/k!) binom(j+11,j−k)     (0 ≤ k ≤ j).

The script checks the resulting identity exactly. By Poisson summation
the two lattice sums are negatives. We will show both are positive.

## Group short vectors by an ideal

For nonzero α in J the integral ideal (α)/J lies outside the subgroup,
so its norm exceeds b/T. By AM–GM on the 24 squared magnitudes,

    b/T < N((α)/J) ≤ b (X/(8π))^12.

For X ≤ 28 this is below 4b. Strip off the full part A supported on
primes of norm ≤ 1001 and degree-one primes over 1001 < p ≤ 60000.
These primes are all below the cutoff. The remainder still lies outside,
so d = N(A) < 4T. Including all d ≤ 4000 gives 2,589 possibilities
over 431 norms by multiplying the truncated geometric series, one per
prime ideal. Group by A, retaining one vector per sign pair.

Take any n representatives in one group. Let y be their mean X,
V = (y/(8π))¹² and λ = d/(TV). With c positive satisfying
c²⁴ = 1/(V b N(J)), put zᵢⱼ = c σᵢ(αⱼ). The mean squared column
length is 24. Each column has absolute product greater than λ since
N((αⱼ)/(JA)) > b/T. This already gives λ < 1 by AM–GM.

For each pair the sum and difference are nonzero elements of JA.
Divide their principal ideals by JA and strip the same primes from
each separately. Both remainders are outside the subgroup and each
has norm greater than b/T. Keeping a lower bound L for the total
stripped norm over all pairs gives, for n ≥ 2,

    ∏ᵢ ∏_{j<k} |zᵢⱼ² − zᵢₖ²| > λ^(n(n−1)) L.

At each stripped prime of norm Q divide the α's by a local generator
of JA, obtaining units. Among n objects in m bins the fewest colliding
pairs occur for balanced sizes. For n = am+r with 0 ≤ r < m this
number is C(n,m) = ma(a−1)/2+ar. At odd Q use units modulo the i-th
prime power up to sign, giving (Q−1)Q^(i−1)/2 bins. A collision forces
the square difference to vanish through depth i. Sum C for depths
1 through 6 as the exponent of Q in L. At dyadic primes of ramification
index e use (Q−1)Q^(i−1) bins without signs for depths 1 through e.
Congruence to depth i implies both sum and difference vanish through
depth i since 2 vanishes through depth e. Count two layers per depth.
These are lower bounds even when different pairs collide at each depth.

## The mean determinant inequality

Choose an integer p ≥ 1 and set t = n+p−1. In one embedding let M be
the mean of |zⱼ|² and put wⱼ = zⱼ²/M, uⱼ = |wⱼ|. Then Σuⱼ = n.
For Δ(w) = ∏_{j<k}|wⱼ−wₖ| the bounds for Δ(w)² ∏uⱼ^p are

    A_real = ∏_{j=1}^n j^j (p+j−1)^(p+j−1) / t^(nt),
    B_complex = n^n ∏_{k=0}^{n−1} (p+2k)^(p+2k) / t^(nt).

The denominator in each expression applies to the whole product.

**Real place.** Maximize on the closed simplex. A positive maximum
requires distinct positive entries. The log derivative multiplier
is t by homogeneity. At xⱼ = t uⱼ the stationary equations give

    2 Σ_{k≠j} 1/(xⱼ−xₖ) + p/xⱼ = 1.

Thus the monic root polynomial f_n solves x f_n″+(p−x)f_n′+n f_n = 0
by evaluating at its roots and comparing degrees. For the analogous
monic polynomials f_j the coefficient recursion is
(i+1)(p+i)[x^(i+1)]f_j = −(j−i)[x^i]f_j. Substituting coefficients gives

    f_0 = 1,    f_1 = x−p,
    f_j = (x−2j−p+2) f_(j−1) − (j−1)(j+p−2) f_(j−2)     (j ≥ 2),
    x f_j′ = j f_j + j(j+p−1) f_(j−1).

Evaluate the recurrence at the roots of the smaller polynomial to get
the absolute resultant of f_n and f_(n−1) as ∏_{j<n} (j(j+p−1))^j,
starting at j = 1. Multiplying the derivative identity at the n roots
gives (∏xⱼ) Δ(x)² = ∏_{j=1}^n (j(j+p−1))^j. Since ∏xⱼ = ∏_{j=1}^n
(p+j−1) by the constant coefficient, rescaling gives A_real.

**Complex place.** Use the Vandermonde with rows indexed by j and columns
by k starting at zero. Weight each row by uⱼ^(p/2) exp(−t(uⱼ−1)/2).
For a = p+2k the squared entry is bounded by (a/t)^a exp(t−a),
by maximizing over u ≥ 0. Apply Hadamard to the columns. Both sets of
exponentials cancel since Σuⱼ = n and Σa = nt. This gives B_complex.

**Combine.** Restoring M multiplies the squared weighted determinant
by M^(nt). The 24 means have product at most one. Multiply the bounds
over four real and twenty complex embeddings and take the square root.
The column products and pair products therefore give

    λ^(nt) L < A_real² B_complex^10,
    y > 8π (d/(T min(1,C)))^(1/12),
    C = (A_real² B_complex^10/L)^(1/(nt)).

Use just C = 1 for n = 1. This step only used a bound on the mean,
so it also applies to the n shortest members of any larger group.

## From means to the negative mass

The checker takes p = 70, 30, 10, 1 on n < 10, 10–399, 400–799,
n ≥ 800 respectively. It samples from n = 1 in steps max(1, floor(n/25))
through 29,201. For integer j, the bit length of j^1024 minus one
bounds 1024 log₂ j from below and the bit length bounds it from above.
With π > 3.14159, directed rounding gives lower bounds y_n in hundredths.
The first bound exceeds or equals 14, and the last exceeds 28. Thus
fewer than 29,201 representatives occur per group.

For a knot u ≤ 28 and successive sample sizes n,m, if between n and
m−1 representatives have X < u, their mean is at least y_n. Hence

    Σ (u−X)₊ ≤ max_{successive n,m} (m−1)(u−y_n)₊.

To bound max(0,−F) by a positive combination of these functions,
work left from 28 to 14 in half steps, initially with height and slope
zero. On [a,a+1/2] write h = y + z(a+1/2−X) with right height y.
Let E be the product of the Taylor sums for exp(a/2) through degree 50
and exp((X−a)/2) through degree 19. Then E ≤ exp(X/2). Choose z at
least the previous slope magnitude, rounding up to multiples of 10⁻¹²
so all 21 degree-20 Bernstein coefficients of f+hE in 2(X−a) are
nonnegative. This suffices by positivity of the Bernstein basis and
h ≥ 0. Each increase in z contributes that weight at the right knot.

Summing the knot bounds with ideal multiplicities and **both signs**
bounds the negative mass by 49998188143753/50000000000000 < 1.
The origin contributes one on each lattice, proving the contradiction.

## Reproduce from the field polynomial

Run in the checks directory with PARI/GP and Python 3.9 or newer.

```sh
gp -fq row-generation.gp | python3 -IB row-generation.py
```

[PARI](../checks/row-generation.gp) certifies the maximal order and
emits the stripped primes with multiplicities. [Python](../checks/row-generation.py)
uses rational arithmetic throughout. The original T = 950 gives
0.99488168279134. The controls T = 956 and 1000 give 1.0013603635207
and 1.05079826445114. Values above one mean this particular estimate
fails to certify those cutoffs. They say nothing about the class number.
