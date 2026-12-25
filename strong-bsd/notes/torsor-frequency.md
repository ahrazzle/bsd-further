# Recovering lower layers from one torsor frequency

For the curve y² = x(x−10)(x−17), use the arithmetic inputs of
[modular completions, §§1–3](incidence-character-pencil-modular-completions.md).
All levels are **fixed and odd**. Average over all good primes in (Y,2Y]
away from the levels. For m = qᵃ with q prime and a ≥ 1, record one bit
B at each prime. Does some global class killed by m, locally trivial
away from this prime, have exact local order m here?

Write x(k) = |Sha[qᵏ]|, including x(0) = 1. Then as Y tends to infinity,

    F = m² φ(m) mean B  →  A / x(a),
    A = 1 − (q³/(q²−1) + Σ_{1≤k<a} q^(1+5k) x(k)) / (q^(5a) x(a)).

The small correction remembers how often several directions give the
same yes. For example at q = 3, a = 1 and x(1) = 1 the limit is 71/72.
At level nine the groups of order nine with x(1) = 3 and x(1) = 9
give different limits. Which groups actually occur on this curve remains open.

## Count one marked direction

Write S_d for the d-Selmer group and s_d = d² |Sha[d]|. For d dividing
an odd L, inclusion identifies S_d with S_L[d]. Indeed E(ℚ)[L] vanishes,
so the sequence with kernel E[d] and quotient E[L/d] gives injection
on global H¹. Its image is the kernel of multiplication by d since
H¹(ℚ,E[L/d]) also injects into H¹(ℚ,E[L]). The local Kummer condition
is vanishing in H¹(ℚ_v,E), unchanged under inclusion.

Choose cocycles for cyclic generators of S_L of order h in E[h] using
that identification. Extend additively, possible since h kills each
chosen cocycle pointwise. Thus even a chosen lift of a linear action
gives a homomorphism S_L → E[L] by evaluation. By §1 of the linked
note, conditional on that action the homomorphism is uniform over all
such maps. Adding the chosen lift just translates this finite group.
All counts below are conjugacy invariant, so finite Chebotarev gives
these averages, also on dyadic intervals by subtraction.

Take L = m. Let H consist of rows fixed by Frobenius that kill every
evaluation. By §3 the bit is one exactly when H contains a primitive
row. Mark such a row and make it (1,0) by change of basis. Then
H = ℤ/m × (m/D)ℤ/m for a divisor D of m. The number g of primitive
rows in H is φ(m)c(D), where c(D) = D for D < m and c(m) = m+m/q.
Indeed at D = m count all pairs except those divisible by q.
Set w(1) = 1 and w(qʲ) = 1/c(qʲ) − 1/c(q^(j−1)). Summing w(d) over
d dividing D and then over marked rows counts φ(m)B, including the
empty sum when g = 0.

For each divisor d we can count marked rows with d dividing D directly.
The linear group is transitive on primitive rows, so the expected number
of fixed primitive rows before imposing the tests is one. Conditional
on fixing (1,0), the second matrix row (z,u) is uniform with u a unit.
The extra row (0,m/d) is fixed precisely for z = 0 and u = 1 modulo d,
a fraction 1/(d φ(d)) of this stabilizer. The first evaluation coordinate
vanishes with probability 1/s_m. Independently the second must have
image in dℤ/m. These maps form the (m/d)-torsion in the character dual
of S_m, of size s_(m/d). This avoids any surjectivity assumption on
reduction of Selmer classes. Hence

    E[g 1_{d|D}] = s_(m/d) / (d φ(d) s_m²),
    A = s_m φ(m) E[B] = Σ_{d|m} w(d) s_(m/d) / (d φ(d) s_m).

For j between 1 and a−1 the weight is −(q−1)/qʲ. At j = a it is
−q²/(m(q+1)). Substitution gives the displayed limit. As a further
check, |H[e]| = e gcd(e,D) on marked rows, so

    E[g |H[e]|] = Σ_{d|e} (e/d) s_(m/d) / s_m²      (e divides m).

## Decode at fixed level

Replacing every x(k)/x(a) by one bounds the deficit above. At a = 1
this bound is 1/(q²(q²−1)). Increasing a replaces the bound b by
(b+q)/q⁵, which decreases it toward q/(q⁵−1). Thus 71/72 ≤ A ≤ 1.

Eventually the unique nonnegative power x of q with 0.9 ≤ xF ≤ 1.1
is x(a), since consecutive powers differ by a factor of at least three.
Round the expression below to the nearest integer.

    (q^(5a) x (1−x F) − q³/(q²−1)) / q.

Its limit is Σ q^(5k) x(k) over 1 ≤ k < a. For example an absolute
frequency error in F at most q/(4 q^(5a) x²) gives rounding error at
most 1/4 before rounding and suffices for the first step too. Read the
base-q ones in increasing order. Subtracting 5k from the exponent of the k-th one (units have exponent zero) gives log base q of x(k). These
positions differ by at least five since x(k) is nondecreasing. For a = 1
there are no lower layers. Consecutive differences of the recovered
logarithms, starting at zero, count the cyclic summands of Sha[m] of
length at least k, i.e. order at least qᵏ.

## Independent check with multiplicities

Let Z_m be m² times the number of global classes passing the test,
with Z_1 = 1. At fixed odd m,n use the **same** prime for both counts.
Then

    lim mean Z_m Z_n = Σ_{t|gcd(m,n)} φ(t) s_t.

Indeed Z_m = s_m g_m by §3. Work at L = lcm(m,n) and decompose into
prime powers. At a prime with local levels ℓᵃ, ℓᵇ, swap locally to make
a ≥ b. Evaluate on S_(ℓᵇ) using its inclusion into S_(ℓᵃ). The smaller
row acts on its original coordinates, equivalently lift the row and
apply it to the embedded values, which are multiples of ℓ^(a−b).

Fix the first primitive row as above. The second primitive row (u,v)
modulo ℓᵇ moves to (u+vz,vw) for arbitrary z and unit w. For v of
additive order ℓʲ the invariant is u modulo t = ℓ^(b−j). All units
modulo t occur and classify the orbits, since scaling reaches every v
of that order and vz fills the multiples of t. This includes one orbit
at t = 1 and works for b = 0 with the unique level-one row.
Each orbit contributes one expected fixed pair by orbit counting.

Given the first vanishing, the remaining condition is that v kills the
second character restricted to S_(ℓᵇ). Restriction is onto the character
dual of this subgroup by finite abelian duality. Thus the conditional
probability is s_t / s_(ℓᵇ). Multiplying by the first probability
1/s_(ℓᵃ) and the two normalization factors leaves s_t per orbit.
Taking products proves the formula. Möbius inversion in both levels
gives a diagonal moment φ(m)s_m for Σ_{d|m} μ(m/d) Z_d, zero off
the diagonal. A bound o(m) for this diagonal divided by φ(m)m² along
odd prime powers would force finite odd Sha. An element of order m
alone contributes m, and bounded orders lie in one finite torsion group.

## Reproduce

Run `python3 -IB torsor-frequency.py` in the [checks directory](https://github.com/1337isnot1337/bsd-further/tree/main/strong-bsd/checks).
The script enumerates all 3,888 invertible matrices modulo nine and
all maps from C₉ × C₉ × C₃ to C₉², merging equal row masks with exact
multiplicities. The 229,582,512 cases give 51839/157464 for F. It also
checks all three marked averages, all nine mixed moments at levels
1, 3, 9 and 2,178 decodings with errors of both signs. The order-three
generator survives in S_9[3] even though multiplying it by three kills it.

This is a finite model check. Neither it nor the fixed-level proof
bounds the required sample size, decides the global bit efficiently,
gives uniformity at growing levels, or proves finiteness.
