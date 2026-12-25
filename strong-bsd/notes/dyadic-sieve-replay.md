# Saturation and the rank-thirty-three formula in degree 64

Let $`E:y^2+y=x^3+x^2-2x,\ A=E^{(-1)}`$. Let $`H_7/\mathbb Q(i)`$ be the ring class field of conductor 128. Write $`B_7`$ for the fixed field of the odd reflection $`\sigma^{-1}c`$ of [`dyadic-reflection.md`](dyadic-reflection.md), where $`c`$ is complex conjugation. Equations for $`B_7`$ are given in §1 of [`dyadic-rank-thirty-three.md`](dyadic-rank-thirty-three.md). This is a totally imaginary field of degree 64.

**Inputs.** Use the CM tower and descent arguments of [`dyadic-tower.md`](dyadic-tower.md) and [`dyadic-reflection.md`](dyadic-reflection.md), including its appendix, the base calculations of [`dyadic-base.md`](dyadic-base.md), and the rank and index results through [`dyadic-rank-seventeen.md`](dyadic-rank-seventeen.md). The analytic inputs include the split explicit Gross–Zagier formula of Cai–Shu–Tian and the October 7 low-Selmer-corank formula for the three rational twists by $`-1,2,-2`$, as specified in §1 of [`dyadic-reflection.md`](dyadic-reflection.md). We use the bounds and point identification cited in §1 below. These research arguments and the computation require independent review.

For the full regulator with heights relative to $`F`$, the BSD period including the field discriminant and finite differential corrections, and the finite Euler product, use
```math
\Delta_X(F)=
       \frac{L^*(X/F,1)\ \#X(F)_{\mathrm{tors}}^2}
            {\Omega_X(F)\operatorname{Reg}_X(F)\prod_{w\ \mathrm{finite}}c_w(X/F)}.
```
Here $`L^*`$ is the leading Taylor coefficient, so the factorial is included. Under the stated inputs we obtain
```math
\boxed{\begin{gathered}
         J_7=s_7=1,\qquad
         \Delta_A(B_7)=\#\mathrm{Ш}(A/B_7)=1,\\
         \Delta_E(B_7)=\Delta_E(\mathbb Q),\qquad
         \mathrm{Ш}(E/B_7)\simeq\mathrm{Ш}(E/\mathbb Q)
                   \quad\text{by restriction}.
 \end{gathered}}                                                     \tag{1}
```
Both curves have analytic and algebraic rank 33 over $`B_7`$ and trivial torsion. In particular the twist satisfies the full leading-term formula over this field. The second line leaves exactly the rational rank-two comparison on the original curve.

## 1. What the finite calculation must prove

Let $`L`$ be the kernel of the relative norm on $`E(B_7)`$ down to $`B_6`$. Write $`P`$ for the point of [`dyadic-rank-thirty-three.md`](dyadic-rank-thirty-three.md) and $`T_0=\rho+\rho^{-1}`$ using the rotation specified there. The lattice $`M=\mathbb Z[T_0]P`$ has rank sixteen and $`[L:M]=8J_7`$ with $`J_7`$ odd. We use the following bounds in succession.

* The grouped character means in [`dyadic-seventh.md`](dyadic-seventh.md) give (5) there. Every prime divisor $`p`$ of $`J_7`$ satisfies $`p\equiv\pm1\bmod32`$.
* The rank-eight estimate in [`dyadic-packing.md`](dyadic-packing.md) gives $`p<42\,882`$ for $`p\equiv31,33\bmod64`$.
* The rank-sixteen estimate in [`dyadic-ternary.md`](dyadic-ternary.md) gives $`J_7<3\,633\,047\,000`$.

At a candidate prime other than 127, §1 of [`dyadic-sieve-local.md`](dyadic-sieve-local.md) constructs an additive map on the reductions modulo $`p^2`$ of the global points. The Frobenius polynomial takes each point into the kernel of reduction modulo $`p`$. Its parameter there divided by $`p`$ is linear modulo $`p`$ and kills $`pL`$. The rank test measures the images of $`P,T_0P,\ldots,T_0^{15}P`$. Rank sixteen implies that $`M/pM\to L/pL`$ is injective, hence $`p\nmid[L:M]`$.

The local test and its trace validation are given in §§2–3 of that note. At 127 the input denominator is a nonunit. The test in §4 uses the group of order $`4572=36\cdot127`$ at a degree-one place above 4507. Every one of the sixteen simple summands modulo 127 has nonzero image after multiplication by 36. This excludes 127.

## 2. Coverage and outcomes

The transport file for each half-open interval contains 12 bytes per prime, with the prime and a proposed Frobenius trace in little-endian order. The C++ driver sieves the prime set independently and checks each proposed trace before using it. In particular it can reject an erroneous trace even when it satisfies the Hasse bound. The [range table](../checks/dyadic-sieve-ranges.tsv) records both SHA-256 digests for each of 37 intervals, one for the input stream and one for the complete text output. Every interval ends at the start of the next, from 2 to the strict upper bound.

| Calculation | Count |
| --- | ---: |
| $`p\equiv 1,63\bmod64,\ p<3\,633\,047\,000`$ | 10,833,200 |
| $`p\equiv31,33\bmod64,\ p<42\,882`$ | 284 |
| Total candidate primes | 10,833,484 |
| Traces certified by counting directly | 36 |
| Rank sixteen with the first addition formulas | 10,833,477 |
| Rank sixteen using the alternate additions | 6 |
| Separate check at 127 | 1 |
| Unresolved primes | 0 |

The direct counts are a subset of the prime total. The last four rows partition it. For the six alternate cases [`dyadic-sieve-division.md`](dyadic-sieve-division.md) also obtains rank sixteen by a multiplication map and division polynomials applied to the original sixteen points. The last interval $`[3\,600\,000\,000,3\,633\,047\,000)`$ had 93,611 candidates. A separate build and fresh trace generation on a second machine gave identical input and output for that interval.

For an independent count, fix the inclusive bound $`N`$ one below either strict cutoff. On the distinct quotients $`v=\lfloor N/j\rfloor`$ and the sixteen odd pairs $`\{\pm a\}\bmod64`$ start with $`C(v,a)`$ equal to the count of odd integers from 3 to $`v`$ in that pair. Handle the odd primes $`p\le\sqrt N`$ in increasing order. In decreasing order of $`v\ge p^2`$ replace
```math
C(v,a)\ \longleftarrow\ C(v,a)-
       \big(C(\lfloor v/p\rfloor,a p^{-1})-C(p-1,a p^{-1})\big).
```
Indeed the removed numbers are precisely $`p k`$ with $`k\ge p`$ and no prime factor below $`p`$. The smaller arguments are present in the same table and still have their old values. Through $`\sqrt N`$ all integers occur as arguments, and the test for the next prime is that the count vectors at $`p`$ and $`p-1`$ differ. This gives the first two rows without enumerating the large primes.

The coverage check validates the boundaries, totals and independent count. To repeat the local arithmetic use the [full replay](../checks/README.md#full-degree-64-replay). The digests alone certify neither the traces nor the ranks.

## 3. Consequences

The computation excludes every prime divisor allowed in §1. Hence $`J_7=1`$. By (2) of [`dyadic-rank-thirty-three-basis.md`](dyadic-rank-thirty-three-basis.md) the point $`Q`$ there and its fifteen translates generate the entire relative lattice. The same note gives integral bases over $`B_7`$ and $`H_7`$.

The relative arithmetic result in (1) of [`dyadic-reflection.md`](dyadic-reflection.md) gives $`s_7\mid J_7`$, so the new odd-primary Sha groups vanish for both signs. The two-primary groups already vanish by that note. On odd-primary groups restriction and corestriction identify the old part with the preceding layer since their composite is multiplication by two. On leading coefficients the factors relative to $`B_6`$ are $`J_7^2=1`$ by (2) of the reflection calculation. Thus the rank-seventeen result at $`B_6`$ gives (1).

One can also pass to $`H_7=B_7(i)`$. The two rational signs for the quadratic extension are $`E/B_7,A/B_7`$. On odd-primary groups the same restriction argument applies and on two-primary groups use the tower vanishing. The sum and difference isogeny on the two signs has degree a power of two. The finite-isogeny volume argument in §5 of [`dyadic-reflection.md`](dyadic-reflection.md) therefore applies, since torsion and two-primary Sha vanish on each side. Consequently
```math
\Delta_E(H_7)=\Delta_E(\mathbb Q),\qquad
        \mathrm{Ш}(E/H_7)\simeq\mathrm{Ш}(E/\mathbb Q).
```
The rank here is 66. No finiteness assertion about $`\mathrm{Ш}(E/\mathbb Q)`$ is needed in these two identities.

The companion calculation is in [`dyadic-sieve-replay.py`](../checks/dyadic-sieve-replay.py).
