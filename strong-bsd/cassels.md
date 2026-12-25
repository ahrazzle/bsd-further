# Three quadratic fields above a rational curve of rank two

Consider the curve of conductor 19040

```math
E:\quad y^2=x(x-10)(x-17)
```

and write $`K=\mathbb Q(\sqrt D)`$ for each field in the table. The proposed descent arguments and the period calculation give the following comparisons. They require independent review.

| $`D`$ | $`\sqrt D L(E_D,1)/\Omega_E`$ | $`B_K/B_{\mathbb Q}`$ | Two-primary part of $`\mathrm{Ш}(E/K)`$ | Descent |
|---:|---:|---:|---|---|
| 4822161 | 1024 | 16 | $`(\mathbb Z/4)^2`$ | [Pairing on two classes](notes/cassels-full-pair.md) |
| 86367369 | 16384 | 256 | $`(\mathbb Z/2)^4\oplus(\mathbb Z/4)^2`$ | [Additional factors of order two](notes/cassels-period-field.md) |
| 15121 | 576 | 9 | Trivial | [A nonsingular four-dimensional pairing](notes/cassels-odd.md) |

Here $`E_D`$ denotes the quadratic twist and $`B_F`$ denotes the normalized leading term in rank two,

```math
 B_F=\frac{L''(E/F,1)\,\#E(F)_{\rm tors}^2}
 {2\,\Omega_F\,R_F\prod_v c_v}.
```

The period includes the field discriminant and all real components. The height is the full logarithmic $`x`$-height summed over the field. In these cases the original bad primes split, the rational points generate the free lattice over the field and the torsion order stays four. The regulator is multiplied by four. With the rational finite Tamagawa product 16 this gives

```math
 \frac{B_K}{B_{\mathbb Q}}=\frac{\sqrt D L(E_D,1)}{64\Omega_E}.
```

## What is exact

The [period argument](notes/cassels-period-proof.md) starts from interval enclosures of 13,824 edge integrals. It constructs an integral character on a tree of cusps and checks Hecke identities using the error bounds on a finite set of generators. The passage from proportionality to equality uses the optimal quotient, integrality of its differential multiplier and the bound on cyclic isogenies in §4. The [integer paths](checks/cassels-period-path.cc) use that argument and the [rounded table](checks/cassels-period-table.txt). This is how the argument would certify the three central values and hence their ratios in the table.

The [two-descent](notes/cassels-full-two.md) and the [calculation over a quadratic extension](notes/cassels-tower.md) supply the arithmetic side. For $`D=15121`$ there is also a [three-descent](notes/cassels-three.md) producing two independent classes in the minus eigenspace. This accounts for a subgroup of order nine. It gives no upper bound on its own.

## A proposed upper bound and a second rank-two curve

The [odd-prime bound](notes/three-bound.md) uses Kato's integral Euler system inequality to bound the order on each rational twist by the odd part of its central value ratio, prime by prime away from two. If this argument and the descents above hold, the full orders on the rational twists are 4, 4 and 144. Over each field the additional group beyond the rational base then has exactly the order in the ratio column. This uses the two-primary field computation and the splitting of the odd parts under the quadratic isogeny.

For $`D=15121`$ write $`A=E_D`$ and $`B=E_{-3D}`$. The [rational points on the companion](notes/cassels-companion.md) give two independent classes. The [conductor-27 calculation](notes/companion-three.md) seeks the matching upper bound on the three-Selmer dimension. Its finite check is an odd modular symbol sum of valuation four. Two powers come from a local norm calculation and one from the finite local image of every residual global class. The remaining power bounds the size of a matrix for global cohomology. If the comparison holds, $`\mathrm{Ш}(B)[3^\infty]=0`$.

The [strict three-descent](notes/cassels-lines.md), [unit calculation](notes/cassels-units.md), [explicit ideal classes](notes/cassels-incidence.md) and [order-nine decomposition](notes/cassels-nine.md) relate these two bounds to the three-primary class groups of two octic fields. The proposed groups are $`(\mathbb Z/3)^2`$ and $`\mathbb Z/3\oplus\mathbb Z/9`$. The implication from the Selmer bounds is independent of the conditional outputs of the two large class group computations. A [smaller field calculation](notes/cassels-base-three.md) gives a separate three-descent on the base.

Over $`K=\mathbb Q(\sqrt{-45363})`$ the [rank-four comparison](notes/cassels-four.md) gives two interpretations of the same six-dimensional two-Selmer space. On $`E/K`$ the rank is four. On $`A/K`$ it is zero and the proposed two-primary group is $`(\mathbb Z/4)^4`$. The odd-prime bound would give a full order of 2304 on $`A/K`$ and a relative factor of 144 for $`E`$ on passing from $`K`$ to $`K(\sqrt{15121})`$.

## Cyclic extensions

The [single-prime bound](notes/prime-selmer.md) uses a prime $`q\equiv1\pmod p`$ and a character of order $`p`$ to test the residual Selmer group of the original curve. A nonzero quadratic coefficient in the character sum is enough in rank two when the constant term vanishes and the linear term is zero modulo $`p`$. The [local correction](notes/prime-selmer-local.md) also treats unramified characters at a coefficient prime where the reduction has points of order $`p`$. The [integral field argument](notes/prime-selmer-fields.md) carries the same test through every layer of $`p`$-power degree at this conductor.

For each of the 9,591 odd primes below 100,000 the [table](checks/prime-selmer.csv) gives an auxiliary prime and a nonzero quadratic coefficient. If the integral bound holds, the two-descent and these witnesses exclude every prime below 100,000 from the rational Tate–Shafarevich group. The bound gives no cutoff on possible larger prime divisors.

The [eleven small fields](notes/prime-selmer-exact.md) have degrees 3, 5, 7, 9 and 11. Their exact period products give $`\mathcal B_F/\mathcal B_{\mathbb Q}=1`$. One two-descent uses an 18-column binary matrix because unit signatures have rank four in the degree-seven field of conductor 29. With the integral odd-prime argument, restriction would identify the entire Tate–Shafarevich groups in all eleven examples.

The [cyclotomic calculation at three](notes/cassels-cyclotomic.md) works with the ramified character at the coefficient prime. It gives a proposed [group structure](notes/cassels-cyclotomic-groups.md) on the companion and a [four-twist comparison](notes/cassels-cyclotomic-four.md) after adjoining the two square roots. In the [first real cubic layer](notes/cassels-cyclotomic-cubic.md) the negative twist by three gains two points. The combined field has rank six from that layer on. The [two-descent](notes/cassels-cyclotomic-two.md) gives stability at two, with the starting layer depending on the twist.

For the base curve the [first cubic layer](notes/cassels-cyclotomic-exact.md) has proposed relative factor one. The [degree-nine field](notes/cassels-cyclotomic-odd.md) has relative factor nine and a proposed additional group $`(\mathbb Z/3)^2`$. The same argument gives a rank-zero comparison with full order 11664 for the twist by 15121 over the real cubic field. These statements use the cohomology and period comparisons, whose proof status is recorded in the notes.

## Tame characters and determinants

The [augmentation argument](notes/tame-augmentation.md) works in the largest elementary abelian quotient of each squarefree modulus, including when the Selmer dimension is at least the coefficient prime. In the [common determinant argument](notes/tame-bockstein.md), the obstruction to lifting a Selmer class in a character direction is a symmetric pairing. Its determinant gives the proposed leading form up to a scalar in every positive dimension. In dimension two at three one also needs a plane on which the form is anisotropic.

For the basis $`(1,12),(8,12)`$, the [finite height formula](notes/tame-height.md) and the [complete calibration](checks/tame-bockstein.py) give scalar two for each odd prime below 100,000, using the connected real period. The [unit comparison](notes/tame-units.md) shows why individual character norms alone cannot determine a leading scalar in general.

The [five pairs of primes](notes/tame-plane.md) give composita in which the cyclic subfields have no new primary classes yet the full field does. The [larger fields](notes/tame-towers.md) have a proposed formula for every elementary divisor. For the two degree-81 fields ramified at 163 and 3079, the three-primary group in their compositum has 108 factors of order 3, 36 of order 27, 12 of order 243 and 4 of order 2187, subject to the stated inputs.

## What remains

The [real interval calculation](notes/cassels-full-analytic.md) gives $`|B_{\mathbb Q}-1|<10^{-49}`$. Its integrality is unknown. Every equation in the table remains unchanged if all four leading terms are scaled by the same positive number. Certifying the central twist values therefore leaves an absolute comparison with the rational regulator and the odd part of the rational Tate–Shafarevich group.

The [reproduction guide](checks/README.md#pairings-descents-and-periods) includes the integer paths, the interval computations and the local arithmetic tests. The [index](INDEX.md#higher-pairings-and-quadratic-signs) also lists the more general proposals for higher pairings, quadratic signs and averages.
