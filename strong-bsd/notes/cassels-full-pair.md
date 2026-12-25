# A pair of order-four factors above a rank-two rational curve

Computation, pending independent review. Use the rational curve $`E:y^2=x(x-10)(x-17)`$ and its two twists from [`cassels-full-two.md`](cassels-full-two.md) §5. The standard input for this note is Cassels's explicit two-descent pairing for full rational two-torsion, in its conic tangent form. The purpose is to compute the whole two-primary group without assuming that a higher rational Selmer layer is trivial.

Write $`A=681,\ B=7081,\ c=1`$ or $`86521,\ d=ABc`$. Then with $`K_d=\mathbb Q(\sqrt d)`$, the results are
```math
\begin{aligned}
  \operatorname{rank} E(K_d)&=2,\\
 \mathrm{Ш}(E/K_{4822161})[2^\infty]&\simeq(\mathbb Z/4)^2,\\
 \mathrm{Ш}(E/K_{417218191881})[2^\infty]&\simeq
                         (\mathbb Z/2)^4\oplus(\mathbb Z/4)^2 .
 \end{aligned}                                                      \tag{1}
```
These are assertions about the algebraic groups. No central-value input or finiteness of odd Sha is used.

## 1. The two classes on each twist

On $`E_d:y^2=x(x-10d)(x-17d)`$ use the three factors as Kummer coordinates with square product. For the two non-torsion basis directions of the original Selmer space, solving (3) of the full-two note gives the respective classes
```math
\alpha=(A,-c,-Ac),\qquad
              \beta=(2Ac,-2Ac,-1).
```
They correspond under the isomorphism there to $`(1,-1),(2,-2)`$ in the first two coordinates. The torsion classes on $`E_d`$ correspond to the original torsion since projecting off the new valuations in $`(170,-10d),(10d,-70)`$ restores the original values. Thus $`\alpha,\beta`$ give a basis modulo torsion. The direct binary computation in [`cassels-full-two.py`](../checks/cassels-full-two.py) gives the same lifts.

## 2. The tangent forms

For a triple $`b=\alpha`$ let $`e_1=0,e_2=10d,e_3=17d`$. The three conic equations in $`(t,z_1,z_2,z_3)`$ are
```math
H_i=(e_j-e_k)t^2+b_j z_j^2-b_k z_k^2=0,
                           \qquad (i,j,k)\ {\rm cyclic}.
```
Equivalently the quantities $`b_j z_j^2+e_j t^2`$ agree. The omitted coordinate is unused when taking a tangent. Use the following rational points on the individual conics.

| Conic | $`c=1`$ | $`c=86521`$ |
|---|---|---|
| $`H_1`$ | $`(1,0,2043,236)`$ | $`(1,0,2043,236)`$ |
| $`H_2`$ | $`(1,64,0,341)`$ | $`(1,86521,0,184)`$ |
| $`H_3`$ | $`(5,857,26559,0)`$ | $`(247,86521\cdot61,681\cdot2423,0)`$ |

For each $`i`$ take the polar form $`L_i`$ at this point, dividing its integer coefficients by their positive gcd. The rows are
```math
\begin{array}{c|rrrr}
 &t&z_1&z_2&z_3\\ \hline
 L_1&-49567&0&-3&236\\
 L_2\ (c=1)&120377&-64&0&-341\\
 L_3\ (c=1)&-354050&857&39&0\\
 L_2\ (c=86521)&120377&-1&0&-184\\
 L_3\ (c=86521)&-17490070&61&2423&0
 \end{array}
```
Scaling rational tangent forms does not change the global pairing by reciprocity.

In the stated Cassels formula the bit is the sum over places $`v`$ of the three Hilbert bits $`[L_i(P_v),\beta_i]_v`$, where $`P_v`$ is a common local solution avoiding the tangent zeros. Outside $`2,5,7,17`$, infinity and the primes of $`d`$, all conics have good reduction and all $`\beta_i`$ are units. At such an odd prime take primitive integral coordinates for the common solution. Each conic projection stays primitive: otherwise $`t`$ and two coordinates would vanish modulo the prime, forcing the remaining coordinate to vanish. The primitive tangent evaluates to even valuation when nonzero. Indeed the nonsingular integral ternary form with a primitive isotropic vector splits off a unimodular hyperbolic plane at this odd prime. In coordinates $`uv=\lambda w^2`$ with $`\lambda`$ a unit and the tangent $`v=0`$, the assertion follows by primitivity and the equation. Thus these places give zero.

## 3. The local computation

Run [`python3 -B cassels-full-pair.py`](../checks/cassels-full-pair.py). At $`2,5,7,17`$ use $`t=1`$ and the common abscissa $`d`$. At primes of $`A`$ take abscissa $`10d`$, at primes of $`c`$ take zero, and at primes of $`B`$ take $`t=0`$ and common value one. All nonzero square roots used for the $`z_i`$ are roots of local units at these places. The script lifts the roots to 12 digits at odd primes and 32 digits at 2. The latter determine true roots to at least 31 digits since the derivative has valuation one. It uses only signs giving valuations of the three tangent forms strictly below the precision minus four, leaving at least three bits of the two-adic unit and at least one digit elsewhere. It also checks the sum in reverse order of sign choices. At infinity use abscissa $`d`$ and all three negative roots; $`L_2`$ is positive and $`L_3`$ negative, giving bit one. Also $`L_1=-49567+9\sqrt{AB}-944\sqrt B<0`$.

| $`c`$ | Finite places with odd sum of the three bits | Infinite bit | Total bit |
|---:|---|---:|---:|
| 1 | none | 1 | 1 |
| 86521 | 2, 3, 31, 227 | 1 | 1 |

All rational points on the separate conics, the common congruences and the Hilbert bits are checked by integer arithmetic. Simultaneously changing signs of the three non-$`t`$ coordinates in the tangent points and using positive roots at infinity gives the same total. The script treats the conic pairing formula as an input.

Consequently the pairing is perfect on the two-dimensional quotient by the torsion generators. Its radical on the full space has dimension two. The rational Kummer subspace is contained in the radical and already has those two torsion dimensions. Thus $`E_d`$ has rank zero, with $`\mathrm{Ш}(E_d/\mathbb Q)[2^\infty]\simeq(\mathbb Z/2)^2`$. Over the quadratic extension the rank is the sum of the rational ranks. By (2) of the full-two note each of those factors of order two contributes one factor of order four, and the original curve contributes none. There is no divisible two-primary part over the field by the rational calculations and the quadratic isogeny. This proves (1).
