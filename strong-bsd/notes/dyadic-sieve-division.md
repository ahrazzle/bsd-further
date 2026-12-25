# Checking the alternate additions with division polynomials

Use $`P,L,M`$ and the tower generators of [`dyadic-sieve-local.md`](dyadic-sieve-local.md). At the primes below the first addition formulas used by the sieve did not certify a result in every factor. We give a second local certificate which needs neither the alternate addition formula nor the precomputed matrix for the action of $`T_0`$. It computes a formal parameter separately on **all sixteen points** in the basis of [`dyadic-rank-thirty-three.md`](dyadic-rank-thirty-three.md).

| $`p`$ | $`a_p`$ | $`d`$ | Rank |
| ---: | ---: | ---: | ---: |
| 205441 | 343 | 2 | 16 |
| 108626689 | -12994 | 2 | 16 |
| 113729729 | 9985 | 2 | 16 |
| 347390081 | -22638 | 1 | 16 |
| 534185473 | -13702 | 1 | 16 |
| 1811412353 | 63192 | 2 | 16 |

## 1. A single annihilator

Let $`R=\mathcal O_{B_6}/p^2`$ and $`D=R[b]`$, where $`b^2=\gamma`$. Here $`D`$ denotes only the quadratic extension, with no $`i`$ adjoined. The calculation in [`dyadic-sieve-division.py`](../checks/dyadic-sieve-division.py) expresses the powers $`1,v,\ldots,v^{32}`$ in the degree-32 basis of the tower. It uses the first 32 powers to form a change of basis and the last to find a monic equation $`f(v)=0`$. Both the determinant of the change and the discriminant of $`f`$ are units at each listed prime. Reduction gives the full ring $`R=(\mathbb Z/p^2)[v]/(f)`$. All coordinates used below are integral there.

For $`q=p^d`$ test in $`R/p`$ that
```math
v^q=v,\qquad \gamma^{(q-1)/2}=1 .
```
The first test embeds each residue field of $`R`$ into $`\mathbb F_q`$. The second ensures that all the square roots in $`D/p`$ lie there too. Thus $`n=\#E(\mathbb F_q)`$ annihilates $`E(D/p)`$. The program computes the initial trace with PARI and can be cross-checked against the certified prime traces in the main calculation. On doubling the degree use $`a_{q^2}=a_q^2-2q`$.

Since $`pD`$ is square zero, the map
```math
Q\longmapsto \frac{1}{p}(-X/Y)([n]Q)\bmod p
```
on $`E(D)`$ is additive and kills $`pE(D)`$. Here $`X=36x+12,\ Y=108(2y+1)`$, and the quotient by $`p`$ takes $`pD`$ to $`D/p`$. We need no hypothesis that $`n`$ be a unit at $`p`$. Properness gives reduction on all of $`L`$. The basis points have $`X\in R,\ Y=bZ`$ with $`Z\in R`$. After removing the common factor $`b`$, the map takes these points into $`R/p`$.

## 2. Computing a column

On $`Y^2=X^3-3024X+46224`$ use the usual division polynomials $`\psi_j`$. Put $`W_j=\psi_j`$ for odd $`j`$, and take the polynomial $`W_j=\psi_j/(2Y)`$ for even $`j`$ before evaluating. Thus no inversion of $`Y`$ is needed. With $`h=4Y^2`$, the recursions are
```math
\begin{aligned}
 W_{2k}&=W_k(W_{k+2}W_{k-1}^2-W_{k-2}W_{k+1}^2),\\
 W_{2k+1}&=\begin{cases}
    h^2W_{k+2}W_k^3-W_{k-1}W_{k+1}^3 & k\text{ even},\\
    W_{k+2}W_k^3-h^2 W_{k-1}W_{k+1}^3 & k\text{ odd}.
 \end{cases}
\end{aligned}
```
Keeping nine consecutive values around each binary prefix of $`n`$ suffices. Values with indices zero through four are initialized directly.

Set $`K=W_{n+2}W_{n-1}^2-W_{n-2}W_{n+1}^2`$. The program verifies $`\psi_n^2=0`$ and that $`K`$ is a unit. The usual multiplication formulas give
```math
\phi_n=X\psi_n^2-\psi_{n-1}\psi_{n+1},\qquad
 \omega_n=
 \begin{cases} K/2 & n\text{ even},\\YK & n\text{ odd}.\end{cases}
```
If $`n`$ is odd, $`Y`$ must be a unit, since a zero in any residue field would give a nonidentity point of order two in an odd order group. Thus the ordinary projective coordinates
$`(\phi_n\psi_n:\omega_n:\psi_n^3)`$ are defined in every factor. Their parameter at the origin satisfies
```math
\frac{1}{b}(-X/Y)([n]Q)
              =-\frac{\phi_n\psi_n}{b\omega_n}
              =\frac{4Z W_{n-1} W_n W_{n+1}}{K}\quad\text{in }R .
```
The program checks that all 32 coefficients are multiples of $`p`$, then divides each by $`p`$ to get a column over $`\mathbb F_p`$.

The columns for $`P,S_1(T_0)P,\ldots,S_{15}(T_0)P`$ have rank sixteen in each row of the table. They therefore give an injection on $`M/pM`$ through $`L/pL`$, so none of the listed primes divides $`[L:M]`$. The argument for 127 uses the separate reduction in §4 of [`dyadic-sieve-local.md`](dyadic-sieve-local.md).
