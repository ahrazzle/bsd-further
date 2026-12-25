# Direct tame moments through the ninth power of 11

Take $`E:y^2=x(x-10)(x-17)`$, $`p=11`$, $`N=19040`$. Use the lifts $`W_{ij}`$ over twice the basis points in [`tame-border.md`](tame-border.md), and the real modular symbols $`k_q(a)`$ in **connected** period units. Here we only use primes $`q`$ of good reduction with
```math
m=11^n\mid q-1,\qquad 11\nmid h=\#E(\mathbb F_q).
```
The proposed identity (2) of that note and one of the rows below imply
```math
c_{11}\equiv 2\bmod 11^9.
```
The numerical congruences between the modular and point quantities can be tested without assuming the comparison. They are independent of the ordinary height calculation in [`tame-sigma.md`](tame-sigma.md).

## 1. The two coefficients

Fix a primitive root $`g\bmod q`$, and let $`w(g^j)=j\bmod m`$. In the quotient $`(\mathbb Z/m)[X]/(X^3)`$ use $`[z]\mapsto(1+X)^{w(z)}`$. This is well-defined since $`m`$ is odd. For a cyclic group of order $`m`$ with augmentation ideal $`J`$, the coefficient of $`X^2`$ identifies $`J^2/J^3`$ over $`\mathbb Z_{11}`$ with $`\mathbb Z/m`$. Indeed $`(g-1)^2`$ generates the quotient, multiplication by $`g-1`$ in the relation $`g^m=1`$ shows it is killed by $`m`$, and its image is 1 in this coefficient.

At a single prime the correction in $`A_q`$ vanishes by $`\Theta_1=0`$. Write
```math
m_q=\sum_{a\in\mathbb F_q^\times}
                      \binom{w(a)}2 k_q(a),\qquad
       T_{ij}=w\!\left(\operatorname{red}_q[h]W_{ij}\right).
```
In the second formula the reduction is in the torus. Since $`h`$ is invertible modulo $`m`$, the labels of the strict columns $`WU`$ of [`tame-border.md`](tame-border.md) give the matrix $`TU/h`$ modulo $`m`$. Also $`\det U`$ divides $`h`$. The coefficient of $`R_q`$ is therefore
```math
\frac h{\det U}\det(TU/h)=\frac{\det T}h .
```
The predicted congruence becomes
```math
-4h\,m_q\equiv c_{11}\det T\pmod m.              \tag{1}
```
Changing the primitive root multiplies both sides by the same squared unit, since the constant and linear terms on the symbol side vanish.

## 2. Results

The trace $`a_q`$ gives $`h=q+1-a_q`$. Determinants and moments are least nonnegative residues modulo $`11^n`$.

| $`n`$ | $`q`$ | $`g`$ | $`a_q`$ | $`h`$ | $`\det T`$ | $`m_q`$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 23 | 5 | −8 | 32 | 1 | 6 |
| 2 | 1453 | 2 | 14 | 1440 | 89 | 39 |
| 3 | 2663 | 5 | 48 | 2616 | 788 | 703 |
| 4 | 673487 | 5 | 624 | 672864 | 9830 | 4033 |
| 5 | 2898919 | 6 | −1864 | 2900784 | 33225 | 142529 |
| 6 | 21258733 | 5 | −6886 | 21265620 | 177795 | 244194 |
| 8 | 1286153287 | 3 | −31704 | 1286184992 | 13010445 | 116924972 |
| 9 | 4715895383 | 5 | 63368 | 4715832016 | 1121680210 | 553456378 |

All eight determinants are units, and $`-4h\,m_q/\det T=2\bmod 11^n`$ on every row. The depth-eight and depth-nine rows also test the congruence modulo $`11^7`$ by reduction.

## 3. Reproduction and integer bounds

The program [`tame-precision.py`](../checks/tame-precision.py) verifies the torus labels using the two-point section calculation in [`tame-bockstein.py`](../checks/tame-bockstein.py). It tests membership in each power class by exponentiation, checks the listed primes, generators and traces, and sums both halves independently with the reverse path algorithm through depth three. With the optional executable [`tame-precision.cc`](../checks/tame-precision.cc) it can also regenerate all the forward sums. These use the odd-denominator edge table of [`cassels-period-proof.md`](cassels-period-proof.md) and the recurrence of [`cassels-full-analytic.md`](cassels-full-analytic.md) §3. The first six rows form the default range. The final row alone uses $`2{,}357{,}947{,}691`$ paths.

The executable checks zero total mass and zero linear coefficient modulo $`m`$, with the mass checked as an integer. As $`w(-1)=0`$ and $`k_q(a)=k_q(-a)`$, the folded sum is
```math
m_q=\sum_{j=0}^{(q-3)/2}(j\bmod m)^2 k_q(g^j)
                                                     \pmod m .
```
The square is reduced before multiplication by the symbol.

Here is a bound for the signed 64-bit operations. Each edge has absolute value at most 6. During a path the remainders decrease strictly in absolute value, giving at most $`q`$ edges. For the *completed* symbol a better bound follows by removing parabolic subpaths. After the initial quotient let $`x,y`$ denote the current signed Euclidean pair. A step with $`|x|\ge 2|y|`$ at least halves the first absolute entry, so there are at most 33 such steps. In each remaining stretch $`1<|x/y|<2`$, the quotients alternate $`2,-2`$ or $`-2,2`$, since subtraction reverses the sign of the ratio. On consecutive convergent columns a pair acts on the right by the product of
```math
\begin{pmatrix}b&1\\1&0\end{pmatrix},
                  \quad
                  \begin{pmatrix}-b&1\\1&0\end{pmatrix},
                  \qquad b=\pm2.
```
The product has determinant one, trace $`-2`$, and its $`N`$-th power is the identity modulo $`N`$ by the square-zero relation for the product plus the identity and evenness of $`N`$. Conjugating this power by the initial column matrix gives a parabolic in $`\Gamma(N)`$ carrying the start to the end of the $`2N`$ steps. Its period is zero. Indeed the difference of primitives under this element is constant, and at its fixed rational cusp the difference vanishes. Each such subpath can therefore be discarded when bounding the total.

Thus $`|k_q(a)|\le 6(34+34\cdot 2N)<8\cdot10^6`$. Even the sum of the absolute values on a folded row is below $`2\cdot10^{16}`$. The maximum $`m`$ is $`2357947691`$, so $`m^2<2^{63}`$, and products of a reduced residue with a completed symbol are also within range. Quotients have magnitude at most $`q+1`$, the denominator recurrence uses residues below $`N`$, and the product of a quotient by its divisor has magnitude at most $`2q`$. The table lookup uses a product below $`N^2`$.

The separate computation in [`tame-ordinary.md`](tame-ordinary.md) evaluates an ordinary analytic coefficient and a unit-root height determinant to higher precision. Its interpretation as a test of this same unit uses the comparison with the cyclotomic connecting map in [`tame-splitting.md`](tame-splitting.md). Neither test determines an element of $`\mathbb Z_{11}`$ from finitely many residues.
