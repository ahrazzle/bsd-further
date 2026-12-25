# Real heights from three explicit tame Heegner moments

Proof proposal for the curve of conductor $`1088`$ and the field $`K=\mathbb Q(\sqrt{-151})`$. Write
```math
E:y^2=x^3+x^2-25x+39,\quad
 P=(-1,8),\quad Q=(7,16),\quad S=(3,0),\quad
 R=\left(-303/49,60\sqrt{-151}/343\right).
```
We use [`leading-unit.md`](leading-unit.md) §§2–5, the rank, integral Kummer and finite unit conclusions of the direct witness calculation, and the rational lattice proof in the companion [`real-1088.md`](real-1088.md). These are proposed arithmetic inputs subject to review. The first two points form a basis modulo rational torsion and $`S`$ generates that torsion. The minus class of $`R`$ is primitive. For instance at the place over 43 with $`\sqrt{-151}\equiv8`$ the order is 40 and $`[8]R=(28,4)`$, so $`R`$ is not a multiple of five. The use of a Poincaré lift below is to evaluate a Kummer cup direction. There is no modular-symbol comparison conjecture in the calculation.

Three split primes
```math
79531,\qquad104761,\qquad108571
```
give three cyclic degree-five fields over $`K`$, each dihedral of degree ten over $`\mathbb Q`$. On each one a first weighted Heegner point defines a real height minimum. These minima are exactly $`H(P),H(Q),H(P+Q)`$ respectively. They recover the full rank-two real regulator. A further prime $`24391`$ gives a nonzero first point class even though the first ordinary logarithmic tangent is zero modulo five.

## 1. The tangent calculation on the finite groups

At each prime $`q`$ used below fix the embedding sending $`\sqrt{-151}`$ to the indicated root $`r_q`$, and a generator $`b_q`$ of $`\mu_5(\mathbb F_q)`$. Define a bit with values in $`\mathbb F_5`$ by
```math
u^{(q-1)/5}=b_q^{\,\lambda_q(u)}\qquad(u\in\mathbb F_q^\times).
```
Use the difference of these logarithms at the two places for the split order-class kernel, with the opposite simultaneous sign allowed. Since the class number is seven, this uniquely extends to a logarithm on the order-class group of conductor $`q`$. It is trivial at the fixed places over $`2,5,17`$. Indeed the ratios of conjugates of
```math
(19+\sqrt{-151})/2,\quad
            (3+\sqrt{-151})/2,\quad
            (11+\sqrt{-151})/2
```
are fifth powers at the selected places. Their norms are $`2^7,2^3\cdot5,2^2\cdot17`$, and in each factorization only a single place over two occurs. Thus first the logarithms of both places over two vanish, then those over 5 and 17.

For a row $`A=P,Q`$ use the Poincaré extension $`G_A`$ of $`E`$ by the multiplicative group with rigidified section $`s_A`$ of divisor
```math
D_A=(S-A)-(S),\qquad s_A(O)=1.
```
Changing the polarization sign convention throughout changes both rows by a common sign. The following lifts over $`R`$ are integral away from the fixed support, writing the torus action multiplicatively:
```math
W_A=s_A(R)\,(3/\beta_A),\qquad
             \beta_P=(5+\sqrt{-151})/2,\quad
             \beta_Q=(55-3\sqrt{-151})/2 .                         \tag{1}
```
Here are the valuations. For a good prime write $`d_V=\max(0,-v(x(V))/2)`$. Both supports of $`D_A`$ have finite integral coordinates, so the order of the rigidified section at $`R`$ is $`d_{R+A-S}-d_{R-S}`$ by intersection with the two sections. There is no vertical constant since its value at $`O`$ is one. The abscissa of $`R-S`$ is $`479/225`$. Outside the fixed support its denominators contribute exactly the divisor of 3. For $`P-S=(1,-4)`$, the abscissa difference is $`-352/49`$, with $`352=32\cdot11`$. For $`Q-S=(5,-8)`$ it is $`-548/49`$, with $`548=4\cdot137`$. At the places over 7 the point $`R`$ reduces to $`O`$, giving no denominator of either sum. At 11 the sum $`R+P-S`$ meets $`O`$ to order one precisely at the root 6 of $`-151`$, where the ordinate of $`R`$ is 4. At 137 the sum $`R+Q-S`$ meets $`O`$ to order one at the root 64, where the ordinate is 8. The abscissa differences have order one there and the ordinates are nonzero. These are exactly the primes dividing $`\beta_P,\beta_Q`$ outside two, since the norms are $`4\cdot11,\ 8\cdot137`$ and the corresponding reductions vanish. This proves (1).

The mixed tangent between $`A`$ and $`R`$, up to a simultaneous sign, is obtained by taking at the two places the difference of the $`\lambda_q`$-values of
```math
\overline W_A-5Y_q ,                     \tag{2}
```
where $`Y_q`$ is any lift of the unique fifth of $`\overline R`$ on the reduction. The expression is in the torus. We explain this identification. A fifth of $`A`$ splits $`G_A[5]`$ geometrically. Changing it by $`V\in E[5]`$ changes the splitting by the Weil character $`e(V,\cdot)`$, by the Poincaré construction. Let $`x,y`$ be Kummer cocycles of $`A,R`$. The Kummer cocycle of $`W_A`$ written in this splitting is $`(k,y)`$ with $`dk=-x\cup y`$, using additive notation for $`\mu_5`$. It is unramified outside the fixed support by (1) and étale division at good primes different from five. This $`k`$ provides precisely the scalar primitive for the conjugate second input $`cy=-y`$, taking an anti-invariant choice of fifth of $`R`$. Such a choice is obtained by averaging with the negative conjugate, using that two is invertible on $`E[5]`$.

At a new place choose a rational local fifth of $`A`$. If the old fifth differs from this one by $`V`$, then $`dV=x`$ locally, and the corrected scalar $`k+e(V,y)`$ is the torus coordinate in the new splitting. This is the local scalar $`U-V\cup cy`$ in the compact cup computation. One may also use the rational local fifth of $`R`$, since changing the lift then changes the local coordinate by a scalar coboundary. Consequently the local cohomology class is the Kummer character of (2). All fifths needed locally exist because $`5\nmid\#E(\mathbb F_q)`$, and reduction commutes with this calculation. Pairing with the new logarithm gives its value on the torus residue by local reciprocity. The two logarithms have opposite signs. This proves the assertion up to a common choice of sign. Equivalently changing the scalar primitive adds an unramified-outside-support Kummer class and changes neither the summed pairing nor the displayed difference, by reciprocity.

## 2. Reproducible values

Put $`h=\#E(\mathbb F_q)`$. One convenient computation of (2) takes $`[h]\overline W_A`$, which is in the torus, applies $`\lambda_q`$, and multiplies by $`h^{-1}\bmod5`$. For the section multiplication use the function
```math
g_{U,V}=\ell_{U,V}/\ell_{U+V,-U-V}
```
of divisor $`(U)+(V)-(U+V)-(O)`$, with the usual vertical and identity conventions and a tangent for doubling. Then the torus correction in adding the section values over $`U,V`$ is $`g_{U,V}(S-A)/g_{U,V}(S)`$. Indeed as a function of $`U`$ it has divisor $`D_A-\tau_V^*D_A`$ and limiting value one at $`O`$, as does the ratio of section values. This can also be checked by intersecting the line at $`S-A`$ and at $`S`$. The same derivation gives the doubling and vertical specializations wherever the evaluations are finite and nonzero.

Two further checks use fifth division. Write $`f_{5,D}`$ for the function with divisor $`5(D)-(5D)-4(O)`$, computed by the same line recurrence. A fifth $`D`$ of $`\overline R`$ gives the representative
```math
\frac{3/\beta_A}{f_{5,D}(S-A)/f_{5,D}(S)} .
```
A fifth $`D'`$ of $`\overline A`$ gives instead
```math
\frac{3/\beta_A}{f_{5,D'}(S-R)/f_{5,D'}(S)} .
```
For the latter, the fifth-power pushout from the extension of $`D'`$ to that of $`A`$ sends its section over $`R`$ to a fifth multiple modulo torus fifth powers. This is because $`R`$ itself has a fifth. The ratio with the section of $`A`$ has divisor $`5D_{D'}-D_A`$ and value one at $`O`$, giving the stated formula.

The script [`mixed-1088.py`](../checks/mixed-1088.py) checks primality, roots, support conditions, point counts, absence of poles in the evaluations and agreement of all three calculations. The two middle pairs below are the exponents of (2) at the chosen place and its conjugate **within each row**. The last two columns are their row differences $`J_P,J_Q`$ and the signed Pfaffian direction in the rational basis.

| $`q`$ | $`r_q`$ | $`h`$ | $`b_q`$ | $`P`$ pair | $`Q`$ pair | $`(J_P,J_Q)`$ | $`(J_Q,-J_P)`$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 24391 | 4464 | 24592 | 19651 | $`(4,0)`$ | $`(3,1)`$ | $`(4,2)`$ | $`(2,1)`$ |
| 34651 | 9242 | 34638 | 33020 | $`(2,0)`$ | $`(4,2)`$ | $`(2,4)`$ | $`(4,3)`$ |
| 79531 | 34198 | 79394 | 50298 | $`(1,1)`$ | $`(0,3)`$ | $`(0,2)`$ | $`(2,0)`$ |
| 104761 | 22499 | 104724 | 32043 | $`(3,4)`$ | $`(4,4)`$ | $`(4,0)`$ | $`(0,1)`$ |
| 108571 | 47567 | 108772 | 66623 | $`(2,3)`$ | $`(1,0)`$ | $`(4,1)`$ | $`(1,1)`$ |

The full mixed linear span already occurs at the first two places. The integral logarithm at 5 has $`(\log P,\log Q)\equiv(4,2)\bmod5`$ in the minimal differential, since the formal parameters of $`[10]P,[10]Q`$ are $`15,20\bmod25`$. Thus the first direction is invisible in the first localized logarithm. Its point class is nonzero by the unit comparison.

## 3. A cyclic tame result, including zero first localization

Here is a general consequence for this curve. Take a pure tame cyclic quotient $`L/K`$ of order $`d=5^n>1`$ in the split tests, with all moving orders at least $`d`$, the fixed support split by the character and the moving local complexes acyclic. Use only moving primes at which the order of the character on inertia is nontrivial, or use the unit Hecke traces to remove unused primes. Suppose its mixed column modulo five is nonzero. This includes all five degree-five examples above.

Let $`\sigma`$ generate $`\operatorname{Gal}(L/K)`$, $`Z\in E(L)`$ be the trace of the CM orbit point to $`L`$, and set
```math
Y=\sum_{j=0}^{d-1}j\,\sigma^j Z,\qquad
             \mathcal N=\sum_{j=0}^{d-1}\sigma^j .
```
Then $`\mathcal N Z`$ is torsion. Indeed the constant Kummer class of a fresh tuple vanishes modulo $`5^a`$ at every depth $`a`$ by the zero central differential, the signed Pfaffian column and the unit comparison. Its trace to the conductor-one orbit is the product of $`a_q-2`$ times that orbit trace, with all factors five-adic units. Consequently the conductor-one trace is torsion, and the Hecke norm relations give the same conclusion at every split conductor here.

The finite unit comparison at degree one, modulus $`d`$, gives
```math
Y\equiv X\bmod d E(L),\qquad X\in E(\mathbb Q),     \tag{3}
```
with $`X\bmod5`$ nonzero on the signed column line. Indeed specialize the tuple to the given cyclic character. In the dual numbers, the linear Pfaffian vector lies in the plus lattice, and multiplication by a unit and localization to the global Kummer complex preserve this linear coefficient since the constant term is zero. The central point lattice is the full compact Selmer lattice by the rank and Sha inputs. Restrict to the ring class field and apply Kummer injectivity. Division descends to $`L`$ since there is no five-torsion in the ring class field. In the one-prime examples the signed lines are precisely the last column in the table.

The conclusions are
```math
\operatorname{rank}E(L)=d+2,\qquad
 \mathrm{Ш}(E/L)[5^\infty]=0,\qquad
 E(L)\otimes\mathbb Z_5\simeq
       \mathbb Z_5[\operatorname{Gal}(L/K)]\oplus\mathbb Z_5^2,    \tag{4}
```
with trivial action on the last two coordinates. For the upper bound, work over $`\mathbb F_5[\operatorname{Gal}(L/K)]=\mathbb F_5[v]/v^d`$, $`v=\sigma-1`$. By Shapiro the degree-one cohomology of the corresponding Kummer complex is the ordinary five-Selmer group over $`L`$. At fixed places this uses complete splitting. At moving places the full complex is acyclic by filtration by the residual trivial coefficient, and elsewhere the usual good conditions are unramified. The minimal model has the same residual size three and is alternating by conjugate duality. Its entries are multiples of $`v`$, with at least one a unit times $`v`$ by hypothesis. Splitting off that pair by simultaneous row and column operations leaves a zero scalar block. Its kernel has dimension $`d+2`$ over $`\mathbb F_5`$.

For the lower bound, put $`M_L=E(L)\otimes\mathbb Z_5`$. The norm relation gives $`v^{d-1}Z=0`$ modulo five, and the derivative of the norm polynomial gives
```math
Y=-\sigma v^{d-2}Z\bmod5.
```
Since (3) is nonzero this supplies a chain of length $`d-1`$. Hence the orbit lattice $`M_0=\mathbb Z_5[\sigma]Z`$ is saturated of rank $`d-1`$ and is isomorphic to $`\mathbb Z_5[\sigma]/(\mathcal N)`$. Indeed the first $`d-1`$ powers of $`v`$ on the generator are independent modulo five, and the integral norm relation supplies the upper bound. The three independent points over $`K`$ lie in the invariant summand rationally, disjoint from the orbit span. This proves the rank and the five-primary Sha assertion by the Kummer sequence.

For the integral module, set $`\Lambda=E(K)\otimes\mathbb Z_5`$, the invariant lattice. With $`B=(Y-X)/d`$ in $`M_L`$ one has
```math
(\sigma-1)B=Z,\qquad \mathcal N B=-X.
```
The map $`\sigma-1`$ carries $`M_L`$ into $`M_0`$ since this holds rationally and $`M_0`$ is saturated. It induces an injection
```math
M_L/(\Lambda+M_0)\longrightarrow M_0/(\sigma-1)M_0
                                        \simeq\mathbb Z_5/d .
```
It is surjective by $`B`$. Extend the primitive $`X`$ to a basis of $`\Lambda`$. Its two companions and the full orbit of $`B`$ generate $`M_L`$ by this quotient calculation. Their number equals the rank, proving (4).

In particular one has a real regulator identity. Use the absolute height pairing $`B_{\rm abs}`$, and write $`\operatorname{Reg}_{\rm abs}`$ for its determinant on the indicated free lattice. Let $`I_L`$ be the integral lattice index of the points over $`K`$ and the orbit of $`Z`$ in the free points over $`L`$. Then $`v_5(I_L)=n`$ by (4) and its proof, and
```math
\operatorname{Reg}_{\rm abs}(E/L)
    =\frac{\operatorname{Reg}_{\rm abs}(E/K)}{d I_L^2}
       \prod_{\chi\ne1}\left(
          \sum_{j=0}^{d-1} B_{\rm abs}(Z,\sigma^jZ)\chi(\sigma)^j\right).
                                                                    \tag{5}
```
Indeed the two spans are orthogonal by the trace. The orbit Gram matrix is circulant with constant-vector kernel and the displayed nontrivial eigenvalues. A principal minor deleting one index equals their product divided by $`d`$, by the adjugate formula. The norm relation is the sole primitive integral relation among the orbit vectors modulo torsion.

## 4. Three real minima

For each of the last three primes take the degree-five field over $`K`$ cut out by its logarithm and $`Y_q`$ as above. The notation $`Y_q`$ here denotes the global weighted point, distinct from the temporary local lift of (2). Define the number
```math
D_q=\min_{\substack{A\in E(L_q),\ t\in\{1,2,3,4\}\\
        5(\sigma-1)A=t(\sigma-1)Y_q\
                      \text{ for all }\sigma\in\operatorname{Gal}(L_q/\mathbb Q)}}
                         \left(25H(A)-t^2 H(Y_q)\right).           \tag{6}
```
The conditions use only the actual weighted point and its Galois action. They are equivalent to $`X'=5A-tY_q`$ being rational. Orthogonality to the trace makes the expression exactly $`H(X')`$. The residue classes of $`X'`$ that occur are precisely the four nonzero multiples of the signed rational direction in the table. For one inclusion use (3) and injectivity on the rational point quotient modulo five, since the field contains no five-torsion. For the other, if $`X'\equiv-tX\bmod5`$, then $`(X'+tY_q)/5`$ exists in $`E(L_q)`$ by (3). Thus (6) is an attained minimum over a union of lattice cosets.

The certified height intervals give $`H(xP+yQ)>.35(x^2+y^2)`$ for $`(x,y)\ne(0,0)`$, by the elementary inequality $`2|xy|\le x^2+y^2`$. In the first two lines $`y`$ or $`x`$ is a multiple of five, so the minima are obtained at $`\pm P,\pm Q`$ respectively, up to torsion. In the third line $`x\equiv y\bmod5`$. If $`x\ne y`$, then $`x^2+y^2\ge25/2`$, too large for the height of $`P+Q`$, which is below 2.16. It follows that
```math
D_{79531}=H(P),\quad D_{104761}=H(Q),\quad
             D_{108571}=H(P+Q).
```
Consequently the full real regulator is
```math
\boxed{\displaystyle
    D_{79531}D_{104761}
        -\tfrac14(D_{108571}-D_{79531}-D_{104761})^2.}            \tag{7}
```
There is also a cross-pairing version. The first two degree-five fields are disjoint over $`K`$ by their distinct inertia, so $`B_{\rm abs}(Y_{79531},Y_{104761})=0`$. For minimizing $`A,A'`$ in those two fields this gives
$`25 B_{\rm abs}(A,A')=\pm B(P,Q)`$, with signs depending on the minimizing representatives.

## 5. Simultaneous normalization with the real Mellin sum

Enlarging the conductor by further admissible split primes and keeping only the indicated old logarithm changes the first moment modulo five by a unit, by the Hecke trace and the torsion of the constant trace. This operation preserves each of (6)–(7), even though the actual weighted point can change. Conversely, if one adds any of these three primes to a deeper tuple and then sets its own variable to zero, the full trace operator on the old variables has unit constant term. The old linear terms are all multiplied by the same unit. Therefore the projective tangent data of the companion [`tangent-recovery.md`](tangent-recovery.md) can be read in the very same enlarged conductor. One uses distinct cyclic specializations, so the three order-five directions need no deep character lifts. The higher-depth tuple is chosen away from these three primes.

In particular the analytic Mellin sum from the tangent table and the arithmetic determinant (7) are operations on the same family of weighted points. After normalization by the full real period, their relative difference has the certified bound in [`real-1088.md`](real-1088.md). An exact equality between them remains open. The finite calculations do not infer equality from that bound.
