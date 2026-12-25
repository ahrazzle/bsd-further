# Four ordinary specializations at layer eight

For the curve $`E:y^2+y=x^3+x^2-2x`$, use $`H_a,Y_a,\Gamma_a`$ of [`dyadic-tower.md`](dyadic-tower.md) and the relative CM index $`J_a`$ of [`dyadic-reflection.md`](dyadic-reflection.md). We prove
```math
239\nmid J_8 .
```
This implies $`239\nmid s_8`$ as well. The proof is local at four split primes. It uses no upper bound on the regulator or on the index.

## 1. Which factors the primes test

Here $`D_8=128,\ \ell=239,\ k=v_2(\ell^2-1)=5`$. By [`dyadic-functions.md`](dyadic-functions.md) §§5–6 the primitive trace factors have degree eight and are indexed by the four values of $`\chi(\sigma_8^8)+\chi(\sigma_8^8)^{-1}`$ for primitive characters $`\chi`$. These are the four roots of $`z^4-4z^2+2`$ in $`\mathbb F_{239}`$.

For each row in the table, $`p=x^2+y^2`$ is prime with $`p\equiv1\bmod239`$. Write $`a_p=p+1-\#E(\mathbb F_p)`$. Starting at zero, iterate addition of $`-10/17`$ under the law $`(t+s)/(1-ts)`$ modulo $`256`$ until reaching $`y/x`$ at step $`j`$. By [`dyadic-tower.md`](dyadic-tower.md) §1 the Frobenius rotation at a prime over $`p`$ is $`\sigma_8^{\pm j}`$. Indeed the Gaussian generator $`x+iy`$ already has odd real part and even imaginary part. Inversion in reciprocity or changing the prime over $`p`$ has no effect on the trace test.

| $`x`$ | $`y`$ | $`p`$ | $`a_p`$ | $`j`$ | factor $`u`$ | $`d`$ | $`X_0`$ | $`U_0`$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|43265|22512|2378650369|−17265|72|57|11|503957061|1351860373|
|101053|25680|10871171209|138345|120|203|7|10636235107|8949686037|
|−29887|32592|1955471233|59236|24|182|5|910898427|1526973568|
|−87235|69072|12380886409|−44968|56|36|7|6511240802|1787356041|

Write $`j=8e`$, with $`e`$ odd, and $`S_0(z)=2,\ S_1(z)=z,\ S_{i+1}(z)=zS_i(z)-S_{i-1}(z)`$. The factor label is
```math
u=S_{e^{-1}\bmod16}(a_p)\pmod{239}.
```
For a direct check the four values of $`S_e(u)\bmod239`$ in row order are $`182,203,203,203`$, respectively, equal to the four residues of $`a_p`$. Since each $`u`$ is a primitive sixteenth-root trace and each $`e`$ is odd, the Frobenius eigenvalues on $`E[239]`$ are the corresponding pair of primitive sixteenth roots.

The degree-16 residue field $`F=\mathbb F_{p^{16}}`$ contains the full $`E[239]`$. Reduction at the chosen prime maps the rotation $`\sigma_8^{\pm j}`$ to $`p`$-power Frobenius. On $`E(F)/239`$ the trace of this rotation acts by the scalar $`a_p\bmod239`$ by finite-field Kummer theory. Hence only the factor labelled $`u`$ contributes. A nonzero reduction of $`Y_8`$ in this quotient implies its projection to this factor is nonzero modulo $`239`$. On the primitive part the relative point lattice over $`H_8`$ has rank one over the cyclotomic order, and conjugation interchanges inverse characters, taking $`Y_8`$ to $`-\sigma_8Y_8`$. Thus nonvanishing detects both inverse components when they are distinct. Also $`1-\epsilon_8`$ acts by two there. The four different labels therefore suffice for the claimed index exclusion.

## 2. Finite arithmetic

The script [`dyadic-specialize.py`](../checks/dyadic-specialize.py) uses [`dyadic-functions.py`](../checks/dyadic-functions.py) and its dependencies in the same directory. Run with Python 3 and assertions enabled. With no arguments it tests all four rows and verifies the label set. An argument from 0 to 3 selects the corresponding row individually.

Primality is checked by trial division. For each proposed $`a_p`$ the script exhibits a point on $`E(\mathbb F_p)`$ killed by $`p+1-a_p`$, strips prime factors to obtain its exact order and checks that the order exceeds $`4\sqrt p`$. Since the proposed count lies in the Hasse interval, this proves the count. The auxiliary field is $`F=\mathbb F_p[T]/(T^{16}-d)`$, with $`d`$ the first quadratic nonresidue starting at 2. Successive square roots are nonsquares at their new levels since their norms are the negatives of nonsquares and $`-1`$ is a square. This proves irreducibility and makes $`T`$ a nonsquare for extraction of square roots. Field elements use packed coefficients in a radix exceeding $`16(1+d)p^2`$. This prevents carries through a multiplication and the folding step $`T^{16}=d`$. Subtraction adds $`p`$ in every slot to prevent borrows.

Start at $`C:y^2=x^3-x`$ over $`\mathbb F_p`$. The script uses the multiplier $`(p+1-2x)/389`$ to find a point of order 389 and verifies the order directly. Since $`p\not\equiv1\bmod389`$, this is the unique rational point line of order 389 by the Weil pairing. It is $`i`$-stable since $`p\equiv1\bmod4`$. It therefore lifts to one of the two Gaussian CM level orientations. The first step of the 2-isogeny walk uses $`(1,0)`$, a descending direction since its line is not $`i`$-stable. Take seven further steps without reversal. For a source $`y^2=X^3+A X+B`$ and a root $`r`$, Vélu's formulas give
```math
h=3r^2+A,\quad X'=X+h/(X-r),\quad
 A'=-3r^2-4h,\quad B'=2r^3-8rh.
```
The reverse root is $`z=-2r`$. The other two roots are $`(-z\pm\sqrt{-3z^2-4A'})/2`$. Transport all 194 abscissas up to sign along the walk. The full path lifts over an unramified extension since 2 and 389 are prime to $`p`$, using the CM lift of $`C`$ at the start. A nonreversing descending path from the maximal order reaches conductor 256, and transport of the level line preserves the orientation. By CM transitivity and the conjugation formula the target point $`P=\phi(C_{\rm end},\text{line})`$ is the reduction of a rotation of $`Y_8`$ up to sign. The evaluator of [`dyadic-functions.md`](dyadic-functions.md) checks the ranks and the curve equation at each prime. The table gives the constant coefficient $`X_0`$ of $`x(P)`$ in the indicated power basis.

Finally compute $`n=\#E(F)`$ by four applications of $`a_{p^{2r}}=a_{p^r}^2-2p^r`$, starting at $`r=1`$. In each case $`239^2\parallel n`$. On the short model
```math
(X,W)=(36x+12,108(2y+1)),\qquad
             W^2=X^3-3024X+46224
```
the script verifies by Jacobian arithmetic that $`[n/239^2]P`$ is finite and killed by 239. The table gives the constant coefficient $`U_0`$ of its affine abscissa. Since the 239-primary subgroup is exactly $`E[239]`$, the verification proves $`P\notin239E(F)`$, as required.
