# Two faithful actions from the tame symbols at conductor 13790

Take $`p=11`$ and
```math
A:\quad y^2+xy=x^3+x^2-5273441733x-147399479888563 .
```
Use the rational rank-zero formula and the proposed integral cyclotomic comparison of [`tame-13790.md`](tame-13790.md) §§1–4, including its period, calibration and lattice inputs. In particular the base 11-primary Sha is $`(\mathbb Z/11)^2`$. The following calculation extracts more than the order from the same character rows.

For $`q=23,727`$, put $`a=v_{11}(q-1)`$, and let $`F_m`$ be the degree-$`11^m`$ field in $`\mathbb Q(\mu_q)`$, $`0\le m\le a`$. Take the image $`\sigma`$ of 5 in its Galois group. Under the indicated inputs we obtain
```math
\operatorname{rank} A(F_m)=0,\qquad
       \mathrm{Ш}(A/F_m)[11^\infty]\simeq(\mathbb Z/11^{m+1})^2 .
```
At the top layer $`\sigma`$ acts diagonally in a suitable basis, with the following two eigenvalues. The pairs are unordered.

| $`q`$ | $`a`$ | modulus | eigenvalues |
|---:|---:|---:|---:|
| 23 | 1 | 121 | 12, 111 |
| 727 | 2 | 1331 | 430, 1266 |

At lower layers reduce both eigenvalues modulo $`11^{m+1}`$. The actions are faithful. The normalized leading expression $`\mathcal B_{F_m}`$ of the rank-zero note has valuation $`2+2m`$ at 11.

## 1. Comparing the determinant over the whole tame group

Write $`R=\mathbb Z_p[G]`$, $`G=\langle\sigma\rangle`$ of order $`p^a`$, $`Y=\sigma-1`$ and $`\omega_m=(1+Y)^{p^m}-1`$. The traces $`-1,-30`$ at $`23,727`$ give residual local point orders prime to $`p`$. Thus use the minimal two-by-two presentation $`D(Y)`$ of the dual Selmer group in [`tame-single.md`](tame-single.md) §2 with the ordinary condition at $`p`$. Only the augmentation of the **cyclotomic** variable has been taken in this matrix.

Here is why the proposed character comparison gives an equality of ideals in $`R`$. The same argument applies to the curve of conductor 19040 with the inputs of [`tame-transfer.md`](tame-transfer.md) §§1–5 and a single auxiliary prime satisfying (1) of [`tame-symmetric.md`](tame-symmetric.md). Use the ordinary complex first over $`R[[X]]`$, with $`X`$ the cyclotomic variable as in the transfer note. Its residual conditions are the same, with the same perfectness and derived base change as in the single-prime note. Take its two-term determinant $`d`$, so that its reduction at $`X=0`$ generates $`(\det D)`$. There is no correction at $`q`$ since the full residual local complex is acyclic. At $`p`$ this uses the ordinary submodule, whose quotient still has zero residual invariants. At any character of $`G`$ we obtain the corresponding compact determinant of the transfer note.

Form $`L\in R[[X]]`$ using its stabilized real symbols with the whole tame group element in place of the character. At a nontrivial character this is the primitive series. At the trivial character the extra Hecke factor is $`a_q-[\langle q\rangle]-[\langle q\rangle]^{-1}`$, a unit since $`a_q-2\not\equiv0\bmod p`$. The proposed comparison (12) there gives equality of the ideals of $`d,L`$ in each character ring, with the same choice of character convention on both sides. Both series reduce modulo the maximal ideal of $`R`$ to series of order two in $`X`$, by the trivial-character comparison and its cyclotomic calculation.

Prepare $`d`$ over the complete local ring $`R`$. Divide $`L`$ by its distinguished degree-two polynomial in $`X`$. The remainder specializes to zero at every character by uniqueness of division. Its coefficients are zero since $`R`$ is torsion-free and characters separate it after inverting $`p`$. The quotient is a unit by the residual orders. At $`X=0`$ the two stabilization factors are units by nonanomalous reduction at $`p`$. Hence
```math
(\det D)=(\theta_q),\qquad
                 \theta_q=\sum_{j=0}^{p^a-1}W_j\sigma^j             \tag{1}
```
in $`R`$, up to the convention of inverting $`\sigma`$. Here $`W_j`$ sums the real symbols divided by the connected period over residues projecting to $`\sigma^j`$.

The Fricke formula in §3 of the rank-zero note pairs a residue $`h`$ with the residue $`h'`$ satisfying $`Nhh'=-1\bmod q`$, with equal real symbols. Thus inversion of $`\theta_q`$ multiplies it by a group element. One may use the inverse convention in (1) and one may replace $`\theta_q`$ by its average with its inverse image under this involution. Indeed the averaging multiplier has augmentation one. With
```math
S=\sigma+\sigma^{-1}-2=\frac{Y^2}{1+Y},\qquad
       C_0=2,\quad C_1=2+S,\quad C_{j+1}=(2+S)C_j-C_{j-1},
```
this average is
```math
\psi(S)=\frac12\sum_j W_j C_j(S).
```
These are ordinary polynomials evaluated in the group ring. We do not divide by any group norm.

## 2. The extra two digits

Write $`M_i=\sum_j\binom ji W_j`$. The two rows of [`tame-13790.cc`](../checks/tame-13790.cc) give
```math
\begin{array}{c|r|c|c}
 q & M_0=(a_q-2)242 & M_1\bmod 11 & M_2\bmod 11\\ \hline
 23&-726&0&6\\
 727&-7744&0&3 .
 \end{array}
```
In particular $`\psi'(0)=M_2+M_1/2`$ is a unit, since $`C_j'(0)=j^2`$. In the minimal presentation $`D_0=pA_0`$ with $`A_0`$ invertible. The nonzero quadratic coefficient modulo $`p`$ implies the linear matrix $`D_1`$ is invertible by (1). Section 3 of the single-prime note applies. Choose a lift of $`D`$ over $`\mathbb Z_p[[Y]]`$. On its free rank-two cokernel let $`Y`$ act by $`U=pZ`$ with $`Z`$ invertible. At layer $`m`$ we obtain the claimed group, with $`\sigma`$ acting by $`1+pZ\bmod p^{m+1}`$ up to inversion and duality. Its alternating pairing at $`m=a`$ gives determinant one modulo $`p^{a+1}`$. If
```math
P(Y)=\det(YI-U)=Y^2+t_1Y+t_0,\qquad t_0=p^2\det Z ,
```
then $`t_1\equiv t_0\bmod p^{a+1}`$, so both coefficients are divisible by $`p^2`$.

The zeroth Fitting ideal over $`\mathbb Z_p[[Y]]`$ is $`(P)`$, by the presentation $`YI-U`$ of this same cokernel. Indeed $`U\equiv0\bmod p`$ allows evaluation of all power series and reduction to the constant columns using this relation. Comparing with the original lift of $`D`$ and using (1) gives
```math
\psi\big(Y^2/(1+Y)\big)\equiv
                         \omega_a(Y)H(Y)\pmod{P(Y)}              \tag{2}
```
for some integral series $`H`$. The constant coordinate of the right side in the basis $`1,Y`$ is divisible by $`p^{a+2}`$. To see this, for $`j\ge1`$ the constant and linear coordinates of $`Y^j`$ are divisible respectively by $`p^j,p^{j-1}`$ by the recurrence from $`P`$. For $`j=1`$ the constant coordinate is zero. The coefficient of $`Y^j`$ in $`\omega_a`$ has valuation at least $`a-v_p(j)`$, and $`j-v_p(j)\ge2`$ for $`j\ge2`$. These bounds also apply after multiplication by any integral series, with the term $`p^aY`$ treated using the zero constant coordinate of $`Y`$.

In the same quotient
```math
\frac{Y^2}{1+Y}=-t_0+(t_0-t_1)\frac{Y}{1+Y}.
```
Its difference from $`-t_0`$ lies in $`p^{a+1}Y`$ times the quotient ring. Its contribution to the constant coordinate of any integral polynomial is zero modulo $`p^{a+2}`$. Equation (2) therefore gives
```math
\psi(-t_0)=0\bmod p^{a+2}.           \tag{3}
```
These two extra digits relative to the group order are needed to determine $`\det Z\bmod p^a`$. No choice of lift of $`D`$ occurs in (3).

## 3. Recovering the action

The root of (3) in $`p\mathbb Z_p`$ is unique to the indicated precision because $`\psi'(0)`$ is a unit. Write $`s=-t_0`$ and $`b=s/p^2\bmod p^a`$. Then the characteristic polynomial of $`Z`$ modulo $`p^a`$ is
```math
z^2-b(1+pz).
```
Indeed $`\operatorname{tr} Z=-t_1/p\equiv pb\bmod p^a`$. The recurrence for $`C_j`$ gives $`b=1\bmod 11`$ for 23 and $`b=113\bmod 121`$ for 727. In both cases the roots of the displayed polynomial are distinct modulo 11. The corresponding projectors split the free module into two free lines over $`\mathbb Z/p^a`$. Lifting a diagonalizing basis by one digit diagonalizes $`1+pZ`$ modulo $`p^{a+1}`$. The values $`1+pz`$ give exactly the table. They are inverse to each other, so the group convention and duality do not affect the result.

The script [`tame-13790-action.py`](../checks/tame-13790-action.py) includes the rows, verifies (3) and the diagonal actions, and can check them again from the interval program. For the leading term, in every nontrivial primitive orbit the uniformizer valuation is two by the linear matrix test in §5 of the single-prime note. The product and correction factors are the same as in §5 of the rank-zero note. Hence the absolute 11-part is $`2+2m`$, including the rational contribution of two. All assertions using (1) depend on the proposed integral comparison. The polynomial and finite calculations alone do not establish that comparison.
