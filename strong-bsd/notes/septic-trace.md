# The Hilbert class field of discriminant minus 151 and a rank-four formula

Keep the notation for the elliptic curves and the imaginary quadratic field from [`tame-quintic.md`](tame-quintic.md). Here the real field $`F`$ has degree seven. Explicitly
```math
\begin{gathered}
    E:\ y^2=x^3+x^2-25x+39,\qquad A=E^{(-151)},\qquad
    K=\mathbb Q(r),\quad r=\sqrt{-151},\\
    F=\mathbb Q(t),\qquad
    g(t)=t^7-t^6+t^5+3t^3-t^2+3t+1=0,\qquad L=FK ,
 \end{gathered}
```
where $`t`$ is the real root. The assertions are
```math
\begin{gathered}
       \mathrm{Ш}(E/\mathbb Q)[7^\infty]=0,\qquad
       \operatorname{rank} E(F)=5,\qquad \mathrm{Ш}(E/F)\simeq\mathrm{Ш}(E/\mathbb Q),
                  \qquad M_{E,F}=M_E,\\
       \operatorname{ord}_{s=1}L(A/F,s)=\operatorname{rank} A(F)=4,
           \qquad M_{A,F}=M_A=16,\qquad
           \#\mathrm{Ш}(A/F)=\#\mathrm{Ш}(A/\mathbb Q)=4 .
 \end{gathered}
```
As in the companion calculations, $`M`$ is the first nonzero Taylor coefficient of the uncompleted $`L`$-function divided by the full BSD period and full relative regulator. The rational data for $`A`$ are proved in [`tame-quintic.md`](tame-quintic.md) §§4–7. The new verification uses the degree and height bound in [`cubic-trace.md`](cubic-trace.md) §1. The nontrivial-character Gross–Zagier formula is used for the analytic conclusion after identifying the CM orbit arithmetically.

## 1. The field and the point

The field $`F`$ has signature $`(1,3)`$, discriminant $`-151^3`$, and trivial class group. The primes 2 and 17 are inert. Write $`c`$ for complex conjugation. The script [`septic-trace.py`](../checks/septic-trace.py) checks that $`L/\mathbb Q`$ is dihedral of order 14 by an explicit substitution
```math
\sigma(t)=U(t)+rV(t),\qquad \sigma(r)=r
```
of order seven with $`c\sigma c=\sigma^{-1}`$. Here
```math
U(t)=\frac{2+t+2t^2-t^3+t^5}{6},\quad
 V(t)=\frac{-56+47t-26t^2+13t^3-30t^4+5t^5}{906}.
```
Only 151 can ramify. Its tame inertia maps onto the quadratic inertia and is cyclic, hence a reflection. Therefore $`L/K`$ is unramified and is the Hilbert class field since $`K`$ has class number seven. Write $`G=\langle\sigma\rangle=\operatorname{Gal}(L/K)`$.

The rational residual image and torsion arguments of [`tame-quintic.md`](tame-quintic.md) apply unchanged. For the prime three the order of $`\operatorname{GL}_2(\mathbb F_3)`$ is prime to seven, so the common quotient is again at most quadratic. There is no odd torsion over $`L`$, and the absence of $`\sqrt{17}`$ and $`\sqrt8`$ leaves exactly $`(3,0)`$ as nonzero torsion.

The two-isogeny descent of [`tame-quintic.md`](tame-quintic.md) §2 gives
```math
\dim_{\mathbb F_2}\operatorname{Sel}_2(E/F)
                                        \le 5+2-1=6 .
```
Indeed the first target has three unit generators in addition to the sign and 2. The second target requires a positive sign and has support 2 and 17 besides the units. For even valuation at two the unit part is square modulo four. The script certifies the class and unit computation and checks all seven nonempty products of positive fundamental units by taking their 127th powers modulo four. All are excluded, since the residue group has order 127 and 17 itself is one modulo four. This leaves at most two dimensions for the second target.

Let $`W`$ be the integral trace-zero lattice in $`E(L)`$, taking the actual trace-zero representative for each free class as before. The point
```math
B_0=(X(t),rY(t))
```
is given by the following arrays in ascending order of powers, with the last entry after the vertical bar giving the denominator.
```math
\begin{aligned}
  X={}&(-41424479,48339887,-91702014,12911454,\\
       &\hspace{10mm}-31327311,29259115,-25726421\mid9362151),\\
  Y={}&(-240421774745,-162656407966,-180097238208,-49144208385,\\
       &\hspace{10mm}34788588204,-56694921674,-26774800616\mid352007515449).
 \end{aligned}
```
The equation and zero group trace are checked by exact arithmetic. It is anti-invariant and has nonzero ordinate, hence is nontorsion. Its orbit contains the six-dimensional rational cyclotomic representation. This contributes three dimensions to $`E(F)`$ in addition to the two rational dimensions, exhausting the upper bound. Thus
```math
\operatorname{rank}E(F)=5,\qquad
    \operatorname{rank}W=6,\qquad
    \operatorname{rank}W^\pm=3,\qquad \mathrm{Ш}(E/F)[2^\infty]=0 .      \tag{1}
```

## 2. A basis of the anti-lattice

Put $`\lambda_j=\sigma^j+\sigma^{-j}`$. We claim
```math
B_0,\ \lambda_1 B_0,\ \lambda_2 B_0
                    \quad\text{is a basis of } W^- .             \tag{2}
```
First we give a lower bound for the absolute height $`H`$ of every nonzero $`S\in W^-`$. At two the components are rational over the original residue field and the local extension over each split prime of $`K`$ is unramified of degree seven. The trace-zero condition therefore puts $`S`$ in the identity component. Its smooth reduction is additive in characteristic two, so $`2S`$ lies in the formal kernel at both places over two. This contributes at least $`2\log2`$ to $`h(x(2S)-2)`$.

The prime 3 is inert in $`K`$ and splits over $`K`$ by principality. At the place of $`L`$ with decomposition group generated by $`c`$, the anti-reduction lies in the subgroup of order $`3+1+a_3=2`$. Thus $`2S`$ is in the formal kernel there as well, contributing at least $`(2/7)\log3`$. At 151 there is also a place with decomposition group generated by $`c`$, since the normalizer of its inertia reflection is just that reflection. Here the reflection acts trivially on the residue field, so the anti-sign puts $`2S`$ in the formal kernel. The residue field has size 151 and this contributes at least $`(\log151)/7`$.

At the remaining places the same shifted duplication estimate as in [`tame-quintic.md`](tame-quintic.md) §2 applies, with no finite cancellation. Consequently
```math
4H(S)\ge 2\log2+\frac{2\log3+\log151}{7}
                              -\frac{\log2}{3}>4\cdot0.54 .
```
For the upper bound, two duplications on $`B_0`$ give an abscissa with primitive septic polynomial of coefficient absolute sum below $`e^{466}`$. Using the unshifted upper bound gives
```math
H(B_0)<\frac{466/7+(\log832)/3}{16}<4.4 .
```

The rank-three lattice generated in (2) is the orbit under $`\mathcal O=\mathbb Z[\lambda_1]`$, the full real cyclotomic ring of discriminant 49. Indeed $`\lambda_2=\lambda_1^2-2`$. The three embedding directions are orthogonal for the height, with squared lengths $`a_i`$ of the components of $`B_0`$. Thus the Gram determinant of the displayed lattice is $`49\prod_i a_i\le49(4.4/3)^3`$. On the other hand the full lattice has Gram determinant at least $`(\pi/6)^2(0.54)^3>1/32`$, by disjoint balls of radius half the minimum length. Therefore the index is less than 71.

This index is the order of a finite $`\mathcal O`$-module. A prime away from seven and not congruent to $`\pm1\bmod7`$ has residue degree three, so it could occur only through its cube. The only candidates left are
```math
2,3,7,13,29,41,43 .
```
The script tests the three columns of (2) modulo each candidate $`\ell`$ at a split rational prime $`q`$, using all seven conjugate reductions. In each case $`\#E(\mathbb F_q)`$ has $`\ell`$-valuation one. After multiplication by this order divided by $`\ell`$, the seven images of $`B_0`$ are the recorded multiples of their nonzero first image. For two take consecutive differences to kill any rational torsion ambiguity. The resulting columns from $`B_0,\lambda_1 B_0,\lambda_2 B_0`$ have rank three in every case, proving (2).

At 251 take $`t\equiv32,\ r\equiv10`$. The reduction has order 280 and the same computation gives
```math
[40]\sum_{j=0}^6 j\sigma^jB_0=(198,25)
                                                        \quad\bmod251. \tag{3}
```

## 3. The actual CM point

Use the oriented CM form $`[5440,-1133,59]`$ of discriminant $`-151`$. Its partner under conjugation and Fricke is $`[1088\cdot59,-1133,5]`$. Both reduce to the third power of the ideal class of $`[2,1,19]`$. The corresponding point $`Y_1`$ on $`E`$ is anti-invariant modulo torsion, and its norm is torsion by [`tame-quintic.md`](tame-quintic.md) §1 or [`cubic-trace.md`](cubic-trace.md) §1. Thus it lies in $`W^-`$ modulo torsion.

The bound in [`cubic-trace.md`](cubic-trace.md) §1 gives $`H(Y_1)<5\cdot10^{13}`$. The Gram matrix of (2) has trace at most $`9H(B_0)<40`$, since each $`\lambda_j`$ has operator norm at most two. Its determinant exceeds $`1/32`$, so its smallest eigenvalue exceeds $`1/51200`$. Hence all three integral coordinates of $`Y_1`$ have absolute value below $`2\cdot10^9`$.

For the three abscissae of (2) at the real embedding, take the positive imaginary elliptic integrals $`U_i`$, $`i=0,1,2`$, as in [`tame-quintic.md`](tame-quintic.md) §3. The abscissae are all below $`-6.7`$. The script checks their exact polynomials against those used in [`septic-log.cc`](../checks/septic-log.cc). For the CM logarithm take
```math
Z_0=\operatorname{Im}\mathcal F
                      \left(\frac{1133+i\sqrt{151}}{10880}\right).
```
The decay is above $`0.007`$, so 27000 terms leave a tail less than $`2^{-250}`$. The Arb check gives
```math
|Z_0-U_0+\omega_2|<10^{-55},\qquad
            |10^{48}U_i/\omega_2-r_i|<1/2 ,
```
where $`r_i`$ are the exact integers named rounded in the script. The lattice with columns
```math
\begin{pmatrix}
                       1&0&0&0\\0&1&0&0\\0&0&1&0\\
                       r_0&r_1&r_2&10^{48}
                     \end{pmatrix}
```
has no nonzero vector of sup norm at most $`10^{11}`$, by the verified unimodular basis and inverse row sums. Comparing the logarithm of $`Y_1`$ as an integral combination in (2) with the first displayed interval gives such a vector. Up to signs on the three logarithms, the first three entries are the integral coordinates with a unit subtracted from the first. The fourth entry is bounded by $`3\cdot10^9+2`$ from the rounding and CM errors. The order-two point contributes zero imaginary logarithm modulo $`\omega_2`$. It follows that
```math
Y_1=\pm B_0\quad\bmod\mathrm{torsion}.  \tag{4}
```

## 4. The primary group and the full arithmetic over $`F`$

Apply the unramified argument of [`cubic-trace.md`](cubic-trace.md) §4 with the cyclic group of order seven. We give the details that depend on the degree. The classes $`z_{L,n}`$ arise at initial conductor one with $`L`$ itself the Hilbert class field. Their corestrictions are $`z_n`$ over $`K`$. The simultaneous evaluation lemma and singular comparison of [`tame-quintic.md`](tame-quintic.md) §6 apply, by the residual check in §1, and the local point conditions descend under $`L/K`$ by unramifiedness.

In characteristic seven put $`v=\sigma-1`$, so $`N_G=v^6`$ and $`\sum j\sigma^j=-\sigma v^5`$. The class $`Y=z_{L,1}`$ has $`v^6Y=0`$ and $`v^5Y\ne0`$ by (3) and (4). This invariant class is plus since $`cY=-Y`$ and $`cvc=-\sigma^{-1}v`$. It descends to $`P_0\in\operatorname{Sel}_7(E/K)^+`$. There is a nonzero minus class $`R`$ from the primitive rational twist generator of [`tame-quintic.md`](tame-quintic.md) §4.

Choose $`q`$ with $`P_0,R`$ both evaluating nontrivially. If $`z_q=0`$, then $`N_G z_{L,q}=0`$, so $`v^5 z_{L,q}`$ descends to $`K`$, finite away from $`q`$. Its singular localization is $`\Phi_q^{-1}`$ times the plus evaluation of $`P_0`$, contradicting reciprocity with $`R`$. Thus $`z_q`$ is a nonzero plus Selmer class, since $`z_1=0`$. Pairing successively with the two-prime and three-prime classes as in [`cubic-trace.md`](cubic-trace.md) §4 bounds the minus and plus dimensions by one and two respectively. The three point dimensions exhaust them, so
```math
\operatorname{Sel}_7(E/K)=E(K)/7,\qquad
                     \mathrm{Ш}(E/K)[7^\infty]=0 .                      \tag{5}
```

For any odd $`\ell`$ the orbit of $`Y=z_{L,1}`$ spans a six-dimensional space $`U`$ of point classes with sole relation $`N_GY=0`$. At seven this is $`v^5Y\ne0`$. Elsewhere use (2) and invertibility of $`\sigma-\sigma^{-1}`$ on the augmentation part, where its determinant has absolute value seven. For $`S=\operatorname{Sel}_\ell(E/L)`$ the tensor argument proving (15) of [`tame-quintic.md`](tame-quintic.md) gives $`vS^+\subset U`$. The sum has seven terms here and all places are transported with the same invariant scalar as in that proof. Thus at odd $`\ell\ne7`$ the augmentation group in primary Sha vanishes.

At seven, $`D=E(L)/7`$ has dimension nine by (1) and the rational ranks. Its invariant space is $`S^G`$, of dimension three by (5). Lifting the descended point class gives $`\widetilde P_0=v^5\widetilde Y+7T`$ in the 7-adic point lattice with $`N_GT=\widetilde P_0`$. Thus $`v`$ on $`D`$ has blocks $`7,1,1`$, and $`vD=U`$ inside $`W/7W`$. As in the cubic proof $`S^+\subset D`$, and $`S/D`$ has trivial $`G`$-action and negative conjugation sign. Multiplication by $`v`$ injects it into the plus part of the norm kernel on $`D/vD`$, of dimension one because the long block and its invariant line are generated in plus sign. A divisible 7-primary subgroup would have rank one, with trivial $`G`$-action on its Tate module. This contradicts the zero norm to (5). The finite alternating pairing therefore forces $`\mathrm{Ш}(E/L)[7^\infty]=0`$.

At two apply (1) and the complementary permutation-module isomorphism given by $`\sigma-\sigma^{-1}`$ after inverting seven, as in [`tame-quintic.md`](tame-quintic.md) §8. Together with the rational twist calculation there and the odd-primary results just proved, this gives
```math
\mathrm{Ш}(E/F)\simeq\mathrm{Ш}(E/\mathbb Q),\qquad
                \mathrm{Ш}(A/F)\simeq\mathrm{Ш}(A/\mathbb Q),\qquad
                \#\mathrm{Ш}(A/F)=4 .                                  \tag{6}
```

## 5. Comparison in rank four

Take the actual trace-zero representative $`\widetilde Y`$ of (4). Use the following six columns, three in each sign, with the anti-sign columns identified with points on the twist.
```math
E_j=(\sigma^j-\sigma^{-j})\widetilde Y,\qquad
             A_j=(\lambda_j-2)\widetilde Y,\qquad 1\le j\le3 .
```
The first three form a basis of $`W^+`$. Away from seven this follows from (2), since dividing the three operators by $`\sigma-\sigma^{-1}`$ gives $`1,\lambda_1,1+\lambda_2`$. At seven the orbit spans $`W/7W`$ by its dimension six, so the 7-adic lattice is $`\mathbb Z_7[G]/(N_G)`$ on $`\widetilde Y`$ with conjugation acting by negative inversion. This gives the same plus basis. The second three columns have index seven by (2) and $`\lambda_3=-1-\lambda_1-\lambda_2`$. The further index from adding the old points and trace-zero points is seven in plus and one in minus, by the single plus norm line proved in §4. Thus both total indices are seven.

For the relative pairing $`7B`$ the Fourier eigenvalues in each sign on the nonconstant coefficient space are the three character heights $`H_\chi=B(P_\chi,\overline P_\chi)`$, one from each inverse pair of nontrivial characters of $`G`$. Write $`D_H`$ for their product. All are positive by (4). The two ordinary coefficient Gram matrices are $`2I_3`$ and $`2I_3+4\mathbf1\mathbf1^{\mathsf t}`$, with determinants 8 and 56. Multiplying by the base determinants $`7^2 R_E`$ and $`7R_A`$ respectively, then dividing by the squared index, gives
```math
R_{X,F}=8R_X D_H,\qquad X=E,A .
```

At 151 the completions of $`F`$ are one rational and three ramified quadratic completions by the reflection action. For $`A`$ the three finite differential factors of 151 cancel the three changes of complex area by $`1/151`$, exactly as in the quintic proof. Only the rational completion retains the component number four for $`A`$ at 151. At 2 and 17 both curves retain four and one respectively. Thus
```math
\Omega_{X,F}=\frac{\Omega_X\mathcal A_E^3}{151^{3/2}},
       \qquad \prod c_\nu(E/F)=4,\qquad \prod c_\nu(A/F)=16 .
```
Both torsion orders are two.

By Artin formalism each field $`L`$-function is the product of its rational factor and three factors $`L(E/K,\chi,s)`$, one for each inverse pair. Each additional factor has a simple zero by the split character formula (3) of [`tame-quintic.md`](tame-quintic.md). The product of the derivatives is $`8\mathcal A_E^3 D_H/151^{3/2}`$. This proves $`M_{X,F}=M_X`$. For $`A/F`$ the analytic and algebraic ranks are both four, and the absolute formula is
```math
\frac{L^{(4)}(A/F,1)}{4!}
                   =16\,\Omega_{A,F}R_{A,F}
                   =\Omega_{A,F}R_{A,F}\,
                       \frac{\#\mathrm{Ш}(A/F)\prod c_\nu(A/F)}
                            {\#A(F)_{\rm tors}^2}.
```
For $`E/F`$ the analytic order is three more than for $`E/\mathbb Q`$. The absolute rational coefficient of $`E`$ is still open in this comparison.

## 6. Verification

The new code relies on the same cypari2, PARI, C++20, GMP, MPFR and FLINT with Arb installation as the quintic and cubic checks. In the directory containing the three companion computations, with [`descent-radii.cc`](../checks/descent-radii.cc) and [`fricke-check.cc`](../checks/fricke-check.cc) either beside them or on the compiler include path, run the following commands.

```sh
python3 -B septic-trace.py
g++ -std=c++20 -O2 septic-log.cc -o septic-log.test -lflint -lgmpxx -lgmp -lmpfr
./septic-log.test
```

The Python check reads the C++ source to cross-check the three abscissae and rounded constants. It must run with assertions enabled. The interval program includes [`tame-log.cc`](../checks/tame-log.cc) with its library guard. The other imported checks, including the modular degree for the CM height bound, use [`tame-quintic.py`](../checks/tame-quintic.py), [`tame-log.cc`](../checks/tame-log.cc), [`cubic-trace.py`](../checks/cubic-trace.py) and [`cubic-log.cc`](../checks/cubic-log.cc). The general inputs are as in [`tame-quintic.md`](tame-quintic.md) §§1,6,9, including Cai–Shu–Tian, Theorem 1.1 and Theorem 1.5, Special case 1, https://arxiv.org/pdf/1408.1733v2 .
