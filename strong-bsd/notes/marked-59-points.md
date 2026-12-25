# Rational points, quadratic twists and the signs of the height series

Use $`d=59`$, $`K=\mathbb Q(\sqrt{-59})`$, the split sets $`P=\{19,29\}`$, $`Q=\{41,53\}`$ and the test of [`marked-59.md`](marked-59.md). This note diagonalizes the **global** pairing $`\mathfrak t(\mathcal H_h)`$ at every moving level $`h=l^u\in\mathcal I`$. The resulting points are on a cyclic auxiliary quotient and its quadratic twist. The new expression is signed. We identify the signs as well as the positive factors, and describe exactly which grouping is known to converge.

The algebraic height identities below need the canonical curves, CM action, Hecke correspondences, transfer and Jacobian pairing of [`marked-59.md`](marked-59.md). They do not require the local intersection hypotheses of [`marked-59-all.md`](marked-59-all.md). For the scalar and convergence claims at the end we invoke the comparisons of those notes as indicated.

## 1. The curves and points

Write $`D=Nh`$, $`N=19040`$, $`B=K+Kj`$, $`j^2=D`$. Take the diagonal split quotient $`X`$ of [`marked-59.md`](marked-59.md) with unmarked auxiliary quotient $`X^0`$. Thus at each $`r\in P\cup Q`$ the diagonal level specifies an ordered pair of distinct lines, in the two oriented eigenlines of the split CM marking at the CM point. Denote by $`Y`$ the curve remembering just the first line at each auxiliary prime, with the remaining levels unchanged. Write
```math
\alpha:X\longrightarrow Y,\qquad
    \alpha_J:X\longrightarrow Y\quad(J\subseteq P\cup Q)
```
for the first-line map and the map taking the second line at each prime in $`J`$, respectively. We use the same convention at intermediate levels with fewer selected lines. Let
```math
V=\sum_{\eta\in\mathcal C}[\alpha x_\eta]-3\gamma_Y
                           \quad\in\operatorname{Jac}(Y)(K)\otimes\mathbb Q .
```
Here $`\mathcal C`$ is the set of three norm-one idèle representatives of [`marked-59.md`](marked-59.md), and $`\gamma_Y`$ is the normalized degree-one canonical class with the elliptic-point corrections. In particular it is invariant under all the level normalizers used below.

For clarity, on each compact quaternionic curve $`U`$ in this calculation take a torsion-free fine normal cover $`C\to U`$, and use for $`\gamma_U`$ the pushforward of the canonical class of $`C`$ divided by $`2g_C-2`$. This uses positive hyperbolic area and $`g_C>1`$. On finer torsion-free covers the canonical bundle pulls back, so the definition is compatible by taking a common refinement. Pullback followed by pushforward on degree-one classes scales by the degree. The reverse equality on the normalized class follows from the deck average on a normal fine cover. Consequently for each finite level map $`a:U\to U'`$,
```math
a_*\gamma_U=\gamma_{U'},\qquad
                    a^*\gamma_{U'}=(\deg a)\gamma_U .
```
The class on the coarser connected curves is rational by canonical-model functoriality, or by averaging over the conjugate fine components. These equalities also work for the maps defining Hecke correspondences. In particular the test class $`E_0`$ of [`marked-59.md`](marked-59.md) can be taken to be $`E=\sum_\eta[x_\eta]-3\gamma_X`$ for global pairings, and $`\alpha_*E=V`$.

Write $`W_r`$ for the cyclic Atkin–Lehner involution on $`Y`$ at a split auxiliary prime, $`W_J=\prod_{r\in J}W_r`$, $`W_b=W_{P\cup Q}`$. Write $`W_h`$ and $`W_N`$ for the right actions by $`j^{-1}`$ locally at $`l\mid h`$ and at the primes of $`N`$, respectively, with identity components elsewhere. These are involutions because the squares are central, and they normalize the indicated orders. The same letters denote their actions on $`X`$. The involution $`W_d`$ is the action at $`d`$ by the CM uniformizer as in [`marked-59-all.md`](marked-59-all.md) §2. Denote by $`c`$ the nonidentity action of $`\operatorname{Gal}(K/\mathbb Q)`$ on the point space.

The following facts hold in the Jacobian:
```math
\alpha_{J*}E=W_J V,\qquad
        W_d V=V,\qquad cV=W_N W_h W_b V.                           \tag{1}
```
For the first, at a split auxiliary prime the cyclic involution sends a chosen CM eigenline to the dual line on its cyclic quotient. On that quotient the dual line is of the opposite CM type. The quotient changes the CM label by one ideal class, permuting the trace. Equivalently in the split matrix model, with first level line spanned by $`e_1`$, the normalizer matrix $`\left(\begin{smallmatrix}0&1\\r&0\end{smallmatrix}\right)`$ is the product of $`\operatorname{diag}(1,r)`$ and the matrix exchanging the lines. The diagonal factor is a CM idèle permuting the three labels. Its unit adjustments are absorbed in the markings at all other places. The matrices at distinct primes commute. For the second assertion use the rational CM uniformizer at all places, since its other components are level units. For the last assertion, complex conjugation sends $`[z_0,\eta]`$ to $`[z_0,j^{-1}\eta]=[z_0,\bar\eta j^{-1}]`$. Away from $`Nh`$ the element $`j^{-1}`$ is an order unit, exchanging the two lines at each auxiliary prime, and $`\eta\mapsto\bar\eta`$ permutes the labels. This proves (1). All the involutions preserve the global height pairing.

## 2. What the split weights do

Let $`\rho_r:Y\to Y_{-r}`$ forget the line at $`r`$. Define the rational projections
```math
e_r=1-\frac{\rho_r^*\rho_{r*}}{r+1},\qquad
                    e=\prod_{r\in P\cup Q} e_r,
          \qquad
         F=\prod_{r\in P}(1+r W_r)\prod_{r\in Q}(r+W_r).            \tag{2}
```
Write $`\langle\ ,\ \rangle`$ for the bilinear Jacobian height of [`marked-exceptions.md`](marked-exceptions.md) (3), extended to real coefficients when needed. Pullback and pushforward are adjoint. For any self-adjoint operator $`T`$ commuting with the auxiliary maps and the other involutions, the weighted height at index one satisfies
```math
\boxed{\displaystyle
   \langle T(Z_1(1)+Z_2(1)),E\rangle_X
       =\left\langle T F (W_h+W_N W_h W_b)V,\
                               (e+W_b e W_b)V\right\rangle_Y .}    \tag{3}
```
Use the compatible operator on $`Y`$ for $`T`$. For example a good Hecke polynomial can be used.

We verify (3) directly. At $`n=1`$, away from the auxiliary primes the norm sets in (10) of [`marked-59.md`](marked-59.md) reduce to the identity at units, with the local $`j`$-cosets for $`l\mid h`$ in the first row and at all primes of $`Nh`$ in the second. Indeed locally where $`b_i`$ has the full parameter valuation the lattice is $`j`$ times the order, while at the other primes its norm condition prescribes an order unit. Norm adjustments by local units give one coset in either case.

At $`r`$ write the two lines of a varying marking as $`L_1=g e_1,\ L_2=g e_2`$ with $`g=\xi_r^{-1}`$ in the split matrix model. The first column used in the weight is $`g^{-1}e_1`$. Thus $`w^{12}`$ is
```math
1-\mathbf1_{L_1=e_1}-r\mathbf1_{L_2=e_1},
```
and $`w^{21}`$ interchanges the two coefficients $`1,r`$. The fixed-determinant coset count gives every ordered pair of distinct lines exactly once, since either pair can be represented with the prescribed determinant, and its choices differ by the diagonal determinant-one subgroup. Write $`\alpha_1,\alpha_2`$ at just this prime for the two forgetful maps to the single-line space. For coefficients $`(a,b)=(1,r)`$ or $`(r,1)`$, the operation on the starting marking is
```math
-\big(a\alpha_1^*+b\alpha_2^*\big)e_r\,\alpha_{1*}.
```
Indeed expansion of $`e_r`$ gives the full-fiber term with coefficient $`(a+b)/(r+1)=1`$. For the reversed split orientation interchange $`\alpha_1,\alpha_2`$ throughout. These formulas count the full geometric fibers with their multiplicities, as can also be seen on a fine cover and by descent. The relative degree-zero projections kill all normalized base subtractions.

Multiply these identities over the four split primes. The four minus signs cancel. Move the pullbacks to the test and use (1). The first orientation in row 1 gives the pairing of $`T F W_h V`$ with $`eV`$. Reversing all split orientations sends the test factor $`F V`$ to $`W_b F V`$ and the source to $`eW_b V`$, giving the same first factor against $`W_b e W_b V`$. For row 2 the four exchanged coefficient pairs replace $`F`$ by $`W_b F`$, and the nonauxiliary coset is $`W_N W_h`$. This proves (3). In particular the two orientations give a sum in (3), without dividing by two. The averaging in a principal-cover local count already compensated for the two central signs.

## 3. Orthogonal factors at the auxiliary primes and at 59

At one such cyclic prime $`r`$, put $`I=\rho_r^*`$, $`J=W_r I`$. On the lower Jacobian their adjoint compositions are
```math
I^* I=J^* J=r+1,\qquad I^*J=J^*I=T_r ,
```
where $`T_r`$ is the unnormalized good correspondence at the lower level. This follows by counting cyclic subgroups. Use the usual Jacquet–Langlands transfer and Hecke bound at the good prime, so that $`(r+1)^2-T_r^2`$ is invertible. The $`r`$-old part is the sum of the two images and the $`r`$-new part is the orthogonal complement. These are rational projections by inversion of the Gram operator. On the $`r`$-new part use the further sign splitting for $`W_r`$. All these decompositions at distinct primes commute by independence of the local correspondences.

At a split auxiliary prime, $`I^*V=J^*V`$ by (1) after forgetting the line. Thus
```math
V^{\rm old}=(I+J)(r+1+T_r)^{-1} I^* V.
```
In particular the $`W_r`$-sign on this old component is $`+1`$, and the old antisymmetric line has no component of $`V`$. For two vectors in this symmetric old image the compressed action of $`e_r`$ in the pairing is
```math
\frac{r+1-T_r}{2(r+1)} .
```
Indeed $`(I+J)^*(I+J)=2(r+1+T_r)`$, and the term subtracted by $`e_r`$ gives $`(r+1+T_r)^2/(r+1)`$. This computation also applies to $`W_r e_r W_r`$. In the new component both projections act as one. Multiplying by the $`r`$-factor of $`F`$, the compressed operator at $`r`$ is therefore
```math
B_r=
                 \begin{cases}
                    (r+1-T_r)/2 & \text{on the symmetric old part},\\
                    w_r(r+w_r) & \text{on the new sign } w_r,\ r\in P,\\
                    r+w_r & \text{on the new sign } w_r,\ r\in Q .
                 \end{cases}                                      \tag{4}
```
In the first row $`T_r`$ acts on the old lower-level coordinate. The calculation concerns a pairing restricted to these components. It does not claim that $`e_r`$ carries the symmetric old image to itself. Indeed projection to that image is essential. The orthogonal compression can be made one prime at a time since the other operators commute, and the antisymmetric old component is absent from the two tested vectors at that prime. Thus (3) becomes
```math
2\left\langle T
                      \Big(\prod_{r\mid b_0} B_r\Big)
                                    (W_h+c)V,\ V\right\rangle.       \tag{5}
```

At $`d`$ the line is already cyclic and $`W_d V=V`$. With $`I,J`$ defined there by the analogous forgetting maps, the $`d`$-index correspondence of [`marked-59-all.md`](marked-59-all.md) (4) is
```math
W_d+W_d(II^*-1)+(II^*-1)W_d .
```
It acts on the symmetric old image by $`d+T_d`$ and on the $`W_d=+1`$ new image by $`-1`$. This follows directly from the same two adjoint identities. Consequently $`1-U_d`$ inserts the following factor in (5):
```math
B_d^{\rm op}=
                      \begin{cases}
                          1-d-T_d & \text{on the old part},\\
                          2 & \text{on the new part}.
                      \end{cases}                                  \tag{6}
```
The operator here is distinct from the finite logarithmic scalar $`B_d`$ of [`marked-59.md`](marked-59.md). This use of the index correspondence is on generic divisors. It requires no integral intersection formula.

## 4. The 2-filter and the two rational point spaces

Let $`q_j:Y\to Y_j`$ lower the exponent at 2 from five to $`j=3,1`$, without changing any other marking. Define the orthogonal projections
```math
P_j=2^{j-5}q_j^*q_{j*},\qquad
               B_2^{\rm op}=1-5P_3+4P_1.                           \tag{7}
```
The degree is $`2^{5-j}`$ by the local unit index of [`marked-core.md`](marked-core.md). The same lowering maps exist before forgetting the second auxiliary lines. They commute with the auxiliary maps, the involutions and all the prime-to-2 correspondences here. For the local $`j`$-actions this follows since the generators change by a central scalar when the exponent drops by two.

The divisor pullback in [`marked-59.md`](marked-59.md) §7 holds at every odd starting index $`n`$. In particular the height at $`4n`$ or $`16n`$ at the top equals the corresponding height at $`n`$ on $`Y_3`$ or $`Y_1`$ after the auxiliary reduction. The test trace pushes to the lower trace. Equivalently the pairing of projected top points using $`P_j`$ equals $`2^{j-5}`$ times the lower pairing by adjunction. Thus the coefficients $`1,-5/4,1/4`$ in $`F_2`$ give exactly (7) at the top. Its eigenvalues on the three orthogonal pieces
```math
1-P_3,\qquad P_3-P_1,\qquad P_1
```
are respectively $`1,-4,0`$. This step only uses generic-curve maps and the global projection formula.

Let $`P_f^Y`$ denote evaluation of the polynomial of [`marked-59.md`](marked-59.md) §1 on the good split Hecke operators of $`Y`$. These primes remain good since $`l`$ is inert. The good coefficient recurrence on the divisors shows that $`S`$ inserts $`A_f^*P_f^Y`$ at the starting index one. Define
```math
\mathcal L_h=P_f^Y B_2^{\rm op} B_d^{\rm op}
                                         \prod_{r\mid b_0} B_r .
```
On any unused antisymmetric old parts extend the compressed operators by zero. All factors here are self-adjoint for the height pairing and commute on the tested space. They are rational endomorphisms, by the rational correspondence formulas and the inverse Gram operators. In particular they commute with $`c`$ and $`W_h`$.

Define
```math
V_\pm=\tfrac14(1\pm c)(1\pm W_h)V .
```
These vectors have respectively matching $`+,+`$ and $`-,-`$ signs. The unmatched signs are killed by $`W_h+c`$. Equations (5)–(7) give
```math
\boxed{\displaystyle
           \mathfrak t(\mathcal H_h)=
                4 A_f^*\big(
                     \langle\mathcal L_h V_+,V_+\rangle
                     -\langle\mathcal L_h V_-,V_-\rangle\big).}      \tag{8}
```
The first vector lies in $`\operatorname{Jac}(Y)(\mathbb Q)\otimes\mathbb Q`$, and the second corresponds to a vector of $`\operatorname{Jac}(Y)^{(-59)}(\mathbb Q)\otimes\mathbb Q`$ by the quadratic twist through $`[-1]`$. Indeed $`c`$ acts by the two respective signs and the twist isomorphism over $`K`$ is an isometry for the canonical polarization. The rational endomorphisms commute with this twisting operation. If only ordinary quadratic heights of points are desired, each bilinear expression is
```math
\langle\mathcal L v,v\rangle
              =\tfrac14\big(\|(\mathcal L+1)v\|^2-
                                      \|(\mathcal L-1)v\|^2\big),
                      \qquad \|x\|^2=\langle x,x\rangle.
```
After clearing rational denominators these are genuine point heights. The norm square in this notation is twice the canonical quadratic height in the convention of [`marked-exceptions.md`](marked-exceptions.md).

For a precise sign description one may also diagonalize the commuting operators over the reals on the finite-dimensional height space. On a surviving simultaneous eigenspace the sign of a nonzero term is the product of
* $`+1`$ or $`-1`$ according to the sign of $`c`$,
* the sign of $`P_f^Y`$ on that eigenspace,
* $`+1`$ or $`-1`$ according as the dyadic component is $`1-P_3`$ or $`P_3-P_1`$,
* $`-1`$ on the $`d`$-old part and $`+1`$ on the $`d`$-new part,
* $`\prod_{r\in P,\ r\ {\rm new}}w_r`$.

In fact $`|a_d|\le2\sqrt d<d-1`$ and $`|a_r|\le2\sqrt r<r+1`$ on the lower unramified systems, so (4) and (6) give exactly these signs. The coefficient $`A_f^*`$ is positive. Although $`P_f`$ was chosen to be a projection on the base modular space, its value on $`Y`$ at a moving level need not be a projection or nonnegative. One may choose its square already in the definition of every test and every finite coefficient in [`marked-59.md`](marked-59.md). That choice makes $`P_f^Y`$ positive semidefinite and does not change its action on the base space. The other signs remain. The real spectral components need not individually be rational points, which is why (8) is phrased using the rational operators.

## 5. Removing contributions inherited from lower moving levels

For a fixed inert $`l`$ and odd $`u\ge1`$, write $`Y_u,V_u,\mathcal L_u`$ for the data at $`h=l^u`$. At $`u\ge3`$ the map $`a_u:Y_u\to Y_{u-2}`$ has degree $`l^2`$ and $`(a_u)_* V_u=V_{u-2}`$. Here the norm-one label representatives, the line choices and the canonical classes are all compatible with forgetting the deep local order. Define
```math
V_u^\circ=
                 \begin{cases}
                      V_1,&u=1,\\
                      V_u-l^{-2}a_u^*V_{u-2},&u\ge3 .
                 \end{cases}
```
For $`u\ge3`$ this lies in the kernel of $`(a_u)_*`$, orthogonal to the pullback from $`Y_{u-2}`$. All operators of (8) and the two sign projections commute with these maps, including $`W_h`$ since the local generators at successive levels differ by the central scalar $`l`$.

Put $`C_u=\mathfrak t(\mathcal H_{l^u})`$ and let $`C_u^\circ`$ denote the right side of (8) formed with $`V_u^\circ`$. By orthogonality and the degree formula
```math
C_1=C_1^\circ,\qquad
                  C_u=C_u^\circ+l^{-2}C_{u-2}\qquad(u\ge3).         \tag{9}
```
Thus the height series can be written using only the parts orthogonal to all preceding moving levels. More precisely,
```math
\lim_{Y\to\infty}\sum_{\substack{l^u\in\mathcal I\\ l^u\le Y}}
                    \log l\, C_u
       =
      \lim_{Y\to\infty}\sum_{\substack{l^u\in\mathcal I\\ l^u\le Y}}
                    \frac{\log l}{1-l^{-2}}\, C_u^\circ .            \tag{10}
```
Each $`C_u`$ on either side uses the prime $`l`$ in its summation index. To check the convergence and ordering, the analytic bounds and tail comparison in [`marked-59.md`](marked-59.md) give
```math
\sum_l\sum_{\substack{u\ge3\\u\ {\rm odd}}}
                             \log l\,|C_u|<\infty,\qquad
                 \sum_l\log l\,l^{-2}|C_1|<\infty .
```
For the second assertion use the individual bound of [`marked-shifts.md`](marked-shifts.md) (5) on the fixed Fourier support when $`l>B`$. Finitely many small values of $`h`$ require no bound. The difference terms of (9) are therefore absolutely summable after the indicated logarithmic weights. In particular at each fixed $`l`$ one may sum (9) to infinity. The difference between the two arrays in (10) is absolutely summable and has zero sum for every $`l`$, which proves (10) with the same ordinary cutoff.

The prime term with $`u=1`$ is known here to converge only in the signed combination of (8). Neither rearrangement of the prime series nor termwise summation of separate positive and negative height sectors is justified by this proof. With the assumptions of [`marked-59-all.md`](marked-59-all.md) one can use (10) directly in its real formula (2). With just the inputs of [`marked-59.md`](marked-59.md) only the height tail $`h>B`$ is needed, and the finitely many omitted terms in (10) are subtracted in the original $`C_u`$ convention. These statements do not express the resulting signed sum as a determinant on the given rational elliptic curve.
