# The division primes of exponent one

Use [`marked-norms.md`](marked-norms.md) and [`marked-exceptions.md`](marked-exceptions.md) at a fixed $`D=Ah`$. Let $`\ell`$ be inert in $`K=\mathbb Q(\sqrt{-3})`$ with $`\ell\parallel D`$, and let $`v\mid\ell`$ in $`K`$. Then $`\ell\ge5`$ in the cases considered here. Let $`U_i^{\rm old,\ell}`$ denote the $`\ell`$-old component of $`U_i`$ at level $`3D b_0`$. We use the formula $`U_i=d_i-G_i`$ in the indexing of [`marked-norms.md`](marked-norms.md). In particular $`Z_i(n)`$ is again the **sum** of the two oriented divisors on the diagonal quotient.

Under the uniformization inputs below the precise local statement, for $`\ell\nmid n`$, is
```math
\boxed{\displaystyle
       I_v(Z_i(n),E_0)
         = L_{i,\ell}(n)+
                      \frac{18}{\log\ell}\ U_i^{\rm old,\ell}(n).}  \tag{1}
```
The correction on the right is rational. The finite norm count is the horizontal term on the uniformizing model. All the vertical terms together have unramified Hecke spectrum at $`\ell`$, and the coefficient in (1) follows by comparing with the two traces of the analytic projection. In particular the discrepancy in (5) of [`marked-exceptions.md`](marked-exceptions.md) at this prime is removed in its entirety on the $`\ell`$-new projection, for the stated indices.

This proof handles a maximal local quaternion order. It does not apply to the prime 2 of exponent five. Nor do we assert (1) when $`\ell\mid n`$.

## 1. Precise uniformization inputs

Put $`D'=D/\ell`$ and
```math
B^\star=K+KJ,\qquad J^2=-D',\quad Jx=\bar xJ .
```
This is the definite quaternion algebra obtained by switching $`\ell`$ and infinity in $`B_D`$. Indeed the ratio $`-1/\ell`$ is a local norm away from those two places, including at 3 where it is a unit square. As in [`marked-good.md`](marked-good.md) §3, fix the comparisons away from $`\ell`$ so that they restrict to the identity on $`K`$ and send $`J`$ to a local unit times $`j`$. If the comparisons are already specified compatibly with $`K`$, a norm-one scalar adjustment of $`J`$ makes these multipliers units at all split places by class number one. At $`\ell`$ the order $`\mathcal O_\ell+\mathcal O_\ell j`$ is the maximal division order, since $`v_\ell(D)=1`$ and $`K_\ell`$ is unramified quadratic. In $`B^\star_\ell=M_2(\mathbb Q_\ell)`$ use the integral model with $`\mathcal O_\ell=\mathcal O_{K,\ell}`$ acting by multiplication and $`J`$ by a unit times conjugation. Its integral order $`\mathcal O_\ell+\mathcal O_\ell J`$ is the full matrix order. Write $`U^\ell`$ for the level of $`X`$ away from $`\ell`$ transferred by these comparisons.

Here is the form of Čerednik–Drinfeld uniformization with CM compatibility used in the proof, over the completed maximal unramified base at $`\ell`$. We specify it as an imported geometric input, including the CM point and integral-model conventions.
* Use the uniformization by the Drinfeld half-plane with factors
```math
B^{\star,\times}(\mathbb Q)\backslash
             \left(\Omega_\ell\times\mathbb Z\times
                                B^{\star,\times}(\mathbb A_f^\ell)/U^\ell
             \right).
```
An element $`\beta`$ acts by the fractional linear action at $`\ell`$, adds $`v_\ell(\operatorname{nrd}\beta)`$ on $`\mathbb Z`$, and acts on the left away from $`\ell`$. The away-from-$`\ell`$ level and Hecke actions use the last factor. Uniformization for $`X_0`$ and the forgetful map is compatible with this convention.
* Choose the CM lift $`x_0`$ to be $`[z,0,1]`$ with $`z`$ a $`K_\ell^\times`$-fixed point in $`\Omega_\ell`$, reducing on the standard vertex to a nonrational point of $`\mathbb P^1(\mathbb F_{\ell^2})`$. For $`\alpha\in\mathcal S_i(n)`$, $`b_1=h,\ b_2=D`$, the point $`[\alpha z_0]=[z_0,\alpha^{-1}]`$ is represented by
```math
[\,z,\,-v_\ell(b_i n),\,(\alpha^{-1})^\ell\,],
```
with the last entry transported by the local comparisons. This is the compatibility of the CM embeddings, the prime-to-$`\ell`$ action and the height coordinate of the maximal local division level. The argument uses this choice of $`z`$ for height zero. When the height is odd only its vertex and its nonrational reduction are needed.
* On the integral uniformization the original components correspond to the same quotient with the half-plane replaced by vertices of the Bruhat–Tits tree. The nonrational residue disks on the component lines are ordinary smooth disks of that formal model before taking finite stabilizers. Use the tame coarse quotient there. A regular resolution of the node quotients can insert components over the nodes. The smooth sections considered below meet only the original components. These statements are used also for the compatible change of level away from $`\ell`$.

We will use the standard Hecke description of functions on a definite quaternion double quotient. Its good eigensystems come from characters through the norm and the weight-two cuspidal Jacquet–Langlands transfer. Full $`\operatorname{GL}_2(\mathbb Z_\ell)`$ level gives unramified local representations at the split prime $`\ell`$. On the original indefinite curve $`X`$, a division prime has discrete series transfer. This is the only additional spectral input.

## 2. The horizontal intersection

Take $`n`$ prime to $`\ell`$, and write $`e=v_\ell(b_i)\in\{0,1\}`$. In the tree the determinant valuation modulo two records the change of vertex color. The class of the standard vertex with height $`-e`$ has different color invariant from the standard vertex with height zero if $`e=1`$. Thus the $`e=1`$ points cannot meet $`x_0`$ horizontally. In the first norm equation of [`marked-norms.md`](marked-norms.md) the assumption $`e=1`$ means $`\ell\mid h`$, and in the second $`\ell\mid D`$. In both cases every term of the equation is a multiple of $`\ell`$, so $`L_{i,\ell}(n)=0`$ as required.

For $`e=0`$ use the representatives of $`\Gamma_\Delta\backslash\mathcal S_i(n)`$. A lift of the component of a point to the standard component at $`x_0`$ is given by $`\beta\in B^{\star,\times}(\mathbb Q)`$ with
```math
\operatorname{nrd}\beta=b_i n,\qquad
     \beta^\ell\in U^\ell\alpha,\qquad
     \beta_\ell\in\operatorname{GL}_2(\mathbb Z_\ell).              \tag{2}
```
Indeed the away conditions prescribe the norm valuations away from $`\ell`$, the height condition prescribes valuation zero at $`\ell`$, and the norm is positive. The vertex condition then gives exactly the last condition in (2). Taking the union over the representatives gives all actual elements
```math
\beta=a+cJ\in b_i\mathcal O+\mathcal O J,\qquad
                             \mathrm N(a)+D'\mathrm N(c)=b_i n .
                                                                         \tag{3}
```
The inclusion follows from the integral identifications away from $`\ell`$ and the full matrix order at $`\ell`$. Conversely prescribe the indicated cosets for $`\alpha`$ away from $`\ell`$ from a given $`\beta`$, and at $`\ell`$ a unit of the division order with the prescribed norm $`b_i n`$, possible by the unramified norm on units. Strong approximation at fixed positive norm gives the required $`\alpha`$, unique up to the left action of $`\Gamma_\Delta`$, exactly as in [`marked-good.md`](marked-good.md) §4. The split column weight is the same on $`\alpha`$ and $`\beta`$. This describes the collection of component lifts including multiplicities, before testing whether their points meet.

Choose a basis on the standard disk over the unramified quadratic extension by the two eigenlines of $`\mathcal O_\ell`$. These are integrally transverse since the extension is unramified. In this basis $`z`$ is the first eigenline and the operator $`J`$ exchanges the lines with unit factors. The first column of $`\beta_\ell`$ therefore has entries a chosen embedding of $`a`$ and a unit times an embedding of $`c`$. As its determinant is a unit, the point $`\beta z`$ reduces to $`z`$ precisely when $`c\equiv0\bmod\ell`$. Then $`a`$ is a unit and the intersection length in the disk is $`v_\ell(c)`$. Zero $`c`$ has zero weight by the split conditions.

The stabilizer of this standard component with its height and away marking is the set in (2) for the base point of norm one. Thus it consists of the six units in $`\mathcal O^\times`$, since $`\mathrm N(a)+D'\mathrm N(c)=1`$ forces $`c=0`$ as $`D'>1`$. They fix $`z`$, and modulo the signs they act on the disk parameter by the ratio of the conjugate embeddings, of order three. The coarse length is three times the disk length, by the tame invariant parameter $`T^3`$. There are six actual choices in (2) whenever that component can be lifted there. Consequently each oriented contribution to the coarse intersection is one half the weighted sum of $`v_\ell(c)`$ in (3) over $`c\ne0`$ divisible by $`\ell`$.

Writing $`c=\ell y`$ and $`j'=\ell J`$ gives $`(j')^2=-D\ell`$, and the weight becomes $`1+v_\ell(y)`$. The factor $`\ell`$ does not change a split vanishing test. Thus the terms are precisely the finite norm list with its specified length, with the two coordinates named as in the appropriate row of [`marked-norms.md`](marked-norms.md). The second orientation has the same sum by conjugating the coordinates. We obtain
```math
I_v^{\rm hor}(Z_i(n),[x_0])=L_{i,\ell}(n).        \tag{4}
```

## 3. The vertical term is a function on two finite vertex sets

The images of all the CM sections in §2 on the geometric special fibers, allowing all these $`n`$, form a finite set on the original components. Indeed there are finitely many vertex classes. In a fixed chart the normalized action of a matrix carrying one standard vertex to another is induced by a matrix integral and invertible at $`\ell`$, up to a scalar. Its reduction transports the nonrational $`\mathbb F_{\ell^2}`$ point to another such point, hence always away from the nodes. Finite stabilizers there are tame. In fact a rational quaternion division algebra has no element of prime order at least five, by the degree of the cyclotomic polynomial, and the vertex stabilizers here, with the height fixed, have norm one and are finite. The smooth-disk quotient is again smooth by the tame parameter argument. Thus the pointed horizontal sections meet smooth points on original components, including after regular resolution.

In the definition of $`E_0`$ choose the auxiliary divisor $`R`$ locally with support reducing away from all these points on the base and away from the branch and node loci. This can be done over an unramified extension by lifting a general smooth point and averaging the conjugates. It gives the same local symbol by the projection formula for changes of $`R`$. The horizontal intersection with the pullback of $`R`$ is now zero for all the divisors in §2. In particular (4) supplies the whole horizontal term in the symbol for this choice.

On the regular model the remaining vertical correction is a fixed rational linear functional of the vector of component intersection degrees of the closure of $`Z_i(n)`$. Indeed the vertical divisor to be added is obtained by solving the fixed intersection-matrix system modulo the total fiber. Pairing it with the fixed degree-zero test is independent of the choice of solution. All entries coming from inserted components for the source vector are zero by the preceding smooth-point description. Thus it suffices to use the vector $`\operatorname{sp} Z_i(n)`$ on the original vertices, counting the sections with their weights. This gives
```math
I_v(Z_i(n),E_0)
             =L_{i,\ell}(n)+\Lambda\big(\operatorname{sp} Z_i(n)\big)
                                \qquad(\ell\nmid n)                \tag{5}
```
for a single rational linear functional $`\Lambda`$ on the degree-zero component vectors. We may extend it arbitrarily to the full finite vector space.

We record the level at $`\ell`$ of these vertices. Write a vertex of the tree as $`t\operatorname{GL}_2(\mathbb Z_\ell)\mathbb Q_\ell^\times`$, with height $`a`$. Put
```math
\epsilon\equiv a-v_\ell(\det t)\pmod2,\qquad
                             \epsilon\in\{0,1\}.
```
This is invariant under the diagonal rational action. Use a scalar to normalize $`v_\ell(\det t)=a-\epsilon`$, which determines its class modulo right $`\operatorname{GL}_2(\mathbb Z_\ell)`$. In this way the two vertex sets identify with two copies of
```math
B^{\star,\times}(\mathbb Q)\backslash B^{\star,\times}(\mathbb A_f)
                    /\big(U^\ell \operatorname{GL}_2(\mathbb Z_\ell)\big).
                                                                         \tag{6}
```
This description and the action by away-from-level double cosets are compatible. In particular the specialization of a good Hecke translate is the same Hecke translate of the vertex vector. Multiplicities are counted by the full coset sum, even when multiple terms reach the same vertex. This verification uses the equivariance of the uniformization away from $`\ell`$ and the fact that the sections under consideration remain in the smooth disks. No claim that the component graph has a single vertex is needed.

## 4. Separating the two spectra

Fix $`n_0`$ supported on the primes of $`3D b_0`$ and prime to $`\ell`$. Consider $`n=n_0 m,\ (m,3D b_0)=1`$. The discrepancy $`\delta_{i,\ell}`$ of [`marked-exceptions.md`](marked-exceptions.md) on this orbit is $`2\Lambda(\operatorname{sp} Z_i(n))`$ by (5), since $`K_\ell`$ is unramified quadratic. By (6) and the Hecke relation for $`Z_i`$, it is a combination of eigensystems unramified at $`\ell`$, allowing also the characters through the norm. The representations on the differentials of $`X`$ have no such constituent by the division-prime transfer. All the good operators on the finite-dimensional spaces here are simultaneously diagonalizable. The assertion about characters through the norm also follows by separation of their eigenvalue sizes from cuspidal Hecke bounds.

On the combined rational spaces of [`marked-exceptions.md`](marked-exceptions.md) §4 and the vertex representation of (6), choose a polynomial $`P`$ in the good Hecke operators acting by one on the systems unramified at $`\ell`$ and by zero on the others. This is possible by multiplicity one and rational interpolation. More explicitly, the cusp space at $`3D b_0`$ splits over $`\mathbb Q`$ into the old and new parts at $`\ell`$, which distinguish these two types since $`\ell\parallel 3D b_0`$. The whole vertex space is on the first side and the whole Jacobian space is on the second. The two finite sets of eigencharacters are disjoint and Galois-stable. The idempotent over $`\mathbb C`$ on the joint eigenspaces therefore has a rational polynomial representative.

Apply this polynomial on the good Hecke orbit to (5) of [`marked-exceptions.md`](marked-exceptions.md). The relations of that note justify the operation on every discrepancy sequence, or one may expand the polynomial by the usual good Hecke recursion. The Jacobian term is zero, and $`P`$ fixes the discrepancy at $`\ell`$ itself. Thus
```math
36 U_i^{\rm old,\ell}(n)=
                \delta_{i,\ell}(n)\log\ell
                   +\sum_{w\ne\ell}(P\delta_{i,w})(n)\log w .      \tag{7}
```
The sum is over rational primes, with finite support by [`marked-exceptions.md`](marked-exceptions.md). All the discrepancy coefficients in this equation are rational.

Finally $`U_i^{\rm old,\ell}`$ has rational coefficients times $`\log\ell`$. Indeed exactly one of the two factors of the product carries the $`\ell`$-dilation. By the two trace identities of [`marked-spectrum.md`](marked-spectrum.md) §1, before and after $`W_\ell`$ each trace is either zero or a rational holomorphic theta product times $`\pm 2\log\ell`$, according as the $`\ell`$-dilation falls on the undifferentiated or differentiated factor. The lower undilated products are cusp forms by the disjoint auxiliary supports. The old projection is recovered from the two traces by inversion of the rational operator with diagonal $`\ell+1`$ and off-diagonal $`T_\ell`$, invertible by the Hecke bound. This proves the rationality assertion for both placements and also when $`\ell\mid h`$.

Prime-log independence in (7) now gives
```math
\delta_{i,\ell}(n)
                          =36\,U_i^{\rm old,\ell}(n)/\log\ell .
```
Substituting the definition of this discrepancy proves (1) since the orbit parameter $`n_0`$ was arbitrary. In particular the factor $`18`$ in the individual local symbol comes from the residue degree two, after the $`36`$ in the absolute global comparison.

The argument depends on the good-level trace on the analytic side and the precise integral and CM uniformization in §1. Neither a formula for the vertical lengths in isolation nor a spectral-gap estimate at varying level is assumed. The cases of a deeper division order, bad split level, and the ramified CM prime 3 are not covered.
