# Saturating the rational summands of a multiquadratic point lattice

We give two finite tests. In a biquadratic field an obstruction on the intersection of the four rational **point** images determines all order-four elementary divisors. This works for arbitrary rational two-torsion and allows larger torsion over the field. In a multiquadratic field of any degree there is a recursive test using classes in $`H^1(F,E[2])`$, provided $`E(L)[2^\infty]=E(F)[2]`$. Both tests use the actual point groups of the rational constituents. Neither requires an analytic leading formula, a finiteness assertion for the Tate–Shafarevich group, nor knowledge of generators of $`E(L)`$.

## 1. Point lattices and the first layer

Let $`E/F`$ be an elliptic curve over a number field and $`L/F`$ multiquadratic with group $`G`$ of order $`2^d`$. For $`\chi\in G^\vee=\operatorname{Hom}(G,\mathbb F_2)`$ put $`\epsilon_\chi=(-1)^\chi`$. Identify each quadratic twist $`E_\chi`$ with $`E`$ geometrically using a twist isomorphism, including the trivial twist. Thus $`P\in E_\chi(F)`$ means $`gP=\epsilon_\chi(g)P`$ for every $`g`$ in the absolute Galois group of $`F`$, with $`\chi`$ evaluated on its restriction. These identifications agree on $`M=E[2]`$.

Use the lattices
```math
\Lambda=E(L)/E(L)_{\rm tors},\quad
   \Lambda_\chi=E_\chi(F)/E_\chi(F)_{\rm tors},\quad
   \Lambda_0=\bigoplus_\chi\Lambda_\chi,\qquad I=\Lambda/\Lambda_0 .
```
The direct sum embeds by distinct character spaces over $`\mathbb Q`$. The undivided projectors $`N_\chi=\sum_{\sigma\in G}\epsilon_\chi(\sigma)\sigma`$ map actual field points to $`E_\chi(F)`$ and sum to $`2^d`$, so $`I`$ is killed by $`2^d`$. With heights summed over the field, orthogonality of the character spaces gives
```math
R(E/L)=\frac{2^{d\,\operatorname{rank}\Lambda}}{|I|^2}
                                   \prod_\chi R(E_\chi/F).          \tag{1}
```

Write $`V=H^1(F,M)`$, with $`\delta_\chi`$ the Kummer class on $`E_\chi(F)`$, and put
```math
\mathcal P_\chi=\delta_\chi E_\chi(F),\qquad
 \mathcal T_\chi=\delta_\chi E_\chi(F)_{\rm tors},\qquad
 \mathcal T_*=\operatorname{res}_{L/F}^{-1}
                        \delta_L E(L)_{\rm tors}.
```
Here $`\delta_L`$ is the ordinary Kummer map of $`E/L`$ at two. The space $`\mathcal T_*`$ includes the kernel of restriction. Each $`\mathcal T_\chi`$ lies in it. In general one can test membership by restriction and the finite list of torsion classes. In the common case where $`E(L)[2^\infty]=E(F)[2]`$, it equals $`\mathcal T_0+\ker\operatorname{res}_{L/F}`$, using the trivial character in the subscript. The first test is
```math
I[2]\ \simeq\
       \ker\!\left(\bigoplus_\chi\mathcal P_\chi/\mathcal T_\chi
          \xrightarrow{\ \sum\ } V/\mathcal T_*\right).             \tag{2}
```
Indeed multiplication by two identifies $`I[2]`$ with the parity vectors in $`\Lambda_0/2\Lambda_0`$ divisible by two in $`\Lambda`$. Restricting the Kummer class of their sum gives precisely the displayed condition. Denote the dimension of the kernel by $`a`$.

## 2. A second rational class in the biquadratic case

For §§2–4 let $`d=2`$. Define
```math
U=\bigcap_\chi\mathcal P_\chi,\qquad
           U_{\rm tor}=\bigcap_\chi\mathcal T_\chi,\qquad
           V' = V/\left(\mathcal T_*+\sum_\chi\mathcal P_\chi\right).
```
The diagonal map $`j:U/U_{\rm tor}\to I[2]`$ in (2) is injective since the four copies sum to zero. We construct a linear map
```math
\mathcal D:U/U_{\rm tor}\longrightarrow V'
```
with
```math
\boxed{\displaystyle
       2I=j(\ker\mathcal D),\qquad
       I\simeq(\mathbb Z/4)^b\oplus(\mathbb Z/2)^{a-b},
                                 \quad b=\dim\ker\mathcal D .}       \tag{3}
```

Choose $`y\in U`$ and a representative cocycle $`Y`$. For each $`\chi`$ take $`P_\chi\in E_\chi(F)`$ of class $`y`$, and a geometric half $`Q_\chi`$ of $`P_\chi`$ such that
```math
gQ_\chi=\epsilon_\chi(g)Q_\chi+Y(g).
```
Such halves exist because the Kummer cocycles are cohomologous, and changing a half by a point of $`M`$ realizes its coboundary. Negation is trivial on $`M`$. Put $`Z=\sum Q_\chi`$, so $`Z\in E(L)`$ and $`2Z=\sum P_\chi`$. Choose a geometric half $`H`$ of $`Z`$. The required class is represented by
```math
z(g)=gH-H+\sum_{\chi(g)=1} Q_\chi,\qquad
                      \mathcal D(y)=[z]\bmod\left(\mathcal T_*+
                                              \sum_\chi\mathcal P_\chi\right).
                                                                    \tag{4}
```
Indeed $`gZ-Z=-\sum_{\chi(g)=1}P_\chi`$, so $`2z(g)=0`$. The last sum in (4) is a cocycle in the geometric point group. In comparing its values at $`g,h,gh`$, the sign terms combine by the character law and the extra summand is $`\#\{\chi:\chi(h)=1\}Y(g)=0`$ because the number is zero or two. Thus $`z`$ is a cocycle with coefficients in $`M`$, even when $`M`$ is a nontrivial Galois module. Its restriction represents $`\delta_L Z`$.

**Choice checks.** Changing $`H`$ adds a coboundary. For fixed $`P_\chi`$, changing the halves or the common representative changes $`Z`$ by a point of $`E(L)[2]`$. For different point representatives of $`y`$, their differences are doubles on the corresponding rational twists. Therefore $`Z`$ changes by a sum of rational twist points and a field two-torsion point. Restriction of (4) then changes by the Kummer class of this sum, so the difference of the classes in $`V`$ lies in $`\mathcal T_*+\sum\mathcal P_\chi`$. Changing the sign of a twist identification is included, since $`-P_\chi-P_\chi=-2P_\chi`$. Changing a basis of $`M`$ acts on all classes by the same coordinate change. For $`y\in U_{\rm tor}`$ the $`P_\chi`$ may all be torsion and so is $`Z`$, giving zero in $`V'`$. Choosing sums of the representatives and halves for a sum of two classes proves linearity. This proves well-definedness in full generality.

Under (2) the class of $`Z`$ in $`I[2]`$ is $`j(y)`$. By restriction,
```math
\mathcal D(y)=0 \quad\Longleftrightarrow\quad
       Z\in 2E(L)+E(L)_{\rm tors}+\sum_\chi E_\chi(F)
       \quad\Longleftrightarrow\quad j(y)\in2I .                     \tag{5}
```
For the first equivalence, if the right side holds, subtract the rational Kummer classes of the twist summands from $`[z]`$. The remainder restricts to a torsion class, which is the defining condition for $`\mathcal T_*`$. It remains to prove that every element of $`2I`$ is diagonal.

## 3. Why every double is diagonal

For $`P\in E(L)`$ take $`P_\chi=N_\chi P`$ and put $`y_\chi=\delta_\chi P_\chi`$. For any two different characters let $`\sigma`$ be the nonidentity element in the kernel of $`\chi+\psi`$, and let $`\epsilon=\epsilon_\chi(\sigma)=\epsilon_\psi(\sigma)`$. Orthogonality gives the exact equality
```math
P_\chi+P_\psi=2(P+\epsilon\sigma P).
```
The point on the right inside the parentheses is defined, after twisting by $`\chi`$, over the quadratic field $`F_{\chi+\psi}`$ fixed by $`\sigma`$. Thus
```math
y_\chi+y_\psi\in
                     \ker(V\to H^1(F_{\chi+\psi},M)).                \tag{6}
```

We record the elementary kernel argument for all two-torsion images. For a nonzero quadratic character $`\lambda`$, the kernel is the image of $`\lambda M(F)`$, meaning the classes $`g\mapsto\lambda(g)T`$ for $`T\in M(F)`$. If $`M(F)=0`$ the image of Galois on $`M`$ contains a three-cycle, which still occurs over every quadratic extension. Then $`M(F_\lambda)=0`$ and inflation–restriction gives zero. For full rational two-torsion the assertion is immediate. If $`\dim M(F)=1`$, let $`\omega`$ be the character of the two-torsion splitting field and $`T_0`$ the nonzero rational two-torsion point. For $`\lambda\ne\omega`$, $`M(F_\lambda)=M(F)`$ and the kernel is generated by $`\lambda T_0`$. For $`\lambda=\omega`$ the cyclic order-two cohomology of $`M`$ is zero because the transvection has the same line for the kernel and image of $`1-\sigma`$. The classes $`\lambda T_0`$ have exactly the relation $`\omega T_0=0`$ over the entire space of quadratic characters, by taking the coboundary of either nonrational two-torsion point.

It follows that for one common $`T\in M(F)`$ we have
```math
y_\chi=y_0+\chi T\qquad\text{for all }\chi .
```
With the full module rational, write $`y_\chi-y_0=\chi T_\chi`$ and compare any two distinct nontrivial characters in (6). Their independence forces equality of the two $`T_\chi`$. The same works for the one-dimensional fixed subspace when $`\omega`$ is outside $`G^\vee`$. If $`\omega`$ belongs to $`G^\vee`$, the classes satisfy $`y_\chi=y_{\chi+\omega}`$, and the remaining difference is either zero or the unique nonzero class $`\chi T_0`$ for $`\chi\notin\{0,\omega\}`$. This gives the required common $`T`$ in that case as well.

For the rational two-torsion point $`T`$ viewed on each twist, the Kummer formula gives
$`\delta_\chi(T)=\delta_0(T)+\chi T`$, by using the same geometric half and the two signs. Hence every $`P_\chi+T`$ has class $`y_0+\delta_0(T)`$. The sum of all four corrections is zero and the sum of the original projectors is $`4P`$. Under (2), $`2[P]\in I[2]`$ is consequently in the image of $`j`$. Combining with (5) proves (3), since $`4I=0`$.

## 4. Square classes and the four-curve lattice

For full rational two-torsion one can evaluate (4) without taking a geometric half of $`Z`$. Compute the ordinary Kummer coordinates of $`Z`$ over $`L`$. By (4) each coordinate $`c\in L^\times/L^{\times2}`$ descends to a rational square class over $`F`$. For an explicit descent, take a nonzero representative in $`L`$. For each $`\sigma\in G`$ choose square roots $`u_\sigma^2=\sigma c/c`$ in $`L`$, with $`u_1=1`$. Try all signs and a fixed $`F`$-basis of elements $`b\in L`$ until
```math
c\left(\sum_{\sigma\in G}\sigma(b)u_\sigma
                         \right)^2\in F^\times .
```
This suffices as the rational representative. Indeed $`c=a w^2`$ with $`a\in F^\times,w\in L^\times`$ by descent. For the signs $`u_\sigma=\sigma(w)/w`$ the expression is $`a\,\operatorname{Tr}_{L/F}(bw)^2`$, nonzero for at least one basis element. Different successful choices differ by a class in the kernel of restriction, hence give the same obstruction in $`V'`$. The geometric halves $`Q_\chi`$ used to construct $`Z`$ are obtained by ordinary point halving on the four rational curves, with the common Kummer cocycle as in §2.

Here is a check on the fixed example of [`cassels-four.md`](cassels-four.md). Use
```math
E:y^2=x(x-10)(x-17),\qquad D=15121,\qquad
              L=\mathbb Q(\sqrt D,\sqrt{-3}).
```
The four rational curves $`E,A=E_D,C=E_{-3},B=E_{-3D}`$ have ranks $`2,0,0,2`$ using the rational inputs there. Use additive notation for pairs of square classes with
```math
T_1=(170,-10),\quad T_2=(10,-70),\quad
                 P_m=(m,1),\quad Q_m=(1,m).
```
The torsion images on $`E_m`$ are generated by $`T_1+Q_m,T_2+P_m`$. In fact there is no field four-torsion, since $`T_1,T_2`$ stay independent modulo
$`K=\langle P_D,Q_D,P_{-3},Q_{-3}\rangle`$
by the valuations at 17 and 7. Here $`K`$ is precisely the kernel of restriction. Modulo the torsion images the two free generators of the Kummer space on $`E`$ are represented by $`(1,-1),(2,-2)`$, and the two on $`B`$ by $`(-30,-70),(170,30)`$, by the rational calculations in [`cassels-full-two.md`](cassels-full-two.md) and [`cassels-companion.md`](cassels-companion.md). These are statements about bases modulo doubles, with no requirement that the displayed points already generate the integral lattices.

The two classes on $`E`$ are independent modulo $`\mathcal T_*=\langle T_1,T_2\rangle+K`$. Indeed at $`17,7`$ the coefficients of $`T_1,T_2`$ must vanish and at $`3,D`$ the remaining $`K`$-coordinates must vanish. The two classes on $`B`$ are the torsion classes on $`C`$, so both vanish in this quotient. Thus $`a=2`$ in (2), entirely supported on the $`B`$ summand. Also $`U=0`$, since the torsion-only spaces of $`A,C`$ have zero intersection by the valuations at $`D,3`$. It follows that $`I=(\mathbb Z/2)^2`$, and more precisely
```math
\Lambda=\Lambda_E\ \perp\ \tfrac12\Lambda_B,
               \qquad R(E/L)=16R_E R_B .                            \tag{7}
```
The half of the $`B`$ lattice is inside its rational character space in $`\Lambda\otimes\mathbb Q`$. Equality in (7) follows because every parity of the $`B`$ lattice admits division by two in $`\Lambda`$, and these exhaust the index. The factor four in each height over $`L`$ exactly cancels the factor from halving on this second summand. This refines the index comparison in the four-curve note.

In the moving rank-four family of [`incidence-character-overlap.md`](incidence-character-overlap.md) §7, (2) is exactly (14) there. In the remaining case $`a=3`$ with a common nonzero point class, (4) gives a single additional membership test. Indeed $`\dim U\le1`$ there since a common class with zero free parity on the first curve has to project to zero in the common quotient and can have no free parity on the third curve either. The two resulting torsion images have zero intersection by their difference at 3. Thus if $`a=3`$ the index is 16 precisely when the common nonzero class exists and its obstruction vanishes. Otherwise the index is eight. This replaces a membership question in the full field point lattice by a rational two-descent calculation.

## 5. Any multiquadratic degree with unchanged elementary two-torsion

Return to general $`d\ge1`$, and now suppose
```math
E(L)[2^\infty]=E(F)[2].                    \tag{8}
```
The group in (8) may be zero. We give a finite procedure determining $`I[2^k]`$ for every $`1\le k\le d`$, with no higher-degree Kummer cohomology as input.

Choose an ordered basis $`\sigma_1,\ldots,\sigma_d`$ of $`G`$. A character is indexed by the set $`A\subseteq\{1,\ldots,d\}`$ on which its values on that basis are one. The corresponding rational twist is denoted by $`E_A`$. For each vector of $`\Lambda_0/2^k\Lambda_0`$ choose actual rational representatives $`P_A\in E_A(F)`$. The vector belongs to the image of $`I[2^k]`$ under multiplication by $`2^k`$ exactly when there is a successful branch of the following test.

* Try all shifts $`P_A\mapsto P_A+T_A`$ with $`T_A\in E(F)[2]`$. With the shifted points define
```math
R^0_B=\sum_{A\supseteq B}P_A\qquad(|B|\le k).
```
* At stage $`j=0,\ldots,k-1`$, and for each $`|B|\le k-j-1`$, form the $`G`$-cocycle in $`E(L)`$ specified by
```math
b^j_B(\sigma_i)=R^j_{B\cup\{i\}}.                  \tag{9}
```
Choose a geometric half $`H_B`$ of $`R^j_B`$. The branch can continue only when the following class vanishes in $`H^1(F,M)`$.
```math
\left[g\mapsto gH_B-H_B+b^j_B(g|_L)\right].          \tag{10}
```
If the class vanishes, choose a half $`R^{j+1}_B`$ for which the cocycle itself is zero. Keep all such choices when passing to the next stage.
* A branch succeeding through $`j=k-1`$ supplies a point $`R^k_{\varnothing}\in E(L)`$ with the required divisibility.

All branch choices in a successful halving step differ by elements of $`E(F)[2]`$, so only finite choices are involved. The rational cocycles (10) can be computed in finite Galois extensions containing the indicated halves. The procedure may be large. No claim of practical efficiency is needed.

### 5.1. Consistency of the halving conditions

The recursive relations are
```math
2R^{j+1}_B=R^j_B,\qquad
              (1-\sigma_i)R^{j+1}_B=R^j_{B\cup\{i\}}.               \tag{11}
```
At stage zero we have $`(1-\sigma_i)R^0_B=2R^0_{B\cup\{i\}}`$. At any later stage (11) implies $`(1-\sigma_i)R^j_B=2R^j_{B\cup\{i\}}`$ when both sides are defined. In particular the prescribed value (9) is killed by $`1+\sigma_i`$. The commutation relations
```math
(1-\sigma_l)b^j_B(\sigma_i)
                          =(1-\sigma_i)b^j_B(\sigma_l)
```
hold as well. At $`j=0`$ the two sides equal $`2\sum_{A\supseteq B\cup\{i,l\}}P_A`$, which makes sense even if this subset is too large to be stored. At $`j\ge1`$ both sides equal $`R^{j-1}_{B\cup\{i,l\}}`$. These are all relations needed for (9) to define a cocycle on the elementary abelian group.

It follows that $`2b^j_B(g)=(1-g)R^j_B`$. Hence the cocycle in (10) takes values in $`M`$. Replacing the geometric half changes it by a coboundary. Vanishing of the class is equivalent to the existence of a corrected half with zero cocycle, which lies in $`E(L)`$ by restriction to the absolute group over $`L`$. On the chosen generators it then satisfies (11). This proves consistency and sufficiency.

### 5.2. Necessity of some successful branch

Suppose the proposed free parity is divisible by $`2^k`$ in $`\Lambda`$. Choose $`P\in E(L)`$ with
$`2^kP-\sum P_A`$ torsion. After changing $`P`$ by a torsion point one can remove the odd part since $`2^k`$ is invertible there. By (8) the remaining difference is rational two-torsion and may be absorbed into $`P_\varnothing`$. Thus assume $`2^kP=\sum P_A`$ exactly.

For $`B\subseteq\{1,\ldots,d\}`$ write $`D_B=\prod_{i\in B}(1-\sigma_i)`$, with empty product the identity. If $`|B|\le k`$ then
```math
2^{|B|}\left(2^{k-|B|}D_B P-\sum_{A\supseteq B}P_A\right)=0.
```
By (8) the differences in parentheses all belong to $`E(F)[2]`$, with zero at the empty set. We may prescribe **simultaneously**
```math
\sum_{A\supseteq B} T_A
                  =2^{k-|B|}D_B P-\sum_{A\supseteq B}P_A
                              \qquad(|B|\le k).
```
Indeed prescribe arbitrary values, for example zero, on the larger subsets and solve in decreasing order of $`|B|`$. The subset incidence matrix is triangular with diagonal one. All $`T_A`$ are rational two-torsion, hence are allowed on every twist. After shifting by them one has
```math
R^j_B=2^{k-j-|B|}D_B P,\qquad |B|\le k-j
```
as a valid choice at every stage. These points satisfy (11), including $`i\in B`$ because $`(1-\sigma_i)^2=2(1-\sigma_i)`$. This proves necessity and independence of the outcome from the choice of representatives, character basis or twist signs.

Finally if $`n_k=\log_2\#I[2^k]`$ with $`n_0=0`$, then $`n_k-n_{k-1}`$ is the number of elementary divisors of order at least $`2^k`$. The resulting $`n_d`$ determines the regulator in (1). None of these point computations supplies an independent value of the analytic leading coefficient of a higher-rank rational constituent.

The companion script [`incidence-character-lattice-check.py`](../checks/incidence-character-lattice-check.py) tests the two-torsion image cases in §3, the fixed square-class calculation, and the simultaneous halving equations on finite models with known saturation. Such models check the algebra of the recursion and do not certify a Selmer computation on a new curve.
