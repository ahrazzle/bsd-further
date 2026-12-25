# A common determinant in all tame directions

Fix an odd prime $`p`$. For an elliptic curve $`E/\mathbb Q`$ take the hypotheses of [`prime-selmer.md`](prime-selmer.md) on $`E,p`$, in particular full image on $`T_pE`$, prime-to-$`p`$ geometric component orders, good or multiplicative reduction at $`p`$ and $`p\nmid\#\widetilde E_{\rm ns}(\mathbb F_p)`$. Use only good auxiliary primes $`q\ne p`$ with $`q\equiv1\bmod p`$ and $`p\nmid h_q=\#E(\mathbb F_q)`$. Put
```math
T=E[p],\qquad S=\operatorname{Sel}_p(E/\mathbb Q),\qquad
           s=\dim_{\mathbb F_p} S.
```
Let $`\mathcal W`$ be the space of finite sums of additive Dirichlet characters at the allowed auxiliary primes, as in [`tame-augmentation.md`](tame-augmentation.md) §3. Use the Weil pairing $`e:T\times T\to\mu_p`$. All cochain groups below use continuous cochains, with $`\mu_p`$ written additively. Local cup products in the invariant formula use $`j/p\mapsto j\in\mathbb F_p`$.

We give an argument that one scalar relates **all** the leading forms of degree $`s`$ to a family of symmetric matrices. Sections 4–6 treat every positive dimension, with an extra test only in dimension two at three. The main input is the proposed integral Kato bound for the full twisted Selmer group, including the local comparisons. We also use local and global Tate duality and Chebotarev. The steps need independent review.

**Claim.** There is a linear surjection
```math
\mathcal W\longrightarrow\operatorname{Sym}^2(S^\vee),
                               \quad w\longmapsto B_w ,               \tag{1}
```
given by the obstruction to lifting a Selmer class through the first-order twist in direction $`w`$. If $`E`$ has positive rank and $`s=2`$, fix a basis of $`S`$. For $`p\ge5`$ the compatible degree-two form of the augmentation note satisfies
```math
P_2(w)=\lambda_p\det B_w                     \tag{2}
```
for one scalar independent of the conductor and the character. At $`p=3`$ it suffices in addition that $`P_2`$ have an anisotropic restriction to a plane. The scalar depends on the basis and on the normalization of the modular symbols. It is nonzero if any one value of $`P_2`$ is nonzero.

For the rank-two curve $`y^2=x(x-10)(x-17)`$ the tests of the prime-Selmer note give $`s=2`$ and a nonzero value for every prime in its table. The anisotropic plane at 3 can be taken at conductors 37 and 157 by [`tame-plane.md`](tame-plane.md). For point classes the comparison of [`tame-height.md`](tame-height.md) identifies $`B_w`$ with the ordinary finite Poincaré height in each direction, using a fixed normalization of the lifts. The determinant comparison is a finite congruence. No real equality follows simply by taking a limit over the conductors.

## 1. Deformation and local conditions

Let $`A=\mathbb F_p[\varepsilon]/\varepsilon^2`$. Set $`T_w=T\otimes A`$ with action multiplied by $`1+\varepsilon w`$, so
```math
0\longrightarrow T\xrightarrow{\varepsilon}T_w
                 \xrightarrow{\mathrm{red}}T\longrightarrow0 .
```
Write $`\bar\chi=\xi^w`$ for a primitive $`p`$-th root $`\xi`$, $`\mathcal O=\mathbb Z_p[\xi]`$, $`\pi=\xi-1`$. Then $`A=\mathcal O/\pi^2`$ via $`\varepsilon=\pi`$ even at $`p=3`$. In the notation of the prime-Selmer note our middle term is
$`T^\dagger/\pi^2`$, with $`T^\dagger=T_pE\otimes\mathcal O(\bar\chi)`$.

Write $`\mathcal F_v\subset H^1(\mathbb Q_v,T)`$ for the ordinary Kummer condition. It is self-annihilating under local duality. We use the following conditions $`\mathcal L_v(w)`$ on $`T_w`$.

* At $`v\ne p`$ outside the ramification of $`w`$, use unramified classes. At a finite such place the Kummer condition on $`T`$ is precisely unramified. Inclusion follows from divisibility on the identity component over the maximal unramified extension and the component hypothesis. Both dimensions equal $`\dim H^0(\mathbb Q_v,T)`$, by the local point structure and by computing unramified cohomology on inertia invariants. Since $`T_w|_{I_v}`$ splits, its inertia invariants surject onto those for $`T`$, hence also on unramified degree one. Two unramified lifts differ by $`\varepsilon`$ times an unramified class, since the injection splits on inertia. At infinity all positive-degree groups vanish.
* At a ramified prime $`q`$ we have $`H^i(\mathbb Q_q,T)=0`$ for $`i=0,1,2`$ by the condition on $`h_q`$, local duality and the local Euler characteristic. The same holds for $`T_w`$.
* At $`p`$ use the reductions of integral finite classes of $`T^\dagger`$. These include a lift of every ordinary Kummer class by corestriction of the Kummer class of a norm preimage over the unramified extension of degree one or $`p`$, as in the prime-Selmer note §3. One may equivalently take these lifts and add $`\varepsilon\mathcal F_p`$ when lifting a prescribed ordinary class.

Here is the last equivalence in detail. Extend $`e`$ to $`T_w`$ by $`e(u\otimes a,v\otimes b)=a\bar b\,e(u,v)`$, where the bar sends $`\varepsilon`$ to $`-\varepsilon`$. The cup products of the integral finite lifts vanish with values in $`H^2(\mathbb Q_p,\mathcal O(1))`$, by rational finite duality for the two opposite characters and torsion-freeness of this degree-two group. Thus their reductions are isotropic for the $`A`$-valued cup product. For a difference $`\varepsilon u`$ of two lifts, pairing against lifts of every member of $`\mathcal F_p`$ shows that $`u`$ annihilates $`\mathcal F_p`$, so belongs to it. Conversely $`\varepsilon\mathcal F_p`$ consists of finite lifts by multiplication by $`\varepsilon`$. The same orthogonality holds away from $`p`$, by the cohomological dimension of the residue field for the unramified classes.

In particular the local lifts can be chosen linear to first order in $`w`$. More explicitly, fixing a cocycle $`x`$ representing a Selmer class, a lift is written $`x+\varepsilon z_v`$ with $`d z_v=-w\cup x`$. Away from $`p`$ the unramified condition on a representative of this form is preserved by adding its corrections for two unramified characters, since both deformations split with the same coordinates on inertia. At any allowed auxiliary prime the degree-one groups vanish for every $`w`$. At $`p`$ the unramified character space is a line. Choose lifts for one generator and scale the correction by $`a\in\mathbb F_p^\times`$ for $`a w`$, using the automorphism $`\xi\mapsto\xi^a`$ on the integral lift. Use zero correction for the zero local character. This also proves the assertion when several global directions have dependent restrictions at $`p`$.

## 2. The global obstruction

Each $`x\in S`$ admits an unrestricted lift in $`H^1(\mathbb Q,T_w)`$. Indeed the obstruction in $`H^2(\mathbb Q,T)`$ vanishes locally by §1. We include the reason that these local tests suffice. Take a finite set $`\Sigma`$ of places containing infinity, $`p`$, the bad primes and the support of $`w`$. Write $`G_\Sigma`$ for the Galois group with ramification allowed only there. Every nonzero class in $`H^1(G_\Sigma,T)`$ restricts nontrivially to $`G_{\mathbb Q(T)}`$. The kernel embeds in $`H^1({\rm GL}_2(\mathbb F_p),T)=0`$ by the central element $`-I`$, whose difference from the identity is invertible. Thus some element fixing $`T`$ detects the class, and Chebotarev realizes it up to conjugacy at an unramified prime, using the finite extension cut out by the action and the cocycle. Its unramified local class there is nonzero since Frobenius acts trivially on $`T`$.

Enlarge $`\Sigma`$ by finitely many such detecting primes for this finite cohomology group. An everywhere locally zero class at the places of the enlarged set descends to the old group, since it is unramified at the added places, and hence vanishes. Poitou–Tate duality for $`T\simeq T^*(1)`$ now gives injective localization in degree two for the enlarged set. This proves the lift assertion.

Write a global lift as $`x+\varepsilon z`$ with $`d z=-w\cup x`$, and choose local lifts $`x+\varepsilon z_v`$ as above. One can match the constant cocycle exactly by subtracting lifted coboundaries. Define
```math
B_w(x,y)=\sum_v{\rm inv}_v\big((z-z_v)\cup_e y\big).          \tag{3}
```
Each local difference is an ordinary cocycle. The sum is finite by unramifiedness outside a finite set. Changing the global lift by an ordinary class in the $`\varepsilon`$-coordinate contributes zero by reciprocity. Local changes contribute zero by self-annihilation of $`\mathcal F_v`$. The possible ambiguity from the local connecting homomorphism on $`H^0(\mathbb Q_v,T)`$ is unramified at unramified-character places off $`p`$, and there are no local invariants at $`p`$ or at the ramified primes. A change of the representative of $`x`$ can be made simultaneously on the global and local lifts. These observations give well-definition and bilinearity. Linearity in $`w`$ follows by adding the corrections, using §1 locally and $`d z=-w\cup x`$ globally.

For symmetry take global lifts of both $`x,y`$, and sum invariants of their $`A`$-valued cup product. The sum is zero by reciprocity, and each pair of local finite lifts gives zero. Subtract these local products. The coefficient of $`\varepsilon`$ in the difference sums to $`B_w(x,y)-B_w(y,x)`$, since the second factor is conjugated and the ordinary degree-one cup product with alternating Weil coefficients is symmetric in cohomology. This proves symmetry.

Suppose $`x\ne0`$ is in the radical of $`B_w`$. By the Selmer form of Poitou–Tate exactness
```math
H^1(\mathbb Q,T)\longrightarrow\bigoplus_v H^1(\mathbb Q_v,T)/\mathcal F_v
                  \longrightarrow S^\vee ,
```
the classes of $`z-z_v`$ modulo the local conditions come from a global ordinary class. Subtract it in the $`\varepsilon`$-coordinate. This yields a global lift of $`x`$ satisfying all $`\mathcal L_v(w)`$.

If $`w\ne0`$, include $`T_w`$ in $`W^\dagger=T^\dagger\otimes_{\mathcal O}(\operatorname{Frac}\mathcal O/\mathcal O)`$ by division by $`\pi^2`$. This induces an injection on global $`H^1`$, since $`H^0(\mathbb Q,W^\dagger)=0`$ by residual irreducibility. Our lift maps into Kato's $`\mathcal S(\mathbb Q,T^\dagger)`$ by the local conditions. Its multiple by $`\pi`$ is the nonzero image of $`x`$, and this latter group already contains $`S`$ killed by $`\pi`$ by the prime-Selmer argument. Consequently, with $`m`$ the primitive conductor,
```math
\det B_w=0\quad\Longrightarrow\quad
            v_\pi\big(\tau(\bar\chi)L(E,\chi,1)/\omega\big)\ge s+1 .    \tag{4}
```
Here we use [`prime-selmer-local.md`](prime-selmer-local.md) (1) when the value is nonzero. More generally one gets $`s+\dim\ker B_w`$ by lifting a basis of the radical and counting the independent $`\pi`$-multiples.

## 3. Prescribing the matrix by one auxiliary prime

Fix a basis $`x_1,\ldots,x_s`$ of Selmer cocycles. Choose continuous cochains $`c_{ij}:G_{\mathbb Q}\to\mu_p`$ for $`i\le j`$ satisfying
```math
d c_{ij}=x_i\cup_e x_j .
```
They exist because the cup product vanishes at every completion by local self-annihilation, and $`H^2(\mathbb Q,\mu_p)`$ injects into the sum of the local Brauer groups. These finitely many cochains and the cocycles all factor through a common finite Galois quotient. Include its ramification, the bad primes and $`p`$ in a finite set $`S_0`$, enlarging it arbitrarily. For a global correction $`z`$ for $`x_i`$, the cochain $`z\cup_e x_j-w\cup c_{ij}`$ is closed by the differential identities in §§1–2. Reciprocity applied to it rewrites (3) as
```math
B_w(x_i,x_j)=\sum_v{\rm inv}_v
                    \big(w\cup c_{ij}-z_{i,v}\cup_e x_j\big).          \tag{5}
```
The local expression in parentheses is a cocycle even when its individual terms are not.

Consider a prime $`q`$ outside $`S_0`$ with a choice of arithmetic Frobenius $`\sigma`$ satisfying
```math
\sigma|_T=-I,\quad x_i(\sigma)=0\ \text{for all }i,\quad
        \sigma|_{\mathbb Q(\mu_p,\ell^{1/p}:\ell\in S_0)}=1.           \tag{6}
```
Only finite primes are used in the radical field. For $`w`$ a nonzero character at $`q`$ alone, $`w|_{\mathbb Q_\ell}=0`$ for every $`\ell\in S_0`$, since $`\ell`$ is a $`p`$-th power modulo $`q`$. Use zero corrections there. Away from these primes and $`q`$ the classes in (5) can be computed by unramified cochains and give zero. At $`q`$, each $`x_i`$ vanishes as a cocycle on the decomposition group, and the $`c_{ij}`$ restrict to unramified cocycles. Hence $`B_w`$ in the chosen basis is a common nonzero scalar times the array $`c_{ij}(\sigma)`$, in the chosen coordinates on $`\mu_p`$. Indeed local duality pairs the ramified character nontrivially with the unramified line in $`H^1(\mathbb Q_q,\mu_p)`$. The latter line is the Kummer image of units, on which the ramified character is nonzero.

Here are the details for prescribing (6) and the array.

1. Over $`k=\mathbb Q(\mu_p)`$ the image on $`T`$ is $`{\rm SL}_2(\mathbb F_p)`$. An element inducing $`-I`$ can be taken to fix the radical field over $`k`$, since that extension is abelian and $`-I`$ belongs to the commutator subgroup. For instance a matrix $`J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$ anticommutes with $`\left(\begin{smallmatrix}a&b\\b&-a\end{smallmatrix}\right)`$ when $`a^2+b^2=-1`$. Such $`a,b`$ exist by intersecting two sets of size $`(p+1)/2`$. Both matrices have determinant one and their commutator is $`-I`$.
2. On $`H=G_{\mathbb Q(T)}`$ the joint map $`(x_i):H\to T^s`$ is onto. Its image is a submodule, and a proper submodule would be killed by some nonzero equivariant map $`T^s\to T`$, since $`T^s`$ is a direct sum of simple modules. The endomorphisms of $`T`$ are scalars. Such a relation contradicts independence and the injectivity on restriction used in §2. Surjectivity persists on the subgroup fixing the radical field. Indeed the quotient of the image by this smaller image is a quotient of an abelian group on which $`-I`$ acts trivially by conjugation, as the radical field is abelian over $`k`$. On $`T^s`$ the action is minus one. These are incompatible on a nonzero quotient for odd $`p`$. We can therefore adjust the first lift by an element of $`H`$ fixing the radicals to make all $`x_i(\sigma)=0`$.
3. On $`H`$, the rule for the cochains is $`c_{ij}(uv)=c_{ij}(u)+c_{ij}(v)-e(x_i(u),x_j(v))`$. In particular
```math
c_{ij}([u,v])=-e(x_i(u),x_j(v))-e(x_j(u),x_i(v)).
```
The commutator has zero $`x_i`$ and fixes the radicals. Using the previous surjectivity and nondegeneracy of $`e`$, these arrays span all symmetric matrices. For an off-diagonal entry support the two lists on the two different indices, and for a diagonal entry use the same index and invert two. Products add the arrays. Multiplying $`\sigma`$ by such products thus prescribes the whole array while preserving (6).

Chebotarev on the finite compositum realizes this element up to conjugacy, and a choice of prime above $`q`$ gives the representative specified. This proves (1). In fact every nonzero symmetric matrix is realized by a character at a single prime, outside any prescribed finite set, by rescaling the character. The same construction gives zero using a nonzero character.

## 4. Removing the rank bound

Assume positive rank and use the clearing factor $`D`$ and the modular element of [`tame-augmentation.md`](tame-augmentation.md) §2. For any $`s\ge1`$ write
```math
P_s(w)=\frac{1}{\prod_{q\mid M}(a_q-2)}
                \left(\frac{\theta_M(w)}{\pi^s}\bmod\pi\right),
                                                        \qquad w\in\mathcal W, \tag{7}
```
where $`M`$ contains the support. Equation (3) of the augmentation note makes this well-defined, and its (2) gives compatibility. For $`s<p`$ this agrees with (4) there. On every finite subspace it is represented by a homogeneous polynomial of degree $`s`$, since each product of $`s`$ augmentation generators evaluates after division and reduction to the product of the corresponding linear forms. This assertion does not require $`s!`$ to be a unit. The polynomial representative need not be unique. By (4) above $`P_s(w)`$ vanishes whenever $`B_w`$ is singular, also at zero by positive degree.

**Polynomial lemma.** Let $`U`$ be an $`\mathbb F_p`$-space with a surjection $`B:U\to\operatorname{Sym}_s(\mathbb F_p)`$. Suppose $`P`$ on each finite subspace is represented by a polynomial of degree at most $`s`$ and $`P(u)=0`$ when $`B(u)`$ is singular. For $`p\ge5`$ one has $`P(u)=\lambda\det B(u)`$ as functions, for every $`s`$.

Choose a linear section $`L`$ of $`B`$ and vectors $`v_1,\ldots,v_s`$ in $`\mathbb F_p^s`$. For $`k\in\ker B`$ consider
```math
P\left(L\left(\sum_i t_i v_i v_i^{\mathsf T}\right)+z k\right).
```
Reduce the polynomial in $`t_i,z`$ by $`t_i^p=t_i,\ z^p=z`$. Its reduced degree is still at most $`s`$. Since it vanishes on each $`t_i=0`$, interpolation shows every monomial contains every $`t_i`$. Thus it is $`C(v_1,\ldots,v_s)t_1\cdots t_s`$, independent of $`z`$ and $`k`$. In particular one may compute $`C`$ using any fixed representative of $`P\circ L`$. It is the coefficient of $`t_1\cdots t_s`$ **before** reduction, since reduction of any exponent at least $`p`$ strictly decreases total degree. Hence $`C`$ is a polynomial symmetric in the $`s`$ columns, homogeneous of degree two in each, and is zero on linearly dependent columns over the ground field. Every symmetric matrix in odd characteristic is diagonalizable by congruence, so these evaluations cover the whole space.

If $`s=1`$ this already proves the assertion. Otherwise substitute $`v_s=\sum_{i<s}a_i v_i`$. The resulting polynomial is zero on the entire grid. Its degree in each vector coordinate is at most four, and in each $`a_i`$ at most two. For $`p\ge5`$ it is therefore identically zero. Writing $`V=(v_1,\ldots,v_s)`$, this shows divisibility by $`\det V`$ as a polynomial. Indeed over the fraction field of the first $`s-1`$ columns this is the equation of the hyperplane parametrized by the substitution. The determinant is primitive as a polynomial in the last column, since the maximal minors of the other columns have no common nonconstant factor. Any common factor is independent of the variables of each row by using the minor omitting that row. Gauss's lemma descends the divisibility. The quotient is multilinear alternating in the columns by symmetry of $`C`$ and the odd characteristic, so is a scalar times $`\det V`$. This proves the lemma, since
```math
\det\left(\sum_i t_i v_i v_i^{\mathsf T}\right)=(\det V)^2\prod_i t_i .
```

Applying the lemma to (7) proves the stronger statement
```math
\boxed{P_s(w)=\lambda_p\det B_w\quad (p\ge5,\ s\ge1)}.     \tag{8}
```
The equality is an identity of functions even in degrees $`s\ge p`$. By the exact-order formula (1) of the augmentation note, vanishing of all character evaluations in degree $`s`$ is equivalent to membership in $`J_M^{s+1}`$ at every $`M`$. Thus the function statement detects the whole class in this elementary abelian quotient. In particular if $`\lambda_p\ne0`$, (6) and (8) give infinitely many single-prime tests of exact order $`s`$.

## 5. The exceptional quadratic at three

For $`s=2,\ p=3`$ the first part of the polynomial lemma still gives independence of $`\ker B`$. Write $`B=\left(\begin{smallmatrix}a&b\\b&c\end{smallmatrix}\right)`$. The resulting homogeneous quadratic vanishes at $`(a,b,c)=(x^2,xy,y^2)`$ for all $`x,y\in\mathbb F_3`$. The quartic restriction therefore has zero coefficients of $`x^4,y^4,x^2y^2`$, and the coefficients of $`x^3y,xy^3`$ sum to zero, by evaluating at $`(1,0),(0,1),(1,1),(1,-1)`$. It follows that
```math
P_2=\lambda(ac-b^2)+\mu b(a-c).
```
If $`\mu\ne0`$, this splits into linear factors over $`\mathbb F_3`$. For $`\lambda=0`$ this is immediate. Otherwise $`\eta=\mu/\lambda`$ has square one, so
```math
P_2/\lambda=\frac{(a+c)^2}{4}
                            -\left(b-\frac{\eta(a-c)}2\right)^2 .
```
A product of two linear forms cannot be anisotropic on a plane. Thus the additional hypothesis in (2) forces $`\mu=0`$. This also explains why just checking the vanishing implication over $`\mathbb F_3`$ in rank two would leave an ambiguity.

## 6. All higher dimensions at three

In fact (8) holds without extra hypotheses at $`p=3`$ for $`s=1`$ and for **every $`s\ge3`$**. For $`s=1`$ this follows from linearity and (4). For the higher dimensions only a small finite calculation in dimension three is required.

The space of homogeneous cubics in the six independent entries of a symmetric $`3\times3`$ matrix over $`\mathbb F_3`$ that vanish on all singular matrices is one-dimensional, spanned by the determinant. For reproducibility the following is a full finite certificate by row reduction, implemented in [`tame-augmentation.py`](../checks/tame-augmentation.py). Enumerate the six entries $`a,b,c,d,e,f`$ in row order on and above the diagonal in $`\{0,1,2\}^6`$. Keep the 261 tuples satisfying
```math
adf+2bce-ae^2-dc^2-fb^2=0\bmod 3 .
```
Form a row of the 56 products of three entries with weakly increasing indices. Scan the columns from left to right modulo 3. At a nonzero entry eliminate by the stored unit pivot of that column if present, otherwise divide the row by this entry, store it and proceed to the next tuple. The pivot count is 55. In zero-based indexing with lexicographic monomial order the only nonpivot is $`(2,2,3)`$, whose monomial $`c^2d`$ occurs in the determinant. Thus the nullity is one. The same calculation for size two has 9 rows, 6 columns and rank 4, explaining the extra dimension in §5.

Now take the coefficient polynomial $`C`$ of §4, using a homogeneous representative of $`P_s\circ L`$. Fix any basis $`v_1,\ldots,v_s`$ and freeze all but three of its columns. In the three-dimensional span of the remaining columns use a general symmetric matrix $`A`$ in the chosen basis, writing the three chosen columns as an $`s\times3`$ matrix $`V_0`$. For each fixed $`A`$, reduce in the frozen variables by $`t_i^3=t_i`$ and then take the coefficient of $`\prod_{i\,\mathrm{frozen}} t_i`$ in
```math
(P_s\circ L)\left(V_0 A V_0^{\mathsf T}
                         +\sum_{i\,\mathrm{frozen}}t_i v_i v_i^{\mathsf T}\right).
```
For singular $`A`$ the displayed polynomial vanishes as a function of the frozen variables. By interpolation this reduced coefficient vanishes there. It consists of the ordinary homogeneous cubic in $`A`$ obtained by taking the coefficient before reduction, plus a linear form. Indeed a reduction lowers degree by two and there were just three extra degrees available. Replace the linear terms by the corresponding pure cubes using $`a^3=a`$ on the ground field. The resulting homogeneous cubic still vanishes on all singular matrices and hence is a multiple of the determinant by the finite calculation.

For $`A=U\,\mathrm{diag}(t_1,t_2,t_3)\,U^{\mathsf T}`$, taking the ordinary coefficient of $`t_1t_2t_3`$ kills all the added pure cubes, since the characteristic is three. Thus $`C`$ on replacing the three columns by $`V_0 U`$ equals a fixed multiple of $`(\det U)^2`$. Every invertible $`U`$ over $`\mathbb F_3`$ has determinant square one. In particular $`C`$ is unchanged by each elementary change of basis involving at most two columns, by including them in a triple. It is therefore constant on all ordered bases and zero on dependent tuples. Since $`(\det V)^2`$ has these same values up to a constant factor, the argument of §4 proves (8).

## 7. A finite calibration

Use the basis $`(1,12),(8,12)`$ of the curve of conductor 19040 and $`D=1`$. The calculation [`tame-bockstein.py`](../checks/tame-bockstein.py) checks the two fixed rational sections, specializes the torus entries by the formula in [`tame-height.md`](tame-height.md) §5 and compares the first small entries independently using rational point denominators. It then tests the equality
```math
m_q=-2h_q\det B_{w_q}\pmod p
```
against the nonzero quadratic residues $`m_q`$ in [`prime-selmer.csv`](../checks/prime-selmer.csv). All 9591 rows through the prime 99991 pass with nonzero determinant. For every verified row, (2) gives $`P_2(w)=2\det B_w`$ at **all** the allowed tame directions for that coefficient prime, subject to the cohomological argument above. No interpolation across different coefficient primes is used.
