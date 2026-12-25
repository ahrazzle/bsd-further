# Distribution of the first tame pairing on the whole Selmer group

The one-prime construction of [`tame-bockstein.md`](tame-bockstein.md) §3 gives more information if we count Frobenius elements **before** normalizing the Selmer cocycles. We give relative densities, including when Frobenius at the auxiliary prime is nonscalar or the old primes do not split.

## 1. Statement

Let $`A/\mathbb Q`$ be an elliptic curve, $`p\ge5,\ V=A[p]`$, with residual image $`\mathrm{GL}_2(\mathbb F_p)`$. Assume good reduction at $`p`$ with $`p\nmid\#A(\mathbb F_p)`$ and geometric component orders prime to $`p`$. Fix a basis of
```math
S=\operatorname{Sel}_p(A/\mathbb Q),\qquad
                 d=\dim_{\mathbb F_p} S .
```
Fix $`a\ge1`$, and a finite set of primes $`S_0`$ including $`p`$ and all bad primes. Consider good primes $`q\notin S_0`$ satisfying
```math
q\equiv1\bmod p^a,\qquad p\nmid\#A(\mathbb F_q).       \tag{1}
```
If the reduction at $`p`$ is not ordinary require also that $`p`$ split in the degree-$`p^a`$ subfield of $`\mathbb Q(\mu_q)`$.

We may impose any further nonempty Frobenius restriction compatible with these conditions in the field
```math
D_0(V),\qquad D_0=\mathbb Q\big(\mu_{p^{a+1}},
                         \{l^{1/p^a}:l\in S_0\}\big),
```
taking a union of conjugacy classes. In particular we may impose $`v_p(q-1)=a`$, any conjugacy class on $`V`$ of determinant one without eigenvalue one, and complete splitting of the old primes in the degree-$`p^a`$ field, simultaneously.

Count **pairs** $`(q,w)`$, taking all $`p-1`$ nonzero additive Dirichlet characters modulo $`q`$ with values in $`\mathbb F_p`$. Then each symmetric $`d`$-by-$`d`$ matrix over $`\mathbb F_p`$ has relative natural density
```math
p^{-d(d+1)/2}                         \tag{2}
```
as the first-order connecting pairing $`B_w`$ on $`S`$ in the fixed basis. Thus the same probability applies to any union of matrices after summing (2) over the union. For a condition invariant under multiplication by a common nonzero scalar, one can count primes alone. There is no choice of basis depending on the prime, nor any assumption that the classes in $`S`$ come from rational points.

We use the pairing of §§1–2 of the Bockstein note. In brief, deform $`V`$ by $`1+\varepsilon w`$ with $`\varepsilon^2=0`$, and pair the obstruction to lifting a class with a second Selmer class by Poitou–Tate. Use the Kummer condition at $`p`$ in the split case and the ordinary condition otherwise, the unramified condition at every other finite place except $`q`$, and the zero condition at $`q`$. The full local complex at $`q`$ is acyclic by (1), local duality and the Euler characteristic. In the ordinary case the unramified quotient at $`p`$ has no residual invariants, giving the Kummer condition and its ordinary lifts as in [`tame-transfer.md`](tame-transfer.md) §2. In the split case use the undeformed finite condition in both coordinates. These local conditions give the symmetric obstruction by the cup product calculation in the Bockstein note. Only its cohomological construction is used here. In particular no analytic divisibility or assumption of finite Sha enters (2).

## 2. Local contributions

Fix cocycles $`x_i`$ for the basis. Choose $`\mu_p`$-valued cochains $`k_{ij}`$ for $`i\le j`$ satisfying $`d k_{ij}=-x_i\cup_e x_j`$, with $`e`$ the Weil pairing in additive notation. This is possible by local Kummer isotropy and the Brauer local-to-global injection. Extend by
```math
k_{ji}(h)=k_{ij}(h)-e(x_i(h),x_j(h)).
```
Indeed the differential of the last pairing is $`-x_i\cup_e x_j+x_j\cup_e x_i`$. Enlarge $`S_0`$ to $`S_1`$ containing the ramification of all the cocycles and cochains. Let $`D`$ be defined by the formula for $`D_0`$ with $`S_1`$ in place of $`S_0`$. Take a finite Galois quotient recording $`D(V)`$ and all the cochains and cocycles.

For $`q`$ outside $`S_1`$, select a prime in that quotient above $`q`$, giving arithmetic Frobenius $`g`$. For now suppose $`x(g)=0`$ for $`x=(x_1,\ldots,x_d)`$. Fix $`\zeta`$ generating $`\mu_p`$. Normalize a character $`w_g`$ by
```math
b^{(q-1)/p}\equiv\zeta^{w_g(b)}\pmod{\mathfrak q}
                          \quad(b\in\mathbb F_q^\times)
```
at the selected prime. The notation refers to this choice at $`q`$. At each $`l\in S_1`$ this is an unramified character with value at Frobenius given by
```math
\zeta^{w_g(l)}=g(l^{1/p})/l^{1/p}.
```
These values are determined by $`g|_D`$.

With $`\mu_p`$ in the coordinate $`\zeta`$, there is a fixed nonzero scalar $`c`$ and a matrix $`C(g|_D)`$ such that
```math
B_{w_g}=C(g|_D)+c\,k(g).                 \tag{3}
```
To verify this, use (5) of the Bockstein note, where $`c_{ij}=-k_{ij}`$. At the old places the terms depend only on the local $`w_g`$, since the cocycles, the cochains and choices of local lifts for each local character are fixed. Elsewhere off $`q`$ they are unramified and contribute zero. At $`q`$ the $`x_i`$ vanish on the entire decomposition group. Thus the $`k_{ij}`$ are unramified homomorphisms there, and only their pairing with $`w_g`$ remains. The unramified Kummer class with value $`\zeta`$ at Frobenius is represented by a unit $`u`$ with $`\bar u^{(q-1)/p}=\bar\zeta`$. Local reciprocity on units acts on $`\mu_q`$ by the inverse residue in the arithmetic Frobenius convention. Consequently the local invariant on that class is $`1`$ up to a fixed sign, independent of $`q`$. This proves (3). Interchanging the obstruction and dual variable has no effect by symmetry. For arbitrary normalization the whole right hand side scales together.

## 3. Counting in the Galois quotient

The special linear group over $`\mathbb F_p`$ is perfect. Thus after adjoining roots of unity and then the radicals in $`D`$ the image on $`V`$ is still the full special linear group. Indeed each extension from the preceding field is abelian and the determinant is already trivial over $`\mathbb Q(\mu_p)`$. To check the simultaneous conditions of §1, over $`K=\mathbb Q(\mu_{p^a})`$ the radical extension by the $`p^a`$-th roots of the positive primes has complex conjugation acting by inversion on its Galois group. On $`\mathbb Q(\mu_{p^{a+1}})/K`$ it acts trivially. The intersection is $`K`$, since the groups have odd order. We can therefore fix all radicals and $`K`$, act nontrivially at the next cyclotomic layer, and still prescribe any allowed action on $`V`$.

Let $`H`$ be the subgroup in our finite quotient fixing $`D(V)`$. The joint homomorphism $`x:H\to V^d`$ is surjective. On the group fixing only $`V`$ this follows by the central scalar $`-I`$ and inflation–restriction. Indeed restriction is injective on $`H^1`$ since the central scalar kills the cohomology of the residual image with these coefficients. Any proper image of the joint homomorphism in the sum of simple modules would impose a scalar relation on the classes, since the commuting endomorphisms are scalars. On restricting further to $`H`$, the quotient of the two images is acted on by negation by a lift of $`-I`$ fixing $`D`$. The lift also acts trivially since this quotient comes from a subgroup of the Galois group of $`D`$. This proves surjectivity.

Work in a fixed coset modulo $`H`$ satisfying (1), with prescribed action $`M`$ on $`V`$. For $`h\in H`$ and $`g`$ in the coset,
```math
x(hgh^{-1})=x(g)+(1-M)x(h).
```
By (1) the second summand can be any vector. Thus conjugation by a single suitable $`h`$ bijects a given fiber of $`x`$ with its zero fiber. It preserves the chosen $`\zeta`$ and hence the normalization in §2. In particular we can count on the zero fiber.

For $`h,h'\in H`$ the cochain equation gives
```math
\begin{split}
 k_{ij}(hh')&=k_{ij}(h)+k_{ij}(h')+e(x_i(h),x_j(h')),\\
 k_{ij}([h,h'])&=e(v_i,u_j)-e(u_i,v_j),\qquad v=x(h),\quad u=x(h').
 \end{split}                                                       \tag{4}
```
These commutators lie in $`H\cap\ker x`$, where $`k`$ is additive. Their images span every symmetric matrix. For an off-diagonal entry take $`v,u`$ supported at the two corresponding indices with values pairing to a generator. For a diagonal entry use the same index twice, obtaining twice a generator. Left multiplication by these commutators on the zero fiber translates $`k(g)`$ by those matrices. Since $`k(g)`$ is symmetric there, its distribution is uniform. The fixed shift and nonzero multiplier in (3) preserve uniformity.

Finally the histogram of $`B_w`$ over all $`p-1`$ normalizations at a prime is a class function. Indeed every choice of place provides the same set of characters, and (3) after conjugating to the zero fiber computes the histogram from the finite quotient alone. Chebotarev counts conjugacy classes with weights proportional to their sizes. Thus uniform counting of elements, followed by uniform scalar multiplication, gives exactly (2). The finitely many primes added to $`S_1`$ have no effect.

## 4. The two-dimensional count

Write $`B=\left(\begin{smallmatrix}b&c\\c&d'\end{smallmatrix}\right)`$. For fixed nonzero $`\delta=-\det B`$, count solutions of $`bd'=c^2-\delta`$. There are $`p-1`$ pairs for each $`c`$ with nonzero right hand side and $`2p-1`$ for each zero. The numbers of matrices for the two square classes are therefore
```math
\begin{array}{c|c}
 -\det B\text{ nonzero square}&p(p^2-1)/2\\
 -\det B\text{ nonsquare}&p(p-1)^2/2 .
 \end{array}
```
There are $`p^2-1`$ of rank one and one zero matrix. In particular the probability of invertibility is $`1-1/p`$. Conditional on invertibility, the two displayed cases have probabilities $`(p+1)/(2p)`$ and $`(p-1)/(2p)`$. Each type is unchanged when $`w`$ is rescaled. The interpretation in terms of actions on Sha is given in [`tame-single.md`](tame-single.md). For finite checks of (4), the counts and the lattice calculations see [`tame-symmetric.py`](../checks/tame-symmetric.py).
