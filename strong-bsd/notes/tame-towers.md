# Elementary divisors from the fields of prime degree

There is a two-variable extension of [`tame-plane.md`](tame-plane.md). The first layer can determine **all** elementary divisors, even if the group exponent in the larger field is very high. The first part of the argument is arithmetic and does not require a leading-term identity. In §5 we apply the proposed twist bounds and compare the analytic factors.

Let $`p`$ be odd, $`E/\mathbb Q`$ have rank $`r`$, and $`F/\mathbb Q`$ be abelian with
```math
G=C_{p^a}\times C_{p^b},\qquad a\ge b\ge1.
```
Assume the following.

* $`E(F)[p]=0`$. All finite geometric component orders of $`E/\mathbb Q`$ are prime to $`p`$.
* The ramified primes $`q`$ are good primes away from $`p`$ and satisfy $`p\nmid\#E(\mathbb F_q)`$.
* In every degree-$`p`$ subfield the rank remains $`r`$ and the $`p`$-primary Tate–Shafarevich group is zero.

Then the proposed formula for the group is
```math
\boxed{\displaystyle
 \mathrm{Ш}(E/F)[p^\infty]\simeq
      \bigoplus_{j=1}^b\left(\mathbb Z/p^{a+b+1-2j}\mathbb Z\right)^{
                                                r\,\varphi(p^j)} .}     \tag{1}
```
The same assertion holds for each subfield with the two exponents of its Galois group. All cyclic subfields have trivial $`p`$-primary Tate–Shafarevich group. All intermediate ranks equal $`r`$.

## 1. Control and propagation along cyclic extensions

Write $`S_K=\operatorname{Sel}_{p^\infty}(E/K)`$ and $`M_K=S_K^\vee`$ for its Pontryagin dual. For every tower of subfields $`U\subseteq V`$ inside $`F`$, restriction identifies
```math
S_U=S_V^{\operatorname{Gal}(V/U)} .                 \tag{2}
```
Indeed there is global control on $`H^1`$ by absence of $`p`$-primary torsion. In the local Kummer sequence the obstruction to descending the finite condition is in $`H^1(D,E(V_v))[p^\infty]`$ for the local group $`D`$, using the exact sequence to $`H^1(U_u,E)[p^\infty]`$. At a ramified prime the residue degree over the original prime is a power of $`p`$, so the point group over the residue field still has order prime to $`p`$, by the fixed-vector argument on $`E[p]`$. The formal group there is uniquely $`p`$-divisible, as is the whole local point group, and the obstruction is zero. At an unramified prime the component term is prime to $`p`$, and the connected integral model has vanishing first cohomology by Lang's theorem, trace on each congruence quotient and completeness, as in [`tame-height.md`](tame-height.md) §3. This applies at $`p`$ as well. Real places pose no problem.

The base $`S_{\mathbb Q}`$ is the divisible point part of corank $`r`$. Indeed it injects into the Selmer group of a degree-$`p`$ field by (2), and the point parts there and over the base map surjectively by equality of ranks. The same observation gives equality under restriction between the base and every degree-$`p`$ field. Equivalently the $`p`$-adic point index is one. Directly, if a point has a rational multiple by $`p`$, its Galois differences are zero since $`E(F)[p]=0`$.

Now let $`K`$ be cyclic with generator $`\sigma`$ of its group over $`\mathbb Q`$ and degree $`p^n`$. Put $`M=M_K`$ temporarily. The two quotients $`M/(\sigma^p-1)M`$ and $`M/(\sigma-1)M`$ agree under the natural projection, by (2) and the preceding paragraph. Thus
```math
(\sigma-1)M=(1+\sigma+\cdots+\sigma^{p-1})(\sigma-1)M .
```
The factor is in the maximal ideal of the local ring $`\mathbb Z_p[\langle\sigma\rangle]`$. Nakayama's lemma gives $`(\sigma-1)M=0`$ since $`M`$ is finitely generated over $`\mathbb Z_p`$. This proves the cyclic assertion. Each character of $`G`$ factors through a cyclic quotient, so the ranks everywhere are $`r`$. In every intermediate field the base point lattice has index prime to $`p`$ modulo torsion by the same saturation argument and absence of $`p`$-torsion.

## 2. Counting by a permutation relation

Let $`\mathcal C`$ be the collection of nontrivial cyclic subgroups of the character group $`\widehat G`$. Write $`K_C=F^{C^\perp}`$, with $`K_0=\mathbb Q`$. In the group algebra over $`\mathbb Z[1/p]`$ put $`e_C=N_{C^\perp}/|C^\perp|`$, a projector onto the characters in $`C`$. Orthogonal decomposition gives
```math
1=e_0+\sum_{C\in\mathcal C}(e_C-e_{pC}) .
```
All norms on the right annihilate $`X_F=\mathrm{Ш}(E/F)[p^\infty]`$ by §1. Clearing denominators shows that $`X_F`$ is killed by $`|G|`$, hence finite. The same idempotents give
```math
\mathbb Z[1/p][G]\ \oplus\!
        \bigoplus_{C\in\mathcal C}\mathbb Z[1/p][\operatorname{Gal}(K_{pC}/\mathbb Q)]
 \ \simeq\
 \mathbb Z[1/p]\ \oplus\!
        \bigoplus_{C\in\mathcal C}\mathbb Z[1/p][\operatorname{Gal}(K_C/\mathbb Q)]
```
by inflation of the group rings to their images. As in the plane note this gives a $`p`$-power isogeny by clearing denominators in both directions. Apply the finite isogeny formula of [`tower-real.md`](tower-real.md) §2. The periods and discriminants cancel by the character relation and minimality of the differential. Torsion and components have $`p`$-unit orders. Each degree $`d`$ contributes $`r v_p(d)`$ to the regulator valuation relative to the base since the point index is a $`p`$-unit. Each pair $`K_C,K_{pC}`$ differs by one degree step. Consequently
```math
v_p\#X_F=r\big(\#\mathcal C-a-b\big)
                       =r\sum_{j=1}^b(a+b+1-2j)\varphi(p^j).          \tag{3}
```
Indeed the number of cyclic subgroups of order $`p^j`$ is $`(p+1)p^{j-1}`$ through $`b`$ and $`p^b`$ for $`b<j\le a`$, by counting elements of exact order. Substituting these counts gives the last equality.

## 3. A presentation with one variable

Take $`M=M_F`$, and write $`x=\sigma-1`$ for the generator of the order-$`p^b`$ factor minus one, $`y=\tau-1`$ for the other generator minus one. Put $`I=(x,y)`$. By (2) and the cyclic result,
```math
IM=xM=yM=(g-1)M=X_F^\vee                              \tag{4}
```
for any $`g`$ with nonzero image in $`G/pG`$. Indeed $`G/\langle g\rangle`$ is cyclic and the quotient on $`M`$ is precisely the dual of the rational point part. This identifies the last kernel by Kummer theory. If $`r=0`$, Nakayama applied to $`M/IM=0`$ proves (1) already. Suppose $`r>0`$.

Lift a basis of $`M/xM=\mathbb Z_p^r`$ to generators over $`\Lambda=\mathbb Z_p[[x]]`$, using Nakayama and the finite group action. Since $`yM=xM`$, write the $`y`$-action on these generators as $`x A(x)`$ with $`A`$ an $`r\times r`$ matrix over $`\Lambda`$, acting on column coordinates. We claim that $`A_0=A\bmod(p,x)`$ has no eigenvalue in $`\mathbb F_p`$.

For this, first pass to the quotient $`M_1`$ belonging to the field with group $`G/pG`$. Its finite group $`X_1`$ has order $`p^{r(p-1)}`$ by (3) and is killed by $`p`$ by the sum of the $`p+1`$ line norms as in the plane note. Thus $`M_1/pM_1`$ has dimension $`rp`$ and quotient by $`x`$ of dimension $`r`$. It is free of rank $`r`$ over $`\mathbb F_p[x]/(x^p)`$. The chosen generators descend to a basis there. For any $`c\in\mathbb F_p`$, apply (4) with $`g=\tau\sigma^{-c}`$ and reduce its action on this free module modulo $`x^2`$. The image has to cover the whole $`x`$-layer, so $`A_0-cI_r`$ is invertible, as claimed.

Write
```math
g_n(Z)=\frac{(1+Z)^{p^n}-1}{Z},\qquad
       d_n=p^n-1,\qquad G_n=g_n(x),\qquad H_n=g_n(xA).
```
Here the last two expressions are scalar and matrix polynomials evaluated in $`\Lambda`$ and its matrix ring. In particular $`g_0=1`$. Sending a vector to $`x`$ times its combination of the chosen generators gives a surjection
```math
T(a,b)=\Lambda^r/(G_b\Lambda^r+H_a\Lambda^r)
                                \longrightarrow X_F^\vee .            \tag{5}
```
For $`G_b`$ use $`\sigma^{p^b}=1`$. For $`H_a`$ use $`\tau^{p^a}=1`$, which gives the relation $`x A H_a`$ on these generators, and cancel the invertible matrix $`A`$ on the right since it commutes with $`H_a`$. The next calculation proves that (5) has the order in (3), so there can be no missing relations.

## 4. Computing the elementary divisors of the presentation

Here $`A(x)`$ can be any matrix with the residue property of §3. Put
```math
\Psi_j(x)=\Phi_{p^j}(1+x),\qquad
                     G_j=G_{j-1}\Psi_j(x) .
```
The monic polynomial $`\Psi_j`$ has degree $`\varphi(p^j)`$, constant coefficient $`p`$ and all nonleading coefficients divisible by $`p`$. Each $`G_j`$ is monic distinguished of degree $`d_j`$. Work first on the free $`\mathbb Z_p`$-module $`R_b=(\Lambda/G_b)^r`$ of rank $`r d_b`$. For $`j>b`$, the matrix $`\Psi_j(xA)`$ on it is $`p`$ times an automorphism. Indeed $`x^{d_b}R_b\subset p R_b`$ and $`\varphi(p^j)\ge2d_b`$. Thus after division by $`p`$ the leading term is zero modulo $`p`$ and the remainder is the identity plus a multiple of $`x`$, which acts nilpotently modulo $`p`$. Consequently the elementary divisors for $`T(a,b)`$ come from those for $`T(b,b)`$ by adding $`a-b`$ to each exponent, counting $`r d_b`$ exponents including zero.

For the square case set
```math
D_b=\frac{H_b-A^{d_b}G_b}{p}\in M_r(\Lambda).
```
The leading powers cancel. In the reduction of this quotient modulo $`p`$, the first nonzero term has degree $`d_{b-1}`$ and invertible coefficient
```math
A_0^{d_{b-1}}-A_0^{d_b}.               \tag{6}
```
In fact for $`1\le i<p^b`$,
```math
v_p\binom{p^b}{i}=b-v_p(i),\qquad
                   \frac1p\binom{p^b}{p^{b-1}}\equiv1\bmod p .
```
Both follow by pulling out $`p^b/i`$ and using the coefficients of $`(1+X)^{p^b-1}\bmod p`$. Thus the smallest index surviving after division is $`i=p^{b-1}`$. The difference of exponents in (6) is $`(p-1)p^{b-1}`$, and the only roots of $`Z^{(p-1)p^{b-1}}-1`$ in characteristic $`p`$ are the nonzero elements of $`\mathbb F_p`$. The residue property proves invertibility, also for matrices with repeated eigenvalues.

It follows that
```math
B_b=\Lambda^r/D_b\Lambda^r
```
is free over $`\mathbb Z_p`$ of rank $`r d_{b-1}`$. Indeed the reduction of $`D_b`$ is $`x^{d_{b-1}}`$ times an invertible matrix. Hence the reduction is injective, giving no $`p`$-torsion in the quotient by lifting any relation divisible by $`p`$. The quotient modulo $`p`$ has the stated dimension. Finite generation over $`\mathbb Z_p`$ follows by lifting those generators successively, using compactness of the quotient and convergence of powers of $`p`$. For $`b=1`$ we get $`B_1=0`$.

The cokernel of $`D_b`$ on $`R_b`$ is $`B_b/G_b B_b`$. When $`b>1`$, $`\Psi_b(x)`$ acts as $`p`$ times an automorphism on $`B_b`$, by the same estimate with $`d_{b-1}`$. Moreover
```math
B_b/G_{b-1}B_b \simeq T(b-1,b-1).
```
Indeed modulo $`G_{b-1}`$ we have $`pD_b=H_{b-1}\Psi_b(xA)`$. The last factor is $`p`$ times an automorphism of $`R_{b-1}`$ and cancellation of $`p`$ is valid on this free module. This proves the isomorphism. Therefore passing from $`G_{b-1}`$ to $`G_b`$ on $`B_b`$ adds one to each of the preceding $`r d_{b-1}`$ exponents.

Finally $`H_b=pD_b`$ on $`R_b`$. In the list of exponents for $`D_b`$ on the larger lattice, pad the preceding list by $`r(d_b-d_{b-1})`$ zeros. Multiplication by $`p`$ adds one to all $`r d_b`$ entries. Beginning with $`B_1=0`$, induction gives the multiset
```math
\big\{\,2(b-j)+1\ \text{with multiplicity }r\varphi(p^j)
                                          :1\le j\le b\,\big\}
```
for $`T(b,b)`$, including finiteness at each step. The rectangular adjustment gives (1) for $`T(a,b)`$. Its order equals (3), proving that (5) is an isomorphism. Pontryagin duality preserves abstract elementary divisors.

## 5. A rank-two application, including the analytic valuation

For $`E:y^2=x(x-10)(x-17)`$, take a pair $`q,r'`$ of allowed primes in the notation of [`tame-augmentation.md`](tame-augmentation.md). Suppose the corresponding degree-two form has no nontrivial zero. Take $`F`$ to be the compositum of the two full $`p`$-power subfields of $`\mathbb Q(\mu_q)`$ and $`\mathbb Q(\mu_{r'})`$, so $`a,b`$ are the two valuations of $`q-1,r'-1`$ in decreasing order. The degree-$`p`$ hypothesis was checked in [`tame-plane.md`](tame-plane.md) §1 using the proposed integral character bound. Thus (1) applies with $`r=2`$. In particular
```math
\begin{array}{c|c|c|l}
       p&q,r'&(a,b)&\text{exponents with multiplicities}\\ \hline
       3&37,157 &(2,1)& 2\ (4)\\
       3&19,163 &(4,2)& 5\ (4),\quad 3\ (12)\\
       3&163,3079 &(4,4)& 7\ (4),\quad 5\ (12),\quad 3\ (36),\quad 1\ (108)
   \end{array}
```
The last example uses the same test, with generators 2 and 6. The traces are 4 and $`-80`$. In the order $`(1,0),(1,1),(1,2),(0,1)`$ the four primitive half sums are
```math
(8,-4,-4),\quad (848,-424,-424),\quad (160,-80,-80),\quad(40,-20,-20).
```
The unnormalized form is $`2X^2+XY+Y^2\bmod3`$. Thus in a degree-6561 field the predicted three-primary order is $`3^{304}`$ with 160 cyclic factors.

Every primitive nonconstant character of order $`p^j`$ in $`F`$ gives a Gauss-normalized value of valuation two with respect to $`\pi_j=\xi_j-1`$, where $`\xi_j`$ is a primitive $`p^j`$-th root. To see this write the character as $`\xi_j^u`$ with additive exponents modulo $`p^j`$. Its reduction as an exponent modulo $`p`$ is a nonzero direction, possibly dropping a prime of the conductor. At the primitive modulus for $`u`$, the omitted Euler factors for the reduced direction are units by (2) of the augmentation note. The mass is zero, the coefficient of $`\pi_j`$ is divisible by $`p`$ and the coefficient of $`\pi_j^2`$ is a unit. Since $`v_{\pi_j}(p)=\varphi(p^j)\ge2`$, the assertion follows.

For this particular curve all point groups again equal the rational one. The full odd images and the rational two-torsion give torsion stability as in [`tame-plane.md`](tame-plane.md) §1, and then all Galois differences of points vanish. Under the general hypotheses of §1 we only used the prime-to-$`p`$ index. In particular all regulators over a degree-$`d`$ subfield equal $`d^2`$ times the base regulator. Every group of generators of a fixed nonzero cyclic subgroup of $`\widehat G`$ contributes its cyclotomic norm of valuation two, since the residue degree at $`p`$ is one. The paired Gauss sums, discriminants, torsion and finite component corrections are all $`p`$-units. Artin factorization as in the plane note proves both rationality of the relative leading factor and
```math
v_p(\mathcal B_F/\mathcal B_{\mathbb Q})
                      =2(\#\mathcal C-a-b)=v_p\#X_F .
```
This uses the accepted base rank statement and the period comparison. The relative identity does not determine the absolute rational-field factor.

There are pairs with both exponents as large as desired for each coefficient prime in the prime-Selmer table, subject to the common determinant argument of [`tame-bockstein.md`](tame-bockstein.md). Indeed its §3 prescribes arbitrary symmetric matrices with a single prime. In that construction one may require the prime to split in $`\mathbb Q(\mu_{p^n})`$ by adjoining this abelian extension of $`\mathbb Q(\mu_p)`$ to the radical field. The commutator lift, the restriction of the joint cocycles and the commutator adjustments still work verbatim. For a nonsquare $`d`$ prescribe the two matrices
```math
\begin{pmatrix}1&0\\0&d\end{pmatrix},\qquad
            \begin{pmatrix}0&1\\1&0\end{pmatrix}.
```
Their determinant polynomial $`dX^2-Y^2`$ is anisotropic. Since the scalar is nonzero at the chosen prime, so is the leading form on every nonzero vector of the plane. Taking subfields now gives the comparison in every rectangular size. Different prime pairs may be used for different sizes.

The script [`tame-towers.py`](../checks/tame-towers.py) checks the last pair of half sums, the cyclic subgroup counts and small Smith calculations for the presentation (5). The Smith checks test the algebra with sample matrices, independently of the proof for a general $`A(x)`$.
