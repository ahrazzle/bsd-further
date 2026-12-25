# Marked elliptic comparisons with Artin coefficients

Keep $`E/\mathbb Q`$ of equal algebraic and analytic rank $`r>0`$, with free lattice $`P`$, connected period $`\omega_E`$ and regulator $`R_E`$ as in [`marked-rigidity.md`](marked-rigidity.md). We allow both the lattice and the torus of a 1-motive to have finite, possibly nontrivial, Galois action. The real invariant and rational invariant dimensions must be distinguished.

For nonzero quantities write $`a\sim_\mathbb Q b`$ if $`a/b\in\mathbb Q^\times`$. Use absolute values on comparison determinants. When comparing absolute values of algebraic quantities with a real number we use the positive absolute value in the fixed embedding.

**Result.** Let the homological 1-motive be $`[Y\to G]`$, with $`G`$ an extension of $`E`$ by a torus with character lattice $`X`$. Let $`M`$ be its cohomological dual, as in [`marked-rigidity.md`](marked-rigidity.md). Suppose the comparison for $`M(1)`$ is square and invertible and the Euler product $`L(M,s)`$, continued as below, has a finite nonzero value at one. Then
```math
\frac{|L(M,1)|}{|c^+(M(1))|}
                 \ \sim_\mathbb Q\
             \frac{|L^{(r)}(E,1)|}{r!\,\omega_E R_E}                 \tag{1}
```
whenever $`X_\mathbb Q,Y_\mathbb Q`$ are virtual permutation representations over $`\mathbb Q`$. Here $`c^+`$ uses the determinant of the Betti-plus to de Rham comparison for the twist, with arbitrary rational bases. In particular this conclusion holds when the two actions factor through an abelian extension. With arbitrary finite actions some common positive integral power of the two sides satisfies this equivalence. Section 5 specifies the Artin comparison factors before taking powers.

There is a further structural version in §6 with lower and higher Artin–Tate pieces. It gives a filtration separating the marked elliptic part even when the auxiliary pure Tate twists have several different weights. Its assumptions concern actual filtered realizations, and it does not assert any unproved special-value comparison for an arbitrary extension of Artin–Tate objects.

## 1. Notation and the central order

Use $`X,Y`$ henceforth for the corresponding rational spaces, and fix a common finite Galois splitting field $`K`$, with group $`\Gamma`$ and fixed complex conjugation $`c`$ for one embedding. Write
```math
X=X_0\oplus X_1,\qquad X_0=X^\Gamma,\quad
                 X_1=\ker\left(\sum_{\gamma\in\Gamma}\gamma\right)
```
and similarly for $`Y`$. A superscript $`+`$ or $`-`$ refers to the eigenspace of $`c`$. Lowercase letters indicate dimensions, for example $`x_0=\dim X_0`$, $`x_1^+=\dim X_1^+`$, $`x=\dim X`$. The graded pieces of $`M`$ are
```math
Y^\vee,\qquad H^1(E),\qquad X(-1)
```
in weights zero, one and two. The plus comparison of $`M(1)`$ is square precisely when
```math
x^+=y^+ .                                \tag{2}
```
Indeed its Betti dimension is $`y^-+1+x^+`$ and the dimension after quotient by $`F^1`$ on $`M_{\rm dR}`$ is $`y+1`$. The complementary minor is evaluation of the $`1+x`$ logarithmic forms on the invariant homological space of dimension $`1+y^++x^-`$.

At a rational prime $`l`$ choose a place of $`K`$ with decomposition group $`\Gamma_l`$ and inertia $`I_l`$ in this finite group. Define the matrix of valuations
```math
C_l:Y\longrightarrow X^\vee
```
over the completion there using $`v_l(l)=1`$. It is rational and $`\Gamma_l`$-equivariant by the Poincaré local metric. As in [`marked-rigidity.md`](marked-rigidity.md) §1, these maps have finite support. Put
```math
t_l=\operatorname{rank}(C_l:Y^{\Gamma_l}
                                        \to (X^\vee)^{\Gamma_l}),
                           \qquad t=\sum_l t_l .
```
In particular the rank is taken **on decomposition-group invariants**.

With $`\Phi_l`$ geometric Frobenius and $`J_l`$ the image of $`C_l^t`$ on $`X^{I_l}`$, the full Euler product is
```math
L(M,s)=L(E,s)L(Y^\vee,s)L(X,s-1)
                       \prod_l\det(1-l^{1-s}\Phi_l\mid J_l).          \tag{3}
```
For this formula choose a coefficient prime different from $`l`$. The two extension classes adjacent to the elliptic Tate module split locally over the splitting field, by compactness of the local elliptic group and its finite-valuation Kummer comparison. More explicitly, the rational cohomology in degree one of the elliptic Tate representation over the completion is zero by the local Euler characteristic, absence of rational Tate vectors and local duality. Thus the lower elliptic extension splits and the projection of the remaining extension to the elliptic representation vanishes. These vanishings descend to the local base by restriction to the finite extension, since the coefficients have characteristic zero. What remains over the splitting field is the matrix of torus uniformizer classes, with valuations as in §2 of [`marked-rigidity.md`](marked-rigidity.md). Equivalently over the local base its class is given by $`C_l`$ times the Kummer class of $`l`$, since restriction is injective in rational cohomology and the valuations have the specified normalization.

On the cohomological dual, taking inertia invariants first over the splitting field leaves the kernel of $`C_l^t`$ in the weight-two quotient. Taking the remaining finite inertia invariants is exact. This gives (3). Since $`\Phi_l`$ acts through a finite group on $`J_l`$, the multiplicity of the eigenvalue one is precisely $`t_l`$, by exactness of taking finite-group invariants. The first coefficient of each corrective factor is a nonzero rational number times $`(\log l)^{t_l}`$.

For rational Artin representations $`V`$ write $`L^*(V,j)`$ for the first nonzero Laurent coefficient at $`j`$. The orders at 1 and 0 are $`-\dim V^\Gamma`$ and $`\dim V^+-\dim V^\Gamma`$, respectively. These assertions follow by Artin induction from the corresponding Dedekind zeta orders, using meromorphic continuation by Brauer induction. In particular (3) has order
```math
r-y_0+x_1^+ + t .
```
Consequently the hypotheses force
```math
y_0=r+x_1^+ + t,\qquad
                     x_0=r+y_1^+ + t.                               \tag{4}
```
Neither invariant dimension can be smaller than the elliptic rank.

## 2. The real matrix and its rational corner

For $`x\in X^+,\ y\in Y^+`$ take the real-normalized logarithm $`B(x,y)`$ of the pushout point in the chosen embedding. The spaces here are rational eigenspaces for the chosen $`c`$. The logarithms are the real parts of the integrals of the lifted logarithmic differentials with the compact real period subtracted, as in [`marked-rigidity.md`](marked-rigidity.md) §1 over $`\mathbb C`$. They are well defined by restriction to the torus and compactness of the complex elliptic quotient. Let $`B`$ be the matrix of this pairing. For the moment use rational Betti bases of $`X,Y`$ after splitting the torus, postponing the de Rham descent factors to §4.

The $`x^-`$ anti-invariant torus-character directions account for $`x^-`$ invariant loop periods $`2\pi i`$. Expand on those loops first, and then on the invariant compact elliptic row. What remains of the invariant comparison is precisely $`B`$, so $`B`$ is invertible. The rational-rational block on $`X_0,Y_0`$ is
```math
B_{00}=e_0^t H u_0+\sum_l C_{l,00}\log l,
                    \qquad C_{l,00}=C_l|_{X_0\times Y_0},             \tag{5}
```
where $`e_0:X_0\to P_\mathbb Q,\ u_0:Y_0\to P_\mathbb Q`$ are the rational elliptic extension and point maps. Formula (5) follows by clearing denominators and using rational divisors and rational point lifts, as in (2) of [`marked-rigidity.md`](marked-rigidity.md). Contributions from the nonrational pieces need not satisfy this formula with the rational height matrix.

Write $`h=r+t`$. We have $`\operatorname{rank} B_{00}\le h`$ since $`\operatorname{rank} C_{l,00}\le t_l`$. But appending the other $`x_1^+`$ rows and $`y_1^+`$ columns can increase the rank by at most $`x_1^++y_1^+`$. By (4) the full rank is exactly $`h+x_1^++y_1^+`$. Equality is forced throughout. In particular
```math
\operatorname{rank} C_{l,00}=t_l,\qquad
         \operatorname{rank} e_0=\operatorname{rank} u_0=r .
```
In each $`C_{l,00}`$ choose any rational factorization of rank $`t_l`$, with a surjection onto a space of dimension $`t_l`$ followed by an injection. Concatenate these maps with the point maps, as in (5) of [`marked-rigidity.md`](marked-rigidity.md). The resulting outside maps have full rank $`h`$, since their product through the block diagonal matrix with blocks $`H,(\log l) I_{t_l}`$ has this rank. Thus the two kernels of $`B_{00}`$ are rational, namely
```math
K_X=\ker e_0\cap\bigcap_l\ker C_{l,00}^t,\qquad
   K_Y=\ker u_0\cap\bigcap_l\ker C_{l,00}.
```
Their dimensions are $`y_1^+`$ and $`x_1^+`$, respectively. Moreover $`C_l K_Y=0`$ and $`C_l^t K_X=0`$ even in the full spaces. Indeed the image of $`Y^{\Gamma_l}`$ has dimension $`t_l`$, and its projection onto $`X_0^\vee`$ already has this dimension on $`Y_0`$. Hence that projection is injective on the full invariant image. Apply the same argument to the transpose.

## 3. The two remaining determinants are unit regulators

For a rational Artin space $`Z`$, consider
```math
\mathcal E_Z=\operatorname{Hom}_\Gamma
                           (Z,\mathcal O_K^\times\otimes\mathbb Q).
```
The logarithm at the chosen embedding identifies
$`\mathcal E_Z\otimes\mathbb R`$ with $`((Z_1)^+)^\vee\otimes\mathbb R`$. This is Dirichlet's unit theorem in its equivariant form. The real logarithms at all embeddings give the augmentation hyperplane on the embeddings modulo conjugation, with the usual degree weights. Equivariant maps into this hyperplane are recovered by the single embedding, by Frobenius reciprocity and deletion of the trivial summand. Define $`\mathcal R_Z`$ to be the absolute determinant in rational bases, up to $`\mathbb Q^\times`$. For dimension zero its value is one.

For $`y\in K_Y`$ the elliptic projection is torsion after clearing denominators, and one can clear that torsion too. The remaining lift is a rational point of the torus. All its character evaluations have zero valuations at the chosen places by $`C_l K_Y=0`$, and at every conjugate place since $`y`$ is invariant. Hence it defines an element of $`\mathcal E_X`$. The logarithmic column on $`X_1^+`$ is precisely its image under the preceding regulator map. The same reasoning for the dual 1-motive sends $`K_X`$ to $`\mathcal E_Y`$. Equivalently the pushout along $`x\in K_X`$ has torsion elliptic parameter, so after multiplication it is split with a point of $`\mathbb G_m`$ for each $`y`$. These scalars are units everywhere by $`C_l^t K_X=0`$, and their logarithms give the transposed block.

Choose rational complements $`X'_0,Y'_0`$ of the two kernels. In row order $`K_X,X'_0,X_1^+`$ and column order $`Y_1^+,Y'_0,K_Y`$ the real matrix is block lower triangular. The middle block has absolute determinant a rational multiple of $`R_E\prod_l(\log l)^{t_l}`$, by (5) and its full-rank factorization. The two outside blocks are square and invertible, so the maps $`K_Y\to\mathcal E_X`$ and $`K_X\to\mathcal E_Y`$ above are isomorphisms. Therefore
```math
|\det B|\sim_\mathbb Q
                   R_E\mathcal R_X\mathcal R_Y
                                     \prod_l(\log l)^{t_l}.          \tag{6}
```
In particular all the entries coupling the two nontrivial Artin pieces disappear from this determinant. They may include heights of elliptic points over $`K`$, even though the determinant is independent of them.

## 4. Descent and the complementary period

Let $`\Delta_Z`$ be the absolute value of the determinant from a rational basis of $`(Z\otimes K)^\Gamma`$ to a rational basis of $`Z`$ at the chosen embedding. It is defined up to a positive rational factor. The signed determinant transforms by the inverse determinant character, so its square is rational. In particular $`\Delta_{Z^\vee}\sim_\mathbb Q\Delta_Z`$. For a permutation space on embeddings of a field $`F`$ it is $`\sqrt{|\operatorname{disc} F|}`$ up to a rational factor, by the embedding matrix of a rational basis.

The determinant of $`F^1`$ on invariant Betti homology is, up to rational factors and absolute value,
```math
\Delta_X(2\pi)^{x^-}\omega_E|\det B|.
```
Indeed converting the invariant differential basis over $`\mathbb Q`$ to logarithms of characters at the splitting embedding accounts for $`\Delta_X`$. The remaining factors come from the small loops, compact cycle and $`B`$ of §2. The full period determinant on the three graded parts has absolute value
```math
(2\pi)^{1+x}\Delta_X\Delta_Y
```
up to rational factors. The elliptic determinant uses the Legendre relation, the boundary functions give $`\Delta_{Y^\vee}`$, and the torus gives $`(2\pi)^x\Delta_X`$. The full comparison is triangular in adapted bases.

The plus Betti space of $`M(1)`$ is the twist of the anti-invariant cohomology, the annihilator of invariant homology. The relevant de Rham quotient is by $`F^1`$. Passing to the complementary minor of the inverse full period matrix as in [`marked-period.md`](marked-period.md) §4 and multiplying by $`(2\pi)^{1+y}`$ from the twist gives
```math
|c^+(M(1))|\sim_\mathbb Q
                    \frac{(2\pi)^{y^-}}{\Delta_Y}
                                     \,\omega_E|\det B| .            \tag{7}
```
Here $`y-x+x^-=y^-`$ by (2). In particular the complementary determinant matters when the two finite actions differ.

## 5. Comparing the Artin factors

For each rational Artin space $`Z`$ put
```math
a_0(Z)=\frac{|L^*(Z,0)|}{\mathcal R_Z},\qquad
       a_1(Z)=\frac{\Delta_Z |L^*(Z^\vee,1)|}
                              {(2\pi)^{z^-}\mathcal R_Z}.
```
The definitions are up to positive rational multiples. The formulas at zero and one in the analytic class number formula show that $`a_0,a_1`$ are rational on permutation spaces. Indeed the unit regulator there is the ordinary field regulator up to rational factors, since clearing the constant coordinate and the factors of two on complex embeddings changes the rational lattice only by finite index. The discriminant and the $`2\pi`$-factors in $`a_1`$ are precisely those of that field. Direct sums multiply these classes, so rationality holds for any integral difference of permutation spaces. In the abelian case every rational simple representation is the primitive cyclotomic summand of a cyclic quotient, an integral combination of permutation representations by divisor Möbius inversion.

For a general rational finite representation, Artin induction gives a positive **multiple** expressible as an integral linear combination of permutation spaces. Thus some positive integral power of each $`a_j(Z)`$ is rational. This argument alone does not justify taking a rational root. We preserve this distinction.

Combining (3), (6) and (7) gives the precise relation up to $`\mathbb Q^\times`$
```math
\frac{|L(M,1)|}{|c^+(M(1))|}
           \ \sim_\mathbb Q\
              a_0(X)a_1(Y)\frac{|L^{(r)}(E,1)|}{r!\,\omega_E R_E}.
                                                                    \tag{8}
```
Here the nontrivial local eigenvalues in (3) give rational factors, and the logarithms from eigenvalue one cancel. This proves (1) with the qualification stated there. The argument also applies with the elliptic part replaced by a direct product of rational elliptic curves of equal individual algebraic and analytic ranks. Indeed the compact determinant and local products multiply and the point height matrix is block diagonal in the product polarization. In that case the elliptic term on the right is the product of the corresponding normalized leading terms. Adding factors of known leading quotient can only supply those factors in this calculation.

## 6. Additional higher and lower Artin–Tate weights

We specify the extension of the argument to a larger setting. Take an object $`V`$ with an increasing weight filtration in an abelian category of compatible realizations, with exact Betti and de Rham functors, strict Hodge filtration and the usual duality. Assume that the 1-motives and their rational subquotients used here are available with their usual maps. Suppose
```math
L=W_{-1}V,\qquad W_2V/L=M,\qquad D=V/W_2V ,
```
where $`M`$ is a marked object as in §1, without assuming (2) or (4) for $`M`$ alone. Suppose $`L`$ and $`D`$ have graded pieces of the form $`Z(-j)`$ with $`Z`$ rational Artin, $`j<0`$ in $`L`$ and $`j>1`$ in $`D`$. Assume the Euler factors are defined by inertia invariants, unramified off finitely many primes, and that the local characteristic polynomials on the subquotients used here have rational coefficients. For a comparison of $`L`$-values up to rational factors this last assumption matters.

Set $`a=\dim L_B^+`$, $`b=\dim D_B^-`$. Assume the comparison of $`V(1)`$ is square and invertible and $`L(V,s)`$ is finite nonzero at one. We show that there is a three-step filtration whose middle quotient is a marking with rational boundary lattices and finite valuation blocks as in §§1–3 of [`marked-rigidity.md`](marked-rigidity.md). The two outer factors involve only Artin–Tate graded pieces.

### Dimensions and finite losses

The square condition is now $`x^+-y^+=a-b`$, since $`F^1L=0`$ and $`F^1D=D_{\rm dR}`$. Let $`t'`$ count the loss of geometric Frobenius eigenvalues equal to $`l`$ in taking inertia invariants on $`V`$ compared to its graded pieces, summed over $`l`$ and with algebraic multiplicities. Each local loss is nonnegative. Indeed the invariant space maps at each step of a filtration into the invariant space on the corresponding quotient, with kernel the invariants of the preceding step. This argument applies to generalized eigenspaces. It also gives $`t'\ge t`$ by first filtering into $`L,M,D`$ and then using (3). Only weight two can supply such eigenvalues here. For the elliptic part this follows from the good-reduction eigenvalue absolute values and the standard bad Euler factors.

The lower pieces have no zeros or poles at 1, since $`1-j>1`$. For each higher $`Z(-j)`$ the order at 1 is the dimension of its anti-invariant Betti space by the Artin functional equation, or by induction from the trivial-zero orders of Dedekind zeta functions. The higher total is $`b`$. Thus
```math
y_0=r+t'+x_1^++b,\qquad
                 x_0=r+t'+y_1^++a .                                 \tag{9}
```
The comparison pairing of $`F^1 W_2V`$ with the invariant homology dual to $`V/L`$ has exactly the matrix of the middle $`M`$ with extra zero columns from $`D`$. Indeed $`F^1W_2V\simeq F^1 M`$ and the extra columns annihilate $`W_2V`$. Extending the column space to the whole comparison adds just $`a`$ columns. Invertibility therefore requires that the middle matrix have rank at least $`1+x-a`$. Its rank is at most $`1+x^-+x_1^++y_1^++\operatorname{rank}B_{00}`$, by expanding first on the torus loops and the compact elliptic period as in §2. It follows that
```math
r+t'\le\operatorname{rank}B_{00}\le r+t .
```
Thus $`t'=t`$ and every rational-corner rank is saturated again. In this case $`\dim K_X=y_1^++a`$, $`\dim K_Y=x_1^++b`$, with the same full valuation vanishing as in §2.

### The filtration

First construct a subobject $`M_-`$ of $`M`$ and a quotient $`M_+`$ with respective graded lists
```math
(Y_1^\vee,\ K_X(-1)),\qquad (K_Y^\vee,\ X_1(-1)).
```
In $`M/Y^\vee`$ the extension over $`K_X(-1)`$ by $`H^1(E)`$ splits, since $`e`$ vanishes there. Pull back the resulting copy of $`K_X(-1)`$ to $`M`$. This is an extension by $`Y^\vee`$. Its quotient by $`Y_1^\vee`$ splits over the rational $`Y_0^\vee`$ piece. Indeed the corresponding torus scalars on $`K_X\times Y_0`$ are rational with zero finite valuations at every prime, hence torsion. Take the preimage of the split copy of $`K_X(-1)`$ in this last quotient. This gives $`M_-`$.

Dually $`W_1M`$ maps to $`K_Y^\vee`$ extending restriction of $`Y^\vee`$, since $`u`$ vanishes on $`K_Y`$. Divide $`M`$ by the kernel of this map in $`W_1M`$. In the resulting extension of $`X(-1)`$ by $`K_Y^\vee`$ the rational $`X_0(-1)`$ part splits by the same argument using $`X_0\times K_Y`$. Quotient by that split copy to get $`M_+`$. The composite $`M_-\to M_+`$ is zero, since it is zero on the graded pieces and the maps are strict for weights. The intermediate quotient
```math
M_{\rm mid}=\ker(M\to M_+)/M_-
```
has boundary pieces $`(Y_0/K_Y)^\vee`$ and $`(X_0/K_X)(-1)`$, elliptic middle $`H^1(E)`$, and the induced rational point and valuation maps of §2. In fact it is the marking obtained from the rational boundary pieces by these two kernel removals. Its period is nonzero by the full-rank factorization of $`B_{00}`$, and the finite valuations have total rank $`t`$. Section 3 of [`marked-rigidity.md`](marked-rigidity.md) applies.

Now take $`V_-`$ to be the preimage of $`M_-`$ in $`W_2V`$, and take $`V_+`$ to be the quotient of $`V/L`$ by $`\ker(M\to M_+)`$. This gives
```math
0\subset V_-\subset\ker(V\to V_+)\subset V
```
with middle quotient $`M_{\rm mid}`$. Both outer factors are balanced by (9). In adapted bases the full comparison is block triangular for this filtration, hence each factor has invertible comparison. The middle factor uses up the entire loss $`t'=t`$ at the primes. Consequently no additional local loss at one is possible in either outer factor or in comparing the filtration with the whole. The orders of both outer factors at one are zero by their graded lists and (9). All the remaining local corrections evaluate to nonzero rational factors. We conclude
```math
\frac{|L(V,1)|}{|c^+(V(1))|}\ \sim_\mathbb Q\
        \frac{|L^{(r)}(E,1)|}{r!\,\omega_E R_E}
        \prod_{\varepsilon\in\{-,+\}}
            \frac{|L(V_\varepsilon,1)|}{|c^+(V_\varepsilon(1))|}.
                                                                    \tag{10}
```
This factorization makes no claim about the rationality of the last two ratios for general filtered systems.

## 7. A further conditional reduction for the outer factors

The following argument isolates the input required of a motivic category for (10). It does not assume that arbitrary mixed Hodge structures satisfy such an input.

The lower factor $`V_-`$ has the form
```math
0\longrightarrow B\longrightarrow V_-
             \longrightarrow\mathbb Q(-1)^m\longrightarrow0 ,
```
where $`B`$ has weights at most zero, $`m=\dim B_B^+`$, and the weight-zero piece is $`Y_1^\vee`$. Similarly $`V_+^\vee(-1)`$ has this form, with weight-zero piece $`X_1^\vee`$. Its plus comparison is invertible by the complementary determinant identity. In these descriptions a zero-dimensional boundary is allowed.

For each lower graded object $`Z(-j)`$, $`j\le0`$, put $`m_j=\dim(Z(-j))_B^+`$. For an extension of $`\mathbb Q(-1)`$ by this graded object take the unique $`F^1`$ lift of the standard Tate de Rham generator. Evaluate on invariant Betti homology of the lower piece using the canonical invariant lift to the extension. This lift is unique because the top Tate homology is anti-invariant. These columns are real, depend additively on the extension class by the sum and pullback description of Baer addition, and form the regulator map used here. Assume the following two inputs.

* The allowed rational extension classes have dimension at most $`m_j`$. For $`j=0`$ take just the everywhere finite-unit classes. At $`j<0`$ this is the usual type of rational dimension bound from the corresponding higher $`K`$-group. In using the bound, all projected classes and successive lifts in the chosen category must be in the indicated space.
* When $`m_j`$ independent columns occur, their determinant $`\mathcal R_j`$ in rational bases has the normalization
```math
|L(Z,1-j)|\ \sim_\mathbb Q\
              \frac{(2\pi)^{(1-j)\dim Z-m_j}}{\Delta_Z}\,
                                         |\mathcal R_j| .            \tag{11}
```
One may instead assume this up to some common positive integral power. This is the pure extension regulator input, with the displayed powers appropriate to the **untwisted** $`F^1`$ lift just specified.

For $`j=0`$ these inputs follow here from the torus unit calculation of §§3–5, with the same qualification concerning Artin induction. In particular the weight-zero projection in each of the two outer factors consists of unit classes by the vanishing of all $`C_l`$ on the appropriate kernel. For higher $`K`$-groups the statement is deliberately conditional on the specified class space and regulator comparison. No passage from arbitrary compatible realizations to algebraic $`K`$-group classes is implicit.

Here is why **no further comparison of a mixed determinant** is needed given these inputs. The $`m`$ extensions obtained by the $`m`$ basis vectors of the top Tate space are independent since their real regulator matrix is invertible. Project them to extensions by the highest graded quotient of $`B`$. The kernel lifts uniquely to extensions by the remaining lower subobject, by the exact sequence of $`\operatorname{Ext}^1`$ and absence of maps from $`\mathbb Q(-1)`$ to the removed quotient. Continue with this kernel. At each step the dimension lost is at most $`m_j`$ by the first input, while the total of the $`m_j`$ equals $`m`$. Thus equality holds at every step. Choose rational bases adapted to these kernels. By naturality of the regulator on extensions the real matrix is triangular with diagonal blocks exactly the individual regulator matrices. This also follows by pairing against the filtration on the invariant Betti dual. Its determinant is $`\prod_j\mathcal R_j`$ up to a rational factor.

To pass to the complementary determinant, the full absolute period is
```math
(2\pi)^{m+\sum_j j\dim Z_j}\prod_j\Delta_{Z_j}
```
up to rational factors, with $`Z_j(-j)`$ denoting the lower graded pieces. Twisting the inverse minor supplies $`(2\pi)^{\sum_j\dim Z_j}`$. Therefore the exponents in (11) add exactly to the exponent in the complementary comparison. This proves the desired outer comparison for $`V_-`$.

For the other factor write $`H=V_+`$, $`N=H^\vee(-1)`$. If $`D(H)`$ is the absolute determinant on $`F^1 H`$ against invariant homology, then $`|c^+(N(1))|\sim_\mathbb Q D(H)`$ by duality. The complementary identity gives
```math
\frac{|c^+(H(1))|}{|c^+(N(1))|}
                      \sim_\mathbb Q
             \frac{(2\pi)^{\dim H_B^-}}{|\det\operatorname{Per}(H)|}.
```
The corresponding ratio of absolute $`L`$-values is the same up to rational factors for virtual permutation graded spaces, or up to a common positive power in general. To check this, for a higher $`Z(-j)`$, $`j\ge1`$, the ratio of leading absolute coefficients is
```math
\frac{|L^*(Z,1-j)|}{|L^*(Z^\vee,j)|}
             \ \sim_\mathbb Q\
                \frac{(2\pi)^{\dim(Z(-j))_B^- -j\dim Z}}{\Delta_Z}.
```
For a permutation space this follows from the completed Dedekind zeta functional equation, using the simple poles of the real and complex gamma factors at the relevant negative integers. Equivalently the quotient of the completed factors contributes the displayed power of $`2\pi`$ and a discriminant power $`|\operatorname{disc}|^{j-1/2}`$, which differs from $`1/\Delta_Z`$ by a rational factor. Apply induction as in §5. The constant rational weight-zero pieces give only rational factors. Local losses at one are absent for $`H`$ by §6 and for $`N`$ by the local calculation below. This proves the comparison for $`H`$ from that for $`N`$.

For the local assertion, restrict to an extension splitting all finite actions at the prime $`l`$, using coefficients away from $`l`$. Any extension of a trivial Tate representation by a Tate twist $`\mathbb Q_p(k)`$ for $`k>1`$ splits locally. The local $`H^1`$ vanishes by the local Euler characteristic and duality since neither $`k`$ nor $`1-k`$ is zero. By successive exact sequences the same degree-one vanishing holds for a filtration of such twists. It follows that the extension in $`N`$ of the top $`\mathbb Q(-1)^m`$ by the lower part is locally split if its projection to weight zero is split. This projection has unit Kummer classes and is split locally in rational coefficients. Descent across the finite local extension is valid by restriction. All remaining lower pieces have weights at most zero and cannot lose an eigenvalue $`l`$. This supplies the needed zero loss for $`N`$.

## 8. Scope

The exact formula (8) includes nonsplit tori, nonconstant lattices and elliptic point parameters over the splitting field. It requires both the order and the period hypotheses. Formula (10) goes further for the stated larger weight filtration. Any opportunity from its outer pieces has to include information beyond the individual regulators of (11) if those regulator inputs hold. Section 9 allows additional non-Artin pure pieces under specified order assumptions. This leaves open a direct analytic comparison at a genuine higher derivative without balanced cancellation, or a new relation identifying an actual marked period with an automorphic integral. None of the factorizations proves the absolute rank-two equality.

## 9. A rank inequality with arbitrary outer pieces

The next version needs no Artin–Tate restriction on the outer pieces. It also permits several positive-rank elliptic curves, and distinguishes algebraic rank from analytic rank. Work with the exact realization and Euler-factor conventions in §6, including rationality of the local polynomials when making comparisons up to $`\mathbb Q^\times`$. Take a filtration
```math
0\ \subset L\ \subset W\ \subset V,\qquad
                    M=W/L,\quad D=V/W.
```
Suppose $`M`$ is the cohomological realization of a rational 1-motive with constant lattice $`Y`$, split torus of character space $`X`$, and abelian quotient
```math
A=\prod_{\nu=1}^{g} E_\nu
```
over $`\mathbb Q`$. Repetitions are allowed. Write $`r_P=\sum_\nu\operatorname{rank}E_\nu(\mathbb Q)`$ and $`r_A=\operatorname{ord}_{s=1} L(A,s)`$. Take $`t=\sum_l\operatorname{rank} C_l`$ for the rational marking as in §1. Assume meromorphic continuation near one of the functions used below.

Let $`i,j,o`$ be the orders at one of $`L(L,s),L(D,s),L(V,s)`$ respectively. Write $`k`$ for the nonnegative loss of eigenvalues $`l`$ at the primes $`l`$ in passing **from $`L,M,D`$** to $`V`$, as in §6. Thus it excludes $`t`$ and all internal corrections of $`L,D`$. Put
```math
a=\dim L_B^+-\dim F^1 L,\qquad
           b=\dim F^1D-\dim D_B^+ .
```
Assume the comparison of $`V(1)`$ is square. Write $`d`$ for the nullity of the matrix of $`F^1V`$ on invariant homology. This is also the nullity of the plus comparison of the twist, by the complementary minor isomorphism of kernels. Then
```math
o+d\ \ge\ r_A-r_P+i+j-b+k .                      \tag{12}
```
If $`d=o=0`$, $`r_A\ge r_P`$, $`i\ge0`$ and $`j\ge b`$, it follows that
```math
r_A=r_P,\qquad i=k=0,\qquad j=b.                       \tag{13}
```
In this case $`V`$ has a filtration as in §6 with middle quotient a split marking of $`A`$ with boundary ranks $`r_P+t`$. Its contribution to the absolute leading comparison, up to rational factors, is exactly
```math
\prod_\nu
                   \frac{|L^*(E_\nu,1)|}{\omega_{E_\nu}R_{E_\nu}} .    \tag{14}
```
Here $`L^*(E_\nu,1)`$ denotes the first nonzero Taylor coefficient. The assertion concerns the **total** ranks in (13), without an inference of equality for each individual curve. The two outer comparison factors remain, as in (10).

### Proof

Write $`x=\dim X,\ y=\dim Y`$. The product versions of (3) and (5) follow by using the product polarization on $`A`$. For example, a torus pushout with parameter $`(e_\nu)_\nu`$ is the sum of the extensions from the individual elliptic factors, and a point over $`(u_\nu)_\nu`$ can be lifted componentwise, with a remaining torus scalar. Thus the local logarithms add. The rational height matrix of $`A`$ in product bases is block diagonal and has rank $`r_P`$. The local splitting at coefficient primes away from $`l`$ also holds factor by factor. Consequently
```math
o=i+j+r_A-y+t+k,\qquad x-y=a-b .
```
The first equality uses exactness of the correction by the local quotient characteristic polynomials. The second is the comparison dimension count. In particular
```math
x-a=r_A+t+i+j-b+k-o .                        \tag{15}
```

Use evaluation maps $`F^1U_\mathbb C\to (U_B^+)_\mathbb C`$ on objects $`U`$ of the filtration. In adapted bases the map for $`V`$ has a block triangular matrix. It need not have square or invertible diagonal blocks. On $`F^1W`$ its rank is at most $`\dim L_B^+`$ plus the rank of the evaluation for $`M`$, because the projection into $`(V/L)_B^+`$ has image in $`M_B^+`$ and factors through $`F^1 M`$. The kernel on $`F^1 W`$ has dimension at most $`d`$. Thus
```math
g+x-a-d\ \le\ \operatorname{rank}\operatorname{ev}_M
                      \ \le\ g+r_P+t.                               \tag{16}
```
Indeed the $`g`$ compact elliptic periods give an invertible diagonal block of size $`g`$. After eliminating this block the remaining matrix, possibly rectangular, is $`e^t H_Au+\sum_l C_l\log l`$, of rank at most $`r_P+t`$. Substitution of (15) proves (12), hence (13) under the stated signs.

Under (13) with $`d=o=0`$, $`a,b`$ are nonnegative by injectivity on $`F^1L`$ and surjectivity onto $`D_B^+`$. Every bound in (16) is an equality. The remaining real matrix has full possible rank $`r_P+t`$, so both outside maps in the factorization through $`H_A`$ and $`(\log l)I_{t_l}`$ have full rank, as in §2. The rational kernels
```math
K_X=\ker e\cap\bigcap_l\ker C_l^t,\qquad
                 K_Y=\ker u\cap\bigcap_l\ker C_l
```
have dimensions $`a,b`$, respectively. They give a subobject $`K_X(-1)`$ and a quotient $`K_Y^\vee`$ of $`M`$ with zero composite, as in §6. In these split coefficients this is particularly direct. The relevant elliptic maps vanish rationally, and all the resulting rational torus scalars have zero finite valuations and are therefore torsion.

Take $`V_-`$ to be the preimage of $`K_X(-1)`$ in $`W`$, and $`V_+`$ the quotient of $`V/L`$ by the kernel in $`M`$ of the projection to $`K_Y^\vee`$. Then their graded lists for this filtration are $`L,K_X(-1)`$ and $`K_Y^\vee,D`$. These objects and the intermediate split marking are all balanced. Their comparison matrices are invertible by triangularity. No local losses at one have been introduced, since the split marking still has the entire loss $`t`$ of $`M`$, and $`k=0`$. More explicitly, the loss relative to the refined list $`L,K_X(-1),M_{\rm mid},K_Y^\vee,D`$ is zero, by comparing the local eigenvalue counts of the refined and original lists. Every regrouping into subquotients of that filtration has nonnegative losses summing to zero. Thus the orders of the two outer factors are $`i=0`$ and $`j-b=0`$. All local corrections in passing to the three factors evaluate to nonzero rational numbers. The split middle period calculation in §§2–5, using the product height matrix, gives (14).

### When the order hypotheses apply

For a weight filtration with a semisimple weight-zero piece, include its constant summands in the middle marking and the remaining weight-zero part in $`L`$. Dually, include all copies of $`\mathbb Q(-1)`$ in the weight-two piece in the marking and put the remaining weight-two part in $`D`$. Lower and higher weights go into $`L`$ and $`D`$, respectively. These operations use a subobject at the lower end and a quotient at the upper end. The argument applies provided the resulting middle subquotient really is a rational marking of $`A`$. This is a condition on the extensions as well as on the graded pieces.

Here is one sufficient analytic test for $`i\ge0,\ j\ge b`$. Suppose the lower graded pieces have no pole at one. Suppose each upper pure piece $`U`$ has weight at least two, and its completed $`L`$-function, with the ordinary motivic archimedean factor, is regular at one. For a real rational pure Hodge structure of weight at least two the order of the pole of the archimedean factor at one equals
```math
\dim F^1 U-\dim U_B^+ .
```
For a conjugate pair of types $`(p,q),(q,p)`$ with $`p<q`$, the factor is $`\Gamma_{\mathbb C}(s-p)`$ per pair, with a pole precisely for $`p\ge1`$. This is precisely when both directions lie in $`F^1`$, while one always contributes to $`U_B^+`$. On type $`(p,p)`$, $`p\ge1`$, the factors are $`\Gamma_{\mathbb R}(s-p+\epsilon)`$, with $`\epsilon=0,1`$ according as conjugation has sign $`(-1)^p`$ or its opposite. At one the pole occurs precisely on the negative eigenspace. This proves the count. The interior inertia losses in $`L,D`$ can only increase the indicated orders, proving the test.

This test allows non-Tate pure constituents of weights zero and two as well as more remote weights. It neither asserts regularity of arbitrary completed functions nor identifies the two remaining outer comparison factors. A curve that occurs elsewhere through another motive may still affect these factors. Within the stated hypotheses the dependence through the central marking is exactly the product (14), including when the original point and torus maps mix several positive-rank elliptic constituents.
