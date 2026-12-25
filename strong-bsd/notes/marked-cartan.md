# A finite-group calculation for the nonsplit Cartan orders

This note concerns a local alternative at $`h=p^k`$, $`p=2,5,17`$, $`k`$ odd, in the original [`marked-height-tail.md`](marked-height-tail.md). The telescoping formula in [`marked-telescope.md`](marked-telescope.md) avoids these levels entirely. The following finite permutation identity independently gives their local representation multiplicities, including at 2.

## 1. An identity of permutation characters

Let $`F/\mathbb Q_p`$ be unramified quadratic and let its ring of integers $`\mathcal O_F`$ act on itself by multiplication in an integral basis. Put $`G=\operatorname{GL}_2(\mathbb Z_p)`$. For $`d\ge1`$ define
```math
H_d=\mathcal O_F^\times(1+p^d M_2(\mathbb Z_p)),\qquad
      B_{i,j}=\{g\in G:g_{12}\in p^i\mathbb Z_p,\
                                  g_{21}\in p^j\mathbb Z_p\}
                                  \quad(i,j\ge0),
```
and put $`H_0=G`$. For an open subgroup $`U\subset G`$, let $`[U]`$ denote the complex permutation character of $`G`$ on $`G/U`$. Then
```math
\boxed{\displaystyle
       [H_d]-[H_{d-1}]
           =[B_{d,d}]-2[B_{d-1,d}]+[B_{d-1,d-1}]
                                      \qquad(d\ge1).}               \tag{1}
```
All characters in this equality factor through $`\operatorname{GL}_2(\mathbb Z/p^d)`$.

For $`d\ge1`$ the degrees of the three types are
```math
[G:H_d]=p^{2d-1}(p-1),\qquad
       [G:B_{d,d}]=p^{2d-1}(p+1),\qquad
       [G:B_{d-1,d}]=p^{2d-2}(p+1).
```
The first follows by division by $`(p^2-1)p^{2d-2}`$. The second counts ordered pairs of distinct residual lines with lifts to length $`d`$, where a line of length $`j`$ means a rank-one direct summand modulo $`p^j`$. The third counts a first line of length $`d`$ and a transverse second line of length $`d-1`$. At $`d=1`$ there is just the first line in this last count.

At a matrix scalar modulo $`p^d`$ the character values are these degrees, with the two level-zero degrees equal to one. They satisfy (1). Otherwise write $`g=zI+p^r T`$ with $`0\le r<d`$ and $`T`$ nonscalar modulo $`p`$. For $`r=0`$ one can take $`z=0`$. The three possible types of $`\bar T`$ are split with distinct eigenvalues, irreducible quadratic, or a single Jordan block. Denote the corresponding indicators of the first two cases by $`s,u`$, and let $`b`$ be the number of stable lines of $`\bar T`$. Thus $`b=2,0,1`$ respectively, so $`b=1+s-u`$.

For $`j>r`$ the values at $`g`$ are
```math
[H_j](g)=2p^{2r}u,\qquad
                 [B_{j,j}](g)=2p^{2r}s .                            \tag{2}
```
For the first, testing conjugacy into the order modulo $`p^j`$ amounts to testing $`T`$ modulo $`p^{j-r}`$. The multiplication order is a saturated submodule, as can also be seen by evaluating its matrices on the basis vector 1. A nonscalar residue matrix in that order must have irreducible characteristic polynomial. In that case $`T`$ generates an unramified quadratic order modulo $`p^{j-r}`$, conjugate to the chosen one. Indeed any primitive vector and its image under $`T`$ form a basis, and the quadratic algebra is finite étale with the given residue field. The two conjugates in the chosen multiplication order correspond to its two algebra automorphisms. Each gives one coset since the centralizer consists precisely of the multiplication units. Lifting the cosets to level $`j`$ gives the factor $`p^{2r}`$.

For the split character, two transverse stable lines require distinct residual eigenvalues, and each residual eigenline lifts uniquely through length $`j-r`$ by the two simple roots of the characteristic polynomial. The final $`r`$ steps for each line are unrestricted because of the factor $`p^r`$. The same argument shows $`[B_{d-1,d}](g)=2p^{2r}s`$ when $`r<d-1`$. Thus both sides of (1) vanish in that case.

If $`r=d-1`$, the shortened second line is unrestricted and the first line only needs to be stable modulo $`p`$. Hence $`[B_{d-1,d}](g)=p^{2r}b`$. Both level-$`d-1`$ characters have their full degrees, whose sum is $`2p^{2r}`$ for every $`r\ge0`$, including $`r=0`$. Substitution of (2) reduces (1) to $`u=s-b+1`$. This proves the identity.

## 2. The local invariant dimension

Let $`\pi`$ be an irreducible smooth admissible generic representation of $`\operatorname{GL}_2(\mathbb Q_p)`$ with trivial central character, and $`e\ge0`$ its conductor exponent. The only input here in addition to (1) is the standard local newvector dimension formula, in the trivial-central-character case,
```math
\dim\pi^{K_0(p^a)}=\max(0,a-e+1).
```
One may use the local newform theorem of W. Casselman, *On some results of Atkin and Lehner*, Math. Ann. **201** (1973).

The subgroup $`B_{i,j}`$ is the conjugate of $`K_0(p^{i+j})`$ by $`\operatorname{diag}(p^i,1)`$. Pair (1) with $`\pi`$ on principal congruence invariants of level $`d`$, a finite-dimensional representation of the finite quotient. Frobenius reciprocity gives
```math
\dim\pi^{H_d}-\dim\pi^{H_{d-1}}
        =\max(0,2d-e+1)-2\max(0,2d-e)+\max(0,2d-e-1)
        =\mathbf1_{e=2d}.
```
Since $`\dim\pi^G=\mathbf1_{e=0}`$, it follows that
```math
\boxed{\displaystyle
                \dim\pi^{H_d}=\mathbf1_{\,e\le2d,\ e\ {\rm even}}.}  \tag{3}
```
This includes residue characteristic two. The proof does not require a nonvanishing theorem for a toric test vector.

For an integral comparison in depth $`d\ge2`$, including the regulator consequence on a common cover, see [`marked-cartan-integral.md`](marked-cartan-integral.md).

## 3. Consequences and limits in the exceptional families

Let $`p`$ be inert in $`K=\mathbb Q(\sqrt{-3})`$ with odd exponent $`r`$ in $`N=19040`$, and take $`h=p^k`$ with $`k`$ odd. Put $`d=(r+k)/2`$ and $`M=N/p^r`$. The quaternion algebra at the prime $`p`$ with parameter $`Nh=Mp^{2d}`$ is split. On $`F=K_p`$ one can realize its generator as $`p^d`$ times a unit times conjugation, by the surjectivity of the unramified norm on units. The integral order of the two summands then has unit group $`H_d`$. Indeed the integral endomorphism ring of $`\mathcal O_F`$ is the sum of the multiplication ring and its product with conjugation. Reduction modulo $`p`$ already gives the full endomorphism algebra by independence of the two residual field automorphisms. The local order is therefore $`\mathcal O_F+p^d M_2(\mathbb Z_p)`$. This also proves the claim when $`p=2`$.

Under the quaternionic transfer and level-invariant identification in [`marked-core.md`](marked-core.md), (3) excludes $`f`$ and its twist by the quadratic character of $`K`$ from these Jacobians on the diagonal split quotient. Both have exponent $`r`$ at $`p`$. There is also a toric rank consequence at this level. Assume the monodromy decomposition with level multiplicities of [`marked-core.md`](marked-core.md), now at this split local group. For trivial central character the representations with nonzero monodromy are $`{\rm St}\otimes \xi`$, $`\xi^2=1`$, with conductor exponent one if $`\xi`$ is unramified and $`2a(\xi)`$ if it is ramified, by the special-representation conductor formula. Thus (3) counts only the ramified quadratic twists with $`a(\xi)\le d`$. Every quadratic character on the units is trivial on $`1+p\mathbb Z_p`$ for odd $`p`$ and on $`1+8\mathbb Z_2`$ at 2, since these groups consist of squares. Hence the toric rank is constant from depth one for odd $`p`$ and from depth three for $`p=2`$, keeping the other levels fixed. The same local calculation uses only the central character on $`\mathbb Z_p^\times`$, so for an unramified central character one may first twist by an unramified character with the requisite square.

These equalities of toric ranks do not guarantee that two CM supports are in different complementary components off the core of a low-level skeleton. In particular they do not by themselves imply a local formula for the full Néron symbol. The telescopes of [`marked-telescope.md`](marked-telescope.md) address the contribution of these prime powers in the real coefficient by a separate analytic calculation.
