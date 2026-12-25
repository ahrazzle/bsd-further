# Computing the cyclotomic connecting map on the formal group

Work at $`p=11`$ with
```math
E:\quad y^2=X^3-73X+72,\qquad
  P=(-8,12),\quad Q=(-1,12).
```
We use the compact Selmer complex, ordinary local condition, and bases of [`tame-weierstrass.md`](tame-weierstrass.md) and [`tame-border.md`](tame-border.md). This note gives a proposed proof of the height comparison in [`tame-ordinary.md`](tame-ordinary.md) §6. We keep the duality and base change inputs there. The calculation uses good ordinary reduction with $`a_p=-4`$, the unit-root Frobenius calculation of [`tame-sigma.md`](tame-sigma.md), and the ordinary Poincaré biextension. In particular it requires no formula for an analytic leading term.

To avoid confusing the abscissa $`X`$ with a power series variable, call the latter $`Z`$, with $`1+Z=[\langle2\rangle^{-1}]`$. Let $`D(Z)`$ denote the minimal two-term **differential**, in the point basis and Poitou–Tate dual basis at the augmentation. Let $`\mathcal H`$ be the matrix of [`tame-sigma.md`](tame-sigma.md) (1). We obtain
```math
D(0)=0,\qquad D'(0)=\pm\mathcal H,\qquad
             [Z^2]\det D(Z)=\det\mathcal H .                        \tag{1}
```
The undetermined sign permits the two common connecting-map conventions. All the entries use the same sign. The occurrence of the full abscissa height and the division by $`\log_p 2`$ are important here.

## 1. A splitting over the double formal neighborhood

Write $`\mathcal L`$ for $`\mathcal O(O)`$ rigidified at $`O`$, and
```math
\mathcal P=m^*\mathcal L\otimes
        \operatorname{pr}_1^*\mathcal L^{-1}\otimes
        \operatorname{pr}_2^*\mathcal L^{-1}
```
for the biextension line bundle. Here $`m`$ is addition. A section of the biextension means a nonvanishing vector in the corresponding fiber. We use the usual symmetric cube isomorphisms of rigidified line bundles, in particular
$`[2]^*\mathcal L\simeq\mathcal L^4`$ and
$`\Delta^*\mathcal P\simeq\mathcal L^2`$, where $`\Delta`$ is the diagonal.

There is a unique integral section $`e(A,B)`$ on $`\widehat E\times\widehat E`$ over $`\mathbb Z_p`$ which is multiplicative in both variables for the biextension laws and rigidified on the two axes. We give the argument, including the integrality assertion.

Use the uniformizer $`t`$ with $`X=t^{-2}`$, $`y=-t^{-3}(1+O(t^4))`$. Take $`R=W(\overline{\mathbb F}_p)[[u]]`$, with the universal formal point $`A`$ of parameter $`u`$. The extension $`G_A`$ of $`E_R`$ by $`\mathbb G_m`$ given by the first variable has formal completion an extension of $`\widehat E_R`$ by $`\widehat{\mathbb G}_m`$. Its special fiber at $`p=u=0`$ is the split product. The formal group of an ordinary elliptic curve in characteristic $`p`$ has height one and its $`p`$-power torsion has étale Cartier dual. Thus the kernels of $`[p^j]`$ of the completed extension are finite flat with étale Cartier dual, and their sequence is the extension of the two corresponding finite flat kernels. More explicitly one can first take $`G_A[p^j]`$ and $`E_R[p^j]`$, then take their open and closed factors at the identity of the special fiber. These factors are finite flat by henselian lifting of idempotents. They agree with the formal kernels. Exactness can be checked on the closed fiber and lifted by flatness, or by using the faithfully flat multiplication maps in the formal groups. Étaleness of the finite flat dual follows from its closed fiber.

Since $`R`$ is strictly henselian, these duals are constant, and every homomorphism between the special-fiber duals lifts uniquely. Lift the canonical splitting at $`A=O`$ on each torsion kernel. The lifts are compatible in $`j`$ by uniqueness and give a splitting of formal groups. Indeed on local Artin test rings with nilpotent maximal ideal and residue characteristic $`p`$, all formal points are killed by some power of $`p`$, by the filtration by powers of that ideal. The maps therefore give a natural transformation on these rings. Equivalently one obtains the power series by evaluating on the universal truncated parameters.

The same uniqueness over $`W(\overline{\mathbb F}_p)[[u,v]]`$ shows compatibility with addition of parameters in the first argument. Both splittings of the sum extension reduce to the canonical one at the closed point. Exchanging the variables now gives the same splitting, and invariance under Witt Frobenius gives coefficients over $`\mathbb Z_p`$. This proves the claim. In particular for $`A\in\widehat E(\mathbb Z_p)`$ the second-variable splitting induces a Galois-equivariant section
```math
\widehat E[p^j]\longrightarrow G_A[p^j]             \tag{2}
```
for every $`j`$.

## 2. Which sigma function occurs

Let $`s`$ be the rational section of $`\mathcal L`$ of divisor $`(O)`$ normalized to have leading coefficient one in $`t`$ at the origin. Under the diagonal identification define $`\sigma(t)`$ by
```math
\sigma(t(A))^2=\frac{s(A)^2}{e(A,A)},\qquad
                           \sigma(t)=t+O(t^2).                       \tag{3}
```
The quotient divided by $`t^2`$ is an integral unit series with constant one, so the indicated square root exists over $`\mathbb Z_p`$. It is odd by inversion in both variables and the symmetric rigidification. In formulas with group arguments we suppress $`t`$.

We have
```math
\frac{\sigma(A+B)\sigma(A-B)}
             {\sigma(A)^2\sigma(B)^2}=X(B)-X(A).                     \tag{4}
```
Indeed in the cube isomorphism
$`\mathcal L_{A+B}\mathcal L_{A-B}\simeq \mathcal L_A^2\mathcal L_B^2`$
the ratio of the corresponding $`s`$-sections is $`X(B)-X(A)`$. They have the same divisor and the same leading $`t(B)^{-2}`$ term at $`B=O`$. On squaring this identity insert (3). The $`e`$-terms cancel because
$`e(A+B,A+B)e(A-B,A-B)=e(A,A)^2e(B,B)^2`$
in the induced identification. The two identifications agree by rigidification. Comparing the same leading term fixes the square-root sign in (4).

In the additive parameter $`z=\int\omega`$, $`\omega=dX/(2y)`$, write
$`\sigma=z+c z^3+\cdots`$. Then $`X=z^{-2}+O(z^2)`$, since the equation is short. In (4), expand in the additive parameter of $`B`$ at zero after multiplying by $`\sigma(B)^2`$. The quadratic coefficient gives
```math
-d\!\left(\frac{d\log\sigma}{\omega}\right)
                        =(X-2c)\omega .                             \tag{5}
```
Thus the differential on the right has a primitive whose Laurent coefficients in $`t`$ are bounded in $`\mathbb Q_p`$, since $`\sigma/t`$ and $`\omega/dt`$ are integral unit series.

## 3. Bounded primitives characterize the slope

We check directly that $`-2c=s_2`$, where $`(X+s_2)\omega`$ spans the unit-root line of [`tame-sigma.md`](tame-sigma.md). We use boundedness of coefficients throughout, without imposing convergence on the boundary of the open unit disk.

First $`\omega`$ has no primitive with bounded coefficients. In characteristic $`p`$,
```math
\frac{\omega}{dt}=(1-73t^4+72t^6)^{-1/2}
          \equiv\prod_{j\ge0}(1-73t^{4p^j}+72t^{6p^j})^{(p-1)/2}.
```
The coefficient of $`t^{p^k-1}`$ is the $`k`$-th power of the coefficient of $`t^{10}`$ in the first factor. Indeed the only even exponent in $`[0,30]`$ congruent to $`10\bmod11`$ is 10, and induction applies after removing that digit. This coefficient is $`20(-73)72\equiv7\bmod11`$. Its contribution to the primitive has valuation $`-k`$.

Next $`\nu=(X+s_2)\omega`$ does have a primitive with bounded coefficients. Use the explicit Frobenius lift $`F`$ of [`tame-sigma.md`](tame-sigma.md) §1. At infinity it sends $`t`$ to $`t^p`$, since it sends $`X`$ to $`X^p`$ and preserves the indicated branch of $`y`$. We have
```math
F^*\nu-\alpha\nu=dH
```
with $`H`$ a Laurent series at infinity of bounded coefficients and finite principal part. Here is the point about that last assertion. The reduction used for (2) of the sigma note, applied term by term, gives primitives which are sums of $`V_l(X)/y^{2l-1}`$, $`\deg V_l<3`$, and a polynomial times $`y`$. The same principal-part calculation there bounds the coefficient loss for the primitives themselves by $`1+\lfloor\log_p(2j+1)\rfloor`$ on the $`j`$-th term, before including the factor $`p\Delta^j`$. The fractions have at worst a simple pole at infinity. The polynomial terms have pole order at most
```math
2\deg U-6r-1\le p-4j,\qquad
       2r+1=p(2j+1),
```
using $`\deg U\le 2p-1+(3p-2)j`$ for the numerators in that calculation. The expansions of $`t^3 y`$ and its inverse are integral. Consequently the series of primitives converges coefficientwise with valuations bounded below uniformly in the exponent, and the pole order is at most $`p`$. The two residual cohomology coefficients are precisely those of $`\alpha\nu`$.

Take the formal primitive $`J`$ of $`\nu`$ with constant zero. The residue is zero. Then
```math
J(t^p)-\alpha J(t)=H(t)+\text{constant}.
```
At a nonzero exponent $`h`$ the coefficient of $`J(t^p)`$ is zero if $`p\nmid h`$, and otherwise it is the coefficient of index $`h/p`$ in $`J(t)`$. Since $`\alpha`$ is a unit, iteration shows that the same coefficient bound for $`H`$ works for $`J`$. Subtracting (5) from $`\nu`$ would give a multiple of $`\omega`$ with bounded primitive. Thus the multiple is zero. The initial term and oddness then identify (3) with precisely the sigma function used for the height formula there.

## 4. The local connecting invariant

Fix $`m_0=p^a`$, $`a\ge1`$. Specialize the cyclotomic character by $`Z\mapsto\varepsilon`$, $`\varepsilon^2=0`$, over $`\mathbb Z/m_0`$. Denote the resulting character by $`1+\varepsilon w`$. On the $`p`$-adic units local reciprocity gives
```math
w(\operatorname{rec}_p u)=
                    \pm\frac{\log_p u}{\log_p2}\pmod{m_0}.            \tag{6}
```
In fact principal units are measured relative to $`\langle2\rangle^{-1}`$, and reciprocity on units uses the inverse for arithmetic Frobenius. Only a simultaneous sign enters below. For every finite place away from $`p`$ the character is unramified.

Take $`A,B`$ in the lattice generated by $`16P,16Q`$. These points reduce to the origin at $`p`$ and belong to the identity components at all finite places, by the reduction checks of [`tame-sigma.md`](tame-sigma.md). Take a rational vector $`W`$ of $`\mathcal P_{A,B}`$ of order zero at every finite prime, unique up to sign as in [`rational.md`](rational.md) §2. At $`p`$ write
```math
W=u\,e(A,B).
```
Then $`u\in\mathbb Z_p^\times`$. We claim the connecting pairing between $`A`$ and $`B`$, modulo $`m_0`$, equals $`\pm w(\operatorname{rec}_p u)`$.

For clarity, use the simultaneous-lift computation of [`tame-border.md`](tame-border.md) §3, with $`b=1`$, $`V=E[m_0]`$, $`H=G_A[m_0]`$. Take the global Kummer cocycle of $`W`$ in $`H`$ and an unrestricted global deformation of its projection to $`V`$. The existence proof there applies once local deformations exist. The sum of the projected local discrepancies against the Kummer class of $`A`$ is the connecting pairing. By (6) and the subsequent fiber-product calculation of that note it is, up to the common sign, the sum of the invariants for the local pairs in
```math
0\longrightarrow\varepsilon\mu_{m_0}\longrightarrow H_w
                 \longrightarrow H\times_V V_w\longrightarrow0.     \tag{7}
```
Here subscripts $`w`$ denote the deformation by $`1+\varepsilon w`$. This calculation does not require the local character at $`p`$ to be unramified. That restriction in the tame calculation was used to produce a particular local pair. At all places away from $`p`$ the normalized vector has invariant zero by the unramified norm argument there. The real contribution vanishes at odd $`p`$.

At $`p`$ take formal divisions of $`B`$, so its Kummer class is represented on the ordinary line $`V^+=\widehat E[m_0]`$. It lifts through $`V^+_w`$ since $`H^2(\mathbb Q_p,V^+)=0`$. Indeed the Tate dual is the ordinary étale quotient with unit root $`\alpha\not\equiv1\bmod p`$, and has no invariants. There are also no invariants in $`V`$, by nonanomalous good reduction and the nontrivial residual cyclotomic action on the formal line. These statements ensure the ordinary local deformation is allowed and no choice of matching zero-cochain affects the calculation.

The splitting (2), twisted by the same character, sends the ordinary lift into $`H_w`$. Its reduction in $`H`$ represents the Kummer class of $`e(A,B)`$, since the splitting carries a formal $`m_0`$-division to a division of this vector. Thus the pair using $`e(A,B)`$ has connecting invariant zero in (7). Replacing it by $`W`$ adds the torus Kummer class of $`u`$. Its boundary is $`w\cup\kappa_{m_0}(u)`$ by direct differentiation of the twisted action. Local reciprocity gives (6), as claimed. Passing through all $`a`$ identifies the entry in $`\mathbb Z_p`$.

## 5. Recovering the full height

The pairing just computed is symmetric. Indeed interchange of $`A,B`$ respects $`e`$, and it carries normalized rational vectors to normalized rational vectors, with at most a sign killed by (6). The choices of the two biextension laws also show bilinearity. This lets us compute using only diagonal vectors.

For nonzero $`V=16U`$ in the lattice write $`X(V)=u_0/d`$ in lowest terms with $`d>0`$. Under the diagonal isomorphism a normalized vector is
```math
W=s(V)^2/d .
```
To verify the normalization, work on the connected Néron model at each finite prime. Use the invariant differential to rigidify $`\mathcal O(O)`$ and to normalize $`s`$. The differential is minimal, so the divisor of the section is just the origin with no vertical term. All the rigidified cube and diagonal identities here are integral on the connected model. Indeed a possible vertical divisor on a product of these smooth models is a multiple of the irreducible special fiber, and evaluation at the origins forces that multiple to be zero. The order of $`s(V)`$ is the intersection of $`V`$ with $`O`$, equal to half the valuation of $`d`$ by the local parameter at the origin. This also treats the bad primes, since $`V`$ belongs to the identity component.

At $`p`$, (3) therefore gives $`W/e(V,V)=\sigma(t(V))^2/d`$. Using (6) and dividing by $`16^2`$, a unit at 11, the diagonal connecting value at $`U`$ is
```math
\pm\frac{\log_p d-2\log_p\sigma(t(16U))}
                         {16^2\log_p2}.
```
The argument of the combined logarithm is a unit, so the scalar branch zero on $`p`$ used for the separate terms does not affect the answer. This is exactly the height in [`tame-sigma.md`](tame-sigma.md) (3) divided by $`\log_p2`$, up to the common sign. Polarizing on $`P,Q,P+Q`$ gives every entry. Since the specialization has zero differential and the first-order differential is its connecting map, this proves (1) with the stated inputs.

This supplies the height step in the proposed identification of the tame and cyclotomic units. The finite precision of the analytic coefficient and the remaining distinction between a cyclotomic and an archimedean leading term are unchanged.

## 6. An independent calculation using two coefficients

There is a way to check the slope required in §5 without the affine Frobenius calculation or the boundedness proof for its eigenvector. Set
```math
f(z)=1-73z^2+72z^3,\qquad
     C(z)=f(z)^{-1/2}=\sum_{i\ge0} C_i z^i,\qquad
        K_j=(p^j-1)/2 .
```
Since the left primitive in (5) is **integral** in $`t`$, its derivative at the exponent $`p^j-1`$ has coefficient divisible by $`p^j`$. On the right that coefficient is $`C_{K_j+1}-2c C_{K_j}`$. Since $`C_{K_j}\equiv 7^j\bmod p`$ by §3, this gives the unique residue
```math
-2c\equiv -C_{K_j+1}/C_{K_j}\pmod{p^j}.            \tag{8}
```
At $`j=17`$ we find
```math
\begin{aligned}
   K_j&=252723514249646885,\qquad p^j=505447028499293771,\\
     (C_{K_j},C_{K_j+1})&\equiv(395759242724986949,214082193919036296),\\
             -2c&\equiv272626343409054346\pmod {p^j}.
 \end{aligned}
```
These are exactly the slope digits used in [`tame-sigma.md`](tame-sigma.md). In particular the formal splitting gives the same finite height by (5) and (8) alone.

Here are details of the extraction in [`tame-splitting.py`](../checks/tame-splitting.py). All digits of $`K_j`$ in base $`p`$ equal $`r=(p-1)/2`$. Apply the operator
$`\Lambda_r\sum_i a_i z^i=\sum_i a_{pi+r}z^i`$
successively to $`C(z)`$ and $`z^{-1}C(z)`$, taking constant coefficients after $`j`$ steps. Represent expressions by finite sums of $`g(z) f(z)^{-k-1/2}`$, where $`g`$ is a Laurent polynomial and $`k\ge0`$. For such a term take
$`h=\max(0,\lceil(k-r)/p\rceil)`$ and $`B=f(z)^p-f(z^p)`$.
Modulo $`p^n`$ the new expression is
```math
\sum_{l=0}^{n-1}\binom{-h-1/2}{l}
         \Lambda_r\!\left(g f^{r+ph-k} B^l\right)
                  f(z)^{-h-l-1/2}.
```
Indeed expand $`(f(z)^p)^{-h-1/2}`$ around $`f(z^p)`$, and use
$`\Lambda_r(A(z)D(z^p))=(\Lambda_r A)D(z)`$.
The binomial coefficients are $`p`$-integral and $`B`$ is divisible by $`p`$. The script uses $`n=17`$ for all the steps. It checks the residues of (8) at successive precisions against each other. Through $`j=4`$ it also generates the exact rational coefficients directly from $`2f C'+f'C=0`$ and compares both extracted coefficients modulo $`p^{17}`$.
