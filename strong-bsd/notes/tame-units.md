# What an equivariant unit comparison could determine

This note separates two possible inputs to the tame leading form calculation. The distinction concerns the size of the comparison units over all characters of the same field. The arguments below are statements about group rings. They give no unconditional comparison between a complex leading term and a height.

Fix an odd prime $`p`$, put $`G_n=\mathbb F_p^n`$, $`W_n=G_n^\vee`$, $`m=p^n`$, and set
```math
K=\mathbb Q(\zeta),\quad \zeta=\zeta_p,\quad
   O=\mathbb Z[\zeta],\quad \pi=\zeta-1,\quad R_n=\mathbb Z_p[G_n].
```
Use the unique completion of $`K`$ above $`p`$ and write $`\sigma_a\zeta=\zeta^a`$. For $`U\in R_n`$ write $`u(w)`$ for the evaluation at $`g\mapsto\zeta^{w(g)}`$ and $`\alpha=u(0)`$ for the augmentation. All these values reduce to the same scalar $`k=\alpha\bmod p`$ modulo $`\pi`$. We consider units $`U`$, equivalently $`k\ne0`$, since the augmentation ideal modulo $`p`$ is nilpotent. Write $`N_n=\sum_{g\in G_n}[g]`$. A unit of $`R_n/(N_n)`$ lifts to a unit of $`R_n`$ when $`n\ge1`$. Its nontrivial character values and augmentation residue $`k`$ are independent of the lift.

For any integral family $`\Theta_n`$ of zero augmentation in the $`r`$-th power of the augmentation ideal, $`r>0`$, replacing it by $`U\Theta_n`$ multiplies its degree-$`r`$ leading form modulo $`p`$ by $`k`$. Indeed subtract the scalar augmentation before multiplying by $`\Theta_n`$. This applies also to the compatible forms obtained by dividing by the scalar Euler factors in [`tame-augmentation.md`](tame-augmentation.md). It requires no nonvanishing of the individual evaluations.

## 1. Full norms and ideals leave every residue possible

For every $`k\in\mathbb F_p^\times`$ there are units $`U_n\in R_n`$, compatible under dropping the last coordinate, with augmentation the Teichmüller lift $`t`$ of $`k`$, such that all nontrivial values are global real cyclotomic units of norm one from $`K`$ to $`\mathbb Q`$. In particular $`U_n`$ is invariant under inversion.

Take the real unit
```math
c=\frac{\zeta^k-\zeta^{-k}}{\zeta-\zeta^{-1}}.
```
It is a unit by the common prime ideal of the numerator and denominator. It reduces to $`k`$, and $`c^{p^j}\to t`$ at $`p`$. Choose $`c_i=c^{p^{j_i}}`$ congruent to $`t\bmod p^i`$ in the completed integers. Assign $`u_n(0)=t`$. For a nonzero $`w`$ with first nonzero coordinate $`w_i`$ assign
```math
u_n(w)=\sigma_{w_i}c_i.
```
These data are Galois equivariant. At stage $`i`$ compare with the embedding of $`U_{i-1}`$ using the first $`i-1`$ generators, starting with $`U_0=t`$. Only the new pure character line changes. Each change is zero modulo $`p^i`$, so inverse Fourier transformation, with denominator $`p^i`$, gives a correction in $`R_i`$. Projection preserves the preceding unit. This proves the claim. A finite subset of an ordered infinite list of generators can use projection from any initial segment containing that subset.

If $`\Theta_n\in\mathbb Z[G_n]`$ has zero augmentation, then $`U_n\Theta_n`$ again belongs to $`\mathbb Z[G_n]`$. All evaluations of this product are algebraic integers and Galois equivariant, including the zero value at the identity character. The inverse Fourier coefficients are in $`\mathbb Z[1/p]`$ and are integral at $`p`$. The same argument allows a fixed common denominator. All nontrivial principal ideals, full field norms, zero sets and inversion symmetries of $`\Theta_n`$ are preserved. Any projection law with a group-ring Euler factor is preserved because multiplication commutes with projection and the group rings are commutative.

Thus even these simultaneous data and exact projection laws do not specify a nonzero leading scalar. This construction makes no claim that the changed elements come from modular symbols. Their size is an essential issue.

## 2. Small full families force a sign

Here and below $`h`$ is absolute logarithmic Weil height. The only transcendence input in this section is Leopoldt's theorem for abelian extensions of $`\mathbb Q`$ in the form of the full column rank of the $`p`$-adic logarithm matrix of a basis of global units modulo roots of unity, using all embeddings into $`\overline{\mathbb Q}_p`$.

**Proposition.** Suppose $`n\ge1`$, $`U\in R_n^\times`$, and $`u(w)\in O^\times`$ for every $`w\ne0`$. If $`k\notin\{1,-1\}`$ then
```math
\frac{1}{m}\sum_{w\ne0} h(u(w))^2
                                  \ \ge\ C_p(m-1)                 \tag{1}
```
for a positive constant depending only on $`p`$. In particular any sequence of such comparisons for $`n\to\infty`$ with maximum height $`o(p^{n/2})`$ has $`k=\pm1`$ for all large $`n`$. No compatibility in $`n`$ is needed. The assertion holds unchanged for units modulo the trivial norm line $`(N_n)`$.

**Proof.** Let $`L=O^\times/\mu(K)`$ be the free unit lattice written additively. Choose a basis with representatives $`\epsilon_j`$, and put $`\ell(w)=[u(w)]\in L`$ for $`w\ne0`$, $`\ell(0)=0`$. For $`g\in G_n`$ consider
```math
A_g=\frac1m\sum_{w\in W_n}\ell(w)\otimes\zeta^{-w(g)}
                              \in L\otimes O[1/p].
```
Along each nonzero character line the sum of classes is the class of a rational unit by Galois equivariance. Thus $`A_0=0`$.

First the $`A_g`$ have bounded denominators independently of $`n,U`$. Indeed $`U^p\equiv k\bmod pR_n`$ by the exponent of $`G_n`$. For the Teichmüller lift $`t`$ of $`k`$,
```math
D=\frac1p\log(U^p/t)\in R_n.
```
The logarithm series on $`1+pR_n`$ has values in $`pR_n`$. Evaluation gives the ordinary $`p`$-adic unit logarithm $`\log_p u(w)`$, including $`\log_p\alpha`$ at zero. The coefficient at the group identity is
```math
D_0=\frac{\log_p\alpha}{m}\in\mathbb Z_p,
```
since the other terms sum to zero by the same norm argument. In particular there is no assumption that $`\alpha`$ itself is a global unit.

Let $`A_{g,j}`$ be the coordinates of $`A_g`$ in the chosen basis, viewed in $`K_\pi`$. Then for every $`a\in\mathbb F_p^\times`$,
```math
\sum_j(\log_p\sigma_a\epsilon_j) A_{g,j}
       =\frac1m\sum_{w\ne0}\log_p u(aw)\,\zeta^{-w(g)}
       =D_{a^{-1}g}-D_0\in\mathbb Z_p.                         \tag{2}
```
Invert a fixed full-rank minor of the logarithm matrix by the stated theorem. This shows $`A_{g,j}\in p^{-b} O_\pi`$ with $`b`$ depending only on $`p`$ and the fixed basis. Since there is only one prime above $`p`$, the original coefficients belong to $`p^{-b}O`$.

Next, reduction modulo $`\pi`$ defines
```math
\rho:L\longrightarrow\mathbb F_p^\times/\{\pm1\},
```
since the roots of unity in $`K`$ reduce to signs. Use additive notation in this target and put $`\kappa=[k]`$. For $`g\ne0`$,
```math
(\rho\otimes1)(A_g)=-\kappa\otimes m^{-1}\ne0
                          \quad\text{if }\kappa\ne0 .
```
Indeed the nonzero characters sum to $`-1`$ there. Tensoring with $`O[1/p]`$ preserves the indicated nonzero element because the target has order prime to $`p`$ and $`1`$ is part of an integral basis of $`O`$. Hence every $`A_g`$, $`g\ne0`$, is nonzero.

Give $`L`$ the Euclidean norm in the chosen basis. In the direct sum over complex embeddings $`\sigma`$ of $`K`$ the lattice $`p^{-b}L\otimes O`$ has a positive minimum squared length. Parseval gives
```math
\sum_{\sigma}\sum_{g\in G_n}\|\sigma A_g\|^2
           =\frac{[K:\mathbb Q]}m\sum_{w\ne0}\|\ell(w)\|^2.
```
The left side is bounded below by a positive constant times $`m-1`$. The real logarithmic embedding of global units modulo roots of unity has full rank, and the sum of absolute archimedean logarithms of a unit is $`2[K:\mathbb Q]`$ times its height. Thus $`\|\ell(w)\|\ll_p h(u(w))`$. This proves (1). For $`p=3`$ the excluded residues do not occur. $`\square`$

**Integral lift.** In fact $`\alpha\equiv t\bmod m\mathbb Z_p`$, since $`\log_p\alpha\in m\mathbb Z_p`$ by the calculation of $`D_0`$ and $`p`$ is odd. If $`k=\pm1`$, replacing $`\alpha`$ by that sign adds an integral $`p`$-adic multiple of $`N_n`$. The resulting element and its inverse are in $`\mathbb Z[G_n]`$ by the same Fourier integrality argument as in §1. Conversely any lift to a unit of $`\mathbb Z[G_n]`$ has augmentation a sign. Thus under the growth condition the distinction between the two rings disappears eventually for these units modulo $`(N_n)`$.

## 3. Precise implications for a comparison

Suppose $`X_n,Y_n\in\mathbb Z[G_n]`$ have zero augmentation, belong to the same positive augmentation power over $`\mathbb Z_p`$, and satisfy
```math
X_n = U_nY_n,\qquad U_n\in(R_n/(N_n))^\times.
```
The product makes sense since $`N_nY_n=0`$. Assume the following for arbitrarily large $`n`$.

* Every nontrivial evaluation of $`Y_n`$ is nonzero and its principal ideal in $`O`$ agrees with the corresponding ideal for $`X_n`$.
* The logarithms of the maximum absolute integer coefficients of both elements are $`o(p^{n/2})`$.

Then the ratios are global units. Their heights are bounded by the sum of the heights of the two evaluations, each bounded by the logarithm of $`m`$ times the maximum coefficient in absolute value. The conclusion of §2 applies. If the two leading forms on these levels are related by a single nonzero scalar for the fixed $`p`$ and the form for $`Y_n`$ is nonzero, that scalar is a sign. The same argument allows fixed common denominators and a known scalar removed before taking ratios. For the rank-two normalization in [`tame-height.md`](tame-height.md) this would reduce the ambiguity in the predicted factor $`2`$ to $`\{2,-2\}`$, given a comparison whose arithmetic side has that normalization. The sign cannot be removed by these inputs alone, since $`X_n\mapsto-X_n`$ preserves them.

The assumption on ideal equality could be replaced by explicit global units giving the comparison. If some evaluations vanish one must still control the unit heights at those characters or obtain the mean square bound of §2 another way. The vanishing issue is genuine. For $`k\ne\pm1`$ in §1, take $`Y_n`$ to be the square of $`[e_1]-1`$ and $`X_n=U_nY_n`$, where $`e_1`$ is the first basis vector. Both elements are embedded from $`G_1`$, since the ratios for $`w_1\ne0`$ depend only on $`w_1`$. They have bounded coefficients and equal evaluation ideals, yet the factor on leading forms is $`k`$. The unobserved unit values at $`w_1=0`$ carry the large heights.

Conversely, individual ideal equalities at all nonzero characters do not supply the unit of the quotient group ring. For example, already on $`G_2`$ the collection of signs that is $`-1`$ on a single nonzero character line and $`+1`$ on the others gives Galois-equivariant global units with no lift, because their residues differ. Multiplying arbitrary such data by $`m`$ before inverse Fourier transformation gives integral test elements of zero augmentation by assigning zero at the trivial character. One needs the simultaneous congruences of the group ring, beyond equality of valuations at individual characters.

These missing hypotheses are substantive. The single-character Kato bound, individual rank-zero norm comparisons and the finite polynomial argument do not establish them. Even if supplied, this argument would determine a residue up to sign at a fixed coefficient prime. A real leading term would require an additional comparison.
