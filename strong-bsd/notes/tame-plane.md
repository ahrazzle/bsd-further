# New Sha in a compositum with no growth in the cyclic subfields

Let
```math
E:y^2=x(x-10)(x-17),\quad N=19040.
```
For distinct primes $`q,r\equiv1\bmod p`$, with $`p`$ odd and $`qr`$ prime to $`Np`$, take $`F`$ to be the compositum of the degree-$`p`$ subfields of the two prime cyclotomic fields. Its group $`G`$ is a plane over $`\mathbb F_p`$. We give an argument for
```math
\boxed{\begin{aligned}
 E(F)&=E(\mathbb Q),\\
 \mathrm{Ш}(E/L)[p^\infty]&=0 &&(\mathbb Q\subseteq L\subsetneq F),\\
 \mathrm{Ш}(E/F)[p^\infty]&\simeq(\mathbb Z/p)^{2(p-1)}
 \end{aligned}}                                                       \tag{1}
```
in five examples. The last is an abstract group isomorphism. As a module for any order-$`p`$ subgroup the last group has two Jordan blocks of length $`p-1`$. We use the proposed twisted Selmer bound and the finite isogeny argument. No finiteness assumption on the whole Sha group is needed for (1).

The table uses generators $`g\bmod q,\ f\bmod r`$, the **unnormalized** binary quadratic of §1 and the full relative leading factor $`\mathcal B_F/\mathcal B_{\mathbb Q}`$ of §3.

| $`p`$ | $`q,g`$ | $`r,f`$ | $`(A,B,D)`$ | Relative factor |
|---:|---:|---:|---:|---:|
|3|37, 2|157, 5|1, 0, 1|1296|
|3|19, 2|163, 2|1, 2, 2|4941729|
|5|11, 2|41, 6|4, 2, 2|2005304375390625|
|5|41, 6|71, 7|4, 3, 1|53205453935297265625|
|7|29, 2|43, 3|1, 6, 4|329987600197911369878605982519858012224|

For the first row, the [cubic descent](tame-cubic.md) treats the other primes as well. The [sextic calculation](tame-cubic-four.md) accounts for the full factor 16 at two.

## 1. Exact binary forms

Let $`w_q(g)=w_r(f)=1`$ define additive characters on the two unit groups. In the normalization of [`tame-augmentation.md`](tame-augmentation.md) with $`D=1`$ there, set
```math
C_{ij}=\frac12\sum_{\substack{a\bmod qr,\ (a,qr)=1\\
                      w_q(a)=i,\ w_r(a)=j}} k_{qr}(a).
```
This is integral by evenness. Use the polynomial
```math
AX^2+BXY+DY^2=\sum_{i,j} C_{ij}(iX+jY)^2\bmod p.             \tag{2}
```
Here $`D`$ denotes just the last coefficient. All $`h_q,h_r`$ are $`p`$-units. The discriminants $`B^2-4AD`$ are nonsquares. Hence every nonzero direction has exact character valuation two by the augmentation note §3. On an axis the missing Euler factor is a unit, so this also holds at the primitive conductor. For example at $`p=3,\ q=37,\ r=157`$ the half sums are
```math
C=\begin{pmatrix}
                             11&5&7\\-20&-20&-6\\5&11&7
                               \end{pmatrix}.
```
The companion [`tame-plane.py`](../checks/tame-plane.py) checks the two Hecke projections over the integers, the low coefficients and the exact products. It also checks the mixed coefficient at the extra pair 19, 37 used in the augmentation note. That additional pair is degenerate and is excluded from (1).

Each of the $`p+1`$ degree-$`p`$ fields $`L`$ therefore has $`E(L)=E(\mathbb Q)`$ and trivial $`p`$-primary Sha by §4 of that note. Every nontrivial complex character of $`G`$ factors through one such field, so $`E(F)\otimes\mathbb Q=E(\mathbb Q)\otimes\mathbb Q`$. All odd torsion is excluded by full image and the commutator argument, and no new two-power torsion appears in an odd-degree field since the two-torsion is rational. Each difference of Galois conjugates of a point is now rational torsion. There is no nonzero homomorphism from $`G`$ to this two-group, proving the first equality of (1).

## 2. Finite isogeny and the module

Put $`X=\mathrm{Ш}(E/F)[p^\infty]`$. For every line $`H`$ of $`G`$ the group norm $`N_H=\sum_{h\in H} h`$ on $`X`$ factors through $`\mathrm{Ш}(E/F^H)[p^\infty]=0`$. The same holds for $`N_G`$. Summing over the lines gives $`p+N_G`$, so $`pX=0`$. This proves finiteness since $`\mathrm{Ш}(E/F)[p]`$ is a quotient of a finite Selmer group.

The relation of permutation representations is
```math
\bigoplus_{[L:\mathbb Q]=p}\mathbb Q[G/\operatorname{Gal}(F/L)]
                     \simeq \mathbb Q[G]\oplus\mathbb Q^p .
```
It holds over $`\mathbb Z[1/p]`$ as well. Each summand splits by the projector onto constants. The rest identifies by inflation with the image of $`N_H/p-N_G/p^2`$ on the regular module. These are orthogonal idempotents summing to $`1-N_G/p^2`$. Clearing powers of $`p`$ in the isomorphism and its inverse gives a $`p`$-power isogeny
```math
\prod_L\operatorname{Res}_{L/\mathbb Q} E_L
                   \longrightarrow \operatorname{Res}_{F/\mathbb Q} E_F
                                            \times E^p .
```

Use the finite isogeny formula detailed in [`tower-real.md`](tower-real.md) §2 with coefficient prime $`p`$. All required primary groups have just been shown finite. The real periods including the discriminants cancel across the relation. Indeed all fields are totally real, the minimal differential remains minimal at good primes and under unramified extensions at bad primes, dimensions match, and the product of the discriminants of the $`L`$ is the discriminant of $`F`$ by the character partition. Torsion groups agree and all components have order a power of two. With the relative height each regulator of a degree-$`d`$ field is $`d^2`$ times the base regulator. Taking $`p`$-valuations in the isogeny formula thus gives
```math
v_p\#X=2(p+1)-4=2(p-1).
```
Together with annihilation by $`p`$ this proves (1).

For the assertion about the action write $`S_K=\operatorname{Sel}_{p^\infty}(E/K)`$. Restriction identifies $`S_L=S_F^H`$ for $`L=F^H`$. Indeed global inflation–restriction is an isomorphism onto invariants by absence of $`p`$-torsion. Away from $`p`$ the local condition on divisible coefficients is zero. At a prime above $`q,r`$ the local $`p`$-primary torsion is zero even after residue extension of $`p`$-power degree, by the fixed-vector property for $`p`$-groups. At unramified places away from $`p`$ the possible obstruction lies in $`H^1(H_v,E(F_v))[p^\infty]`$ for the local decomposition group $`H_v`$. This follows by mapping the Kummer sequence to $`H^1(L_v,E)`$. This group of obstructions is zero by the norm and difference calculation for the connected integral model in [`tame-height.md`](tame-height.md) §3 and the prime-to-$`p`$ components. The same calculation works at $`p`$, which is unramified, by applying the Kummer sequence there as well.

Let $`T_F=S_F^\vee/p S_F^\vee`$, with Pontryagin duals. Its dimension is $`2+\dim X=2p`$ since the point part is divisible of corank two. Its $`H`$-coinvariants have dimension two by the preceding identification. It is therefore free of rank two over $`\mathbb F_p[H]`$, by Nakayama and dimensions. The quotient onto the dual point part modulo $`p`$ is the two-dimensional trivial quotient. Its kernel is $`X^\vee`$ since the integral dual point part is torsion-free. Thus $`X^\vee`$ consists of two augmentation ideals for $`H`$, as asserted. The Jordan block sizes are unchanged by duality.

## 3. The relative leading factor

For a field $`K`$ in the plane write $`\mathcal B_K`$ for the leading coefficient divided by period, regulator and finite component product and multiplied by the square of the torsion order. Use all finite Euler factors and the period including the inverse square root of the absolute discriminant. For one line in the character space choose a generator $`w`$, let $`m`$ be its primitive conductor and form
```math
c_i=\frac12\sum_{w(a)=i} k_m(a),\qquad
       D_w=\prod_{j=1}^{p-1}\sum_{i=0}^{p-1}c_i\xi^{ij},\qquad
       b_w=\sum_{\ell\in\{2,5,7,17\}}(p/f_\ell-1).
```
Here the sum uses unit residues, $`\xi`$ is a primitive $`p`$-th root and $`f_\ell`$ is the order of $`w(\ell)`$. The determinant of multiplication by $`\sum_i c_i X^i`$ modulo $`1+X+\cdots+X^{p-1}`$ gives $`D_w`$ integrally.

By inverse-character pairing of Gauss sums and $`\Omega_{\mathbb Q}=2\omega`$, exactly as in [`prime-selmer-exact.md`](prime-selmer-exact.md) §1,
```math
\frac{\mathcal B_L}{\mathcal B_{\mathbb Q}}
                           =\frac{D_w}{p^2 2^{b_w}} .
```
The local degree at each bad prime counts the copies of the rational order-two component group. By the same character partition used in §2 the leading factors and periods multiply across the permutation relation. The local component products do too, since the number of primes over any given rational prime is the dimension of decomposition-group invariants in a permutation module. The only discrepancy is the regulator. Thus
```math
\frac{\mathcal B_F}{\mathcal B_{\mathbb Q}}
                   =p^{2p-2}\prod_{\text{lines }[w]}
                               \frac{D_w}{p^2 2^{b_w}} .              \tag{3}
```
Every line factor is a $`p`$-unit since $`v_{\xi-1}(2\sum c_i\xi^i)=2`$ and the residue degree is one. The valuation of the relative factor agrees with (1). The four line factors at 37, 157 are $`1,16,1,1`$ in the order $`(1,0),(1,1),(1,2),(0,1)`$.

For any other prime $`\ell\ne p`$, restriction identifies the $`\ell`$-primary Sha of each subfield with the corresponding invariants over $`F`$, by restriction and corestriction. The idempotents of §2 now apply integrally over $`\mathbb Z_\ell`$. Hence all new $`\ell`$-primary groups are the direct sum of the new groups from the lines. This reduces the other primes in (3) to separate cyclic questions. The calculations do not fix $`\mathcal B_{\mathbb Q}`$.
