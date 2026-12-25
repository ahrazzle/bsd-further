# When the first tame pairing is singular

A singular first derivative can create new cyclic factors of Sha. Here we compute their orders when the residual order of the determinant is small, and determine the full group action in two fourth-order examples. We keep separate the integral Selmer complex, the comparison with character values and the finite computations.

## 1. A lattice for a higher residual order

Use the setup and local conditions of [`tame-single.md`](tame-single.md) §§2–3. The ordinary variant there is allowed. Write $`p\ge5,\ 0\le m\le a,\ G=\langle\sigma\rangle`$ of order $`p^a`$, $`Y=\sigma-1`$, $`\omega_m=(1+Y)^{p^m}-1`$ and $`R=\mathbb Z_p[[Y]]/(\omega_a)`$. Let $`D(Y)`$ be the minimal $`d`$-by-$`d`$ presentation of the degree-two module, with $`d=r+k`$, $`r`$ the rational point rank and $`p^{e_i}`$ for $`1\le i\le k`$ the elementary divisors of the finite base group $`X_0=\mathrm{Ш}(A/\mathbb Q)[p^\infty]`$. Suppose
```math
t=\operatorname{ord}_Y(\det D\bmod p)<p^a             \tag{1}
```
in $`\mathbb F_p[Y]/Y^{p^a}`$. The order is at least $`d`$ by minimality. We make no invertibility assumption on the first derivative.

For **any** power series matrix lift let $`Q`$ be its cokernel and $`U`$ the action of $`Y`$. Then
```math
Q\simeq\mathbb Z_p^t,\qquad U^t Q\subset pQ .
```
Indeed the determinant has distinguished degree $`t`$, so $`Q`$ is finite over $`\mathbb Z_p`$. The matrix modulo $`p`$ is injective over $`\mathbb F_p[[Y]]`$, with cokernel of length $`t`$ killed by $`Y^t`$. Thus $`Q[p]=0`$ and the assertions follow. For $`t=0`$ all modules vanish, so take $`t>0`$. The Smith entries of $`U`$ are determined by $`Q/UQ=\operatorname{coker}D(0)`$. There are $`t-d`$ units, $`k`$ entries of valuations $`e_i`$ and $`r`$ zero entries.

### A short nilpotence bound

Suppose $`U^bQ\subset pQ`$ with $`1\le b<p-1`$, in particular whenever $`t-d+1<p-1`$. Indeed the nilpotent map modulo $`p`$ has $`d`$ Jordan blocks by the description of $`Q/UQ`$, so its largest block has size at most $`t-d+1`$. Then
```math
\omega_m(U)=p^m U L_m,\qquad
                  L_m\in\mathrm{GL}_{\mathbb Z_p}(Q) .             \tag{2}
```
To see this expand $`L_m=\sum_{j=1}^{p^m}p^{-m}\binom{p^m}j U^{j-1}`$. Its first term is the identity. For $`j>1`$ write $`v=v_p(j)`$. The scalar has valuation at least $`-v`$, and $`j-1>bv`$ since $`p^v-1\ge(p-1)v`$ for $`v>0`$. Thus $`U^{j-1}/p^v=U^{j-1-bv}(U^b/p)^v`$ is integral and a multiple of $`U`$ by a commuting endomorphism. The sum of the later terms is nilpotent modulo $`p`$, proving (2). In particular the same argument gives an invertible $`L_m`$ for the **norm polynomial** $`\nu_m=\omega_m/Y`$, with $`\nu_m(U)=p^m L_m`$, without any cancellation of an operator with kernel.

It follows that the degree-two module at layer $`m`$ is $`Q/p^m UQ`$, of rank $`r`$. The point rank cannot drop, so the primary Sha is finite, the rank is unchanged and the point index is prime to $`p`$ by the absence of residual torsion. Taking the torsion subgroup and duality gives
```math
\boxed{\quad X_m\simeq
             (\mathbb Z/p^m)^{t-d}\oplus
                          \bigoplus_{i=1}^k\mathbb Z/p^{m+e_i}.\quad} \tag{3}
```
In particular $`t-d`$ is even by Cassels–Tate. At $`m=0`$ the new summands vanish. If $`t<p-1`$, specialization at any nontrivial character of exact order $`p^m`$ gives determinant valuation $`t`$ for the uniformizer $`\zeta_{p^m}-1`$, since $`v_{\zeta_{p^m}-1}(p)>t`$.

### Stabilization for large $`t`$

Even without the bound on $`b`$, take $`m_0\le a`$ with $`p^{m_0}\ge t`$. Then $`V=\omega_{m_0}(U)`$ vanishes modulo $`p`$. Applying (2) with $`b=1`$ to $`V`$ gives
```math
\omega_m(U)Q=p^{m-m_0}VQ\qquad(m\ge m_0).
```
Thus the rank of the dual Selmer module is constant from $`m_0`$ on. If it equals the rational point rank there, (3) continues from that layer by increasing every nonzero Smith valuation of $`V`$ by $`m-m_0`$. This statement alone does not prove that the rank at $`m_0`$ is the rational rank.

## 2. One generator for the Galois module

Now suppose $`X_0=0`$ and $`r=d\ge1`$. Then $`D(0)=0`$, so one can write $`D=Y E_1`$. Suppose the first pairing has rank $`r-1`$. This says exactly that $`E_1`$ has rank $`r-1`$ over the residue field of $`R`$. Suppose also that the specialized dual Selmer group has rank $`r`$ at the layer $`m`$ of interest, as proved in §1 under its short bound.

Pass to $`R_m=\mathbb Z_p[[Y]]/(\omega_m)`$. The augmentation of the presented module is free of rank $`r`$, so its kernel is precisely the torsion. Multiplication by $`Y`$ in $`R_m`$ has kernel $`(\nu_m)`$. Hence that torsion module is
```math
\frac{Y R_m^r}{Y E_1 R_m^r}
        \simeq\frac{(R_m/(\nu_m))^r}{E_1(R_m/(\nu_m))^r}
        \simeq\mathbb Z_p[[Y]]/(\nu_m,\det E_1).                  \tag{4}
```
The last equality is elimination at an invertible $`(r-1)`$-minor. In particular the group is cyclic **over the group ring**. The action on $`X_m`$ is obtained from this one by duality and possibly inversion. The perfect alternating pairing identifies its dual equivariantly.

If $`\det D`$ generates the same ideal as $`\theta`$ in $`R`$, we can replace $`\det E_1`$ in (4) by $`\widetilde\theta/Y^r`$ for any power-series lift of $`\theta`$ divisible by $`Y^r`$. In a local ring nonzero generators of the same principal ideal are associates, and the zero case is immediate. A lift after multiplying by a unit is $`Y^r\det\widetilde E_1`$. The difference from any other such lift is divisible by $`\omega_a=Y\nu_a`$ and $`Y^r`$, hence by $`Y^r\nu_a`$ since $`\nu_a(0)\ne0`$. Now $`\nu_m\mid\nu_a`$. This proves the assertion even at intermediate layers.

For $`r=2,\ t=4`$, take the symmetrized lift $`\psi(S)`$ of §1 of [`tame-13790-action.md`](tame-13790-action.md), with $`S=Y^2/(1+Y)`$ and $`\psi(0)=0`$. Set
```math
f(S)=\psi(S)/S.
```
Then $`f(0)\in p\mathbb Z_p,\ f'(0)\in\mathbb Z_p^\times`$ by the order four condition. A unique root $`s\in p\mathbb Z_p`$ exists and $`f`$ is a unit times $`S-s`$ in $`\mathbb Z_p[[S]]`$. Formula (4) becomes
```math
\mathbb Z_p[[Y]]/\big(\nu_m,\,Y^2-s(1+Y)\big).
```
Modulo the monic quadratic, multiplication by $`Y`$ is nilpotent of index two modulo $`p`$. Thus (2) for the norm polynomial shows the ideal of $`\nu_m`$ is exactly that of $`p^m`$ there. Inversion preserves both $`S`$ and the norm ideal, so (4) and duality give the following action on $`X_m`$ itself, for $`m>0`$.
```math
\begin{split}
       X_m &\simeq(\mathbb Z/p^m)[Y]/(Y^2-sY-s),\\
       \sigma &\longleftrightarrow 1+Y,\qquad
       [\sigma]_{1,Y}=\begin{pmatrix}1&s\\1&1+s\end{pmatrix}.      \tag{5}
 \end{split}
```
The action modulo $`p`$ is a single nontrivial Jordan block. The entry 1 below the diagonal and (2) applied to the norm at $`m-1`$ show that $`\omega_{m-1}(Y)`$ is nonzero on this module. Thus the action has order $`p^m`$. Only $`s\bmod p^m`$ is required.

## 3. Two rank-two examples with no residual local torsion

Take $`E:y^2=x(x-10)(x-17),\ N=19040,\ p=11`$ and use the base calculations and analytic assumptions of [`tame-transfer.md`](tame-transfer.md). They give $`r=d=2`$, in particular $`X_0=0`$. The conclusions here use the comparison (12) of that note via §1 of the action note, and the identification of the first pairing in [`tame-height.md`](tame-height.md). They require independent review. In both fields take $`\sigma`$ to be the image of 2 and $`a=v_{11}(q-1)`$. For $`h_q=\#E(\mathbb F_q)`$ the data are

| $`q`$ | $`a`$ | trace | $`h_q`$ | torus entries in row order modulo 11 |
|---:|---:|---:|---:|:---|
| 7019 | 2 | −132 | 7152 | 0, 0, 0, 4 |
| 122453 | 3 | 6 | 122448 | 4, 10, 10, 3 |

These are the entries at $`(1,12),(8,12)`$ for the fixed lifts over twice the column points, evaluated by the additive character taking 2 to 1. Dividing by $`2h_q`$ gives the first pairing up to sign, so in each case it has rank one.

Use all real symbols divided by the connected period as in the action note, with $`W_j`$ the sum over the powers of 2 whose exponent is $`j\bmod 11^a`$. We have $`M_0=0`$ and $`M_1\equiv0\bmod 11^a`$ for $`M_i=\sum_j\binom ji W_j`$. Here are the next moments and the root for (5), reduced modulo $`11^a`$.

| $`q`$ | $`M_2`$ | $`M_3`$ | $`M_4`$ | $`s`$ |
|---:|---:|---:|---:|---:|
| 7019 | 99 | 66 | 76 | 99 |
| 122453 | 308 | 968 | 547 | 1111 |

In particular the first nonzero coefficient modulo 11 is the fourth, respectively 10 and 8. The symmetrized lift has the same order, by the Fricke formula, also checked on the rows. For a calculation of $`f`$ without division in the group ring, use
```math
\begin{split}
 A_0&=0,\qquad A_1=1,\qquad A_{j+1}=(2+S)A_j-A_{j-1}+2,\\
 f(S)&=\tfrac12\sum_j W_j A_j(S).
 \end{split}
```
Indeed $`A_j=(C_j-2)/S`$ as polynomials, and the mass vanishes.

The script [`tame-excess.py`](../checks/tame-excess.py) recomputes the local orders, torus entries, real symbol sums, roots, norm relations and action orders. It uses the published integral period table and the path and local routines of [`prime-selmer.py`](../checks/prime-selmer.py) and [`tame-bockstein.py`](../checks/tame-bockstein.py). The sums fold opposite residues together, multiplying by two once.

Consequently $`X_m\simeq(\mathbb Z/11^m)^2`$ with action (5), and the point rank stays two. Each primitive character orbit adds four to the 11-valuation of the central factors. The regulator contributes two, since the base points have index prime to 11 and the degree is multiplied by 11. All other local and period corrections are units as in [`tame-towers.md`](tame-towers.md). With the rational analytic rank input this gives
```math
v_{11}(\mathcal B_{F_m}/\mathcal B_{\mathbb Q})
                          =2m=v_{11}\#X_m .
```
The rational leading coefficient cancels from this comparison. Its exact value is still needed for the absolute real formula.
