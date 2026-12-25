# A relative point index throughout finite ordinary and tame quotients

Assume the hypotheses and conventions of the conductor 1088 [ordinary witness](ordinary-witness.md), including the marked strict/full comparison over a fixed tame group ring in §7, and use the integral local calculation in [`projective-1088.md`](projective-1088.md) §1. Write $`p=5`$, $`a=a_5=-4`$. The fixed tame conductor is $`s`$ and its group $`B`$ is as in the ordinary witness, split at both primes over 5. The pure ordinary direction is $`\Gamma`$.

Let $`G`$ be any finite quotient of $`\Gamma\times B`$, $`L/K`$ the corresponding field and $`H`$ the image of $`\Gamma`$ in $`G`$. Put
```math
d=|H|=5^n,\qquad k=|G/H|,\qquad D=|G|=kd .
```
No direct product splitting of $`G`$ is assumed. Put $`G_j=G/H^{5^j}`$ and let $`L_j`$ be the corresponding subfield, $`0\le j\le n`$. In particular $`L_0`$ is the horizontal field, with 5 split completely. Use the following hypothesis.
```math
b^0_{w,B}(\chi)\ne0\quad\text{for every }1\ne\chi\in\widehat G . \tag{1}
```
This holds for all the finite quotients in the order-five conductor 11 example of the ordinary witness, including the exceptional field. It is an additional condition for general fixed tame groups.

Let $`Y\in E(L_0)`$ be the CM trace from conductor $`s`$, and $`Z_j\in E(L_j)`$ the corresponding trace from conductor $`5^{j+1}s`$. Work modulo torsion, using compatible choices for the CM points. Write $`M(F)=E(F)/\mathrm{torsion}`$ and
```math
C=M(K)+\mathbb Z[G]Y+\sum_{j=1}^n\mathbb Z[G]Z_j
                                            \subset M(L).
```
Then $`M(L)`$ has rank $`D+2`$, the 5-primary Sha group is finite and
```math
\boxed{\displaystyle
[M(L):C]_5=D\,\sqrt{\#\mathrm{Ш}(E/L)[5^\infty]}.}                  \tag{2}
```
Here $`[M:C]_5`$ denotes the largest power of five in the index. If only the final conductor $`5^{n+1}s`$ is used, the answer is
```math
[M(L):M(K)+\mathbb Z[G]Z_n]_5=
          5^{\min(n,2)(k-1)}D\,\sqrt{\#\mathrm{Ш}(E/L)[5^\infty]}.       \tag{3}
```
Thus the defect of localization, which need not vanish for a noncyclic field, cancels in the relative index. The hypotheses concern the ordinary witness and its comparison, without an assumption of strong BSD at $`L`$ or $`K`$.

## 1. The strict determinant and its finite quotient

Write $`R=\mathbb Z_5[G]`$, $`I=\ker(R\to\mathbb Z_5)`$ and $`N=\sum_{g\in G}g`$. Let $`\ell`$ be the entry of the strict-at-$`w`$, full-at-$`\bar w`$ minimal differential projected to $`R`$, so the differential is $`\ell J_*`$ with $`J_*`$ the standard alternating matrix of size two. The entry vanishes at the trivial character and is associated to the single series by the ordinary witness. Define
```math
S=\sum_{\chi\ne1}v_5(\ell(\chi)).
```
Sum over individual geometric characters, so $`v_5(5)=1`$ suffices without residue-degree factors. By (1) the sum is finite. Multiplication by $`\ell`$ on $`R/(N)`$ has determinant of valuation $`S`$, since the characteristic-zero components are exactly those characters. The image of $`I`$ in $`R/(N)`$ has index $`D`$, and $`\ell R\subset I`$ injects there. Consequently $`R/(\ell)`$ has free rank one and torsion order $`5^S/D`$. The compact strict group in degree two has two copies of this quotient. The discrete strict/full group therefore has corank two and finite quotient of order $`5^{2S}/D^2`$ by conjugate duality.

Let $`U`$ be the compact point group at all places over $`w`$, and $`V=M(L)\otimes\mathbb Z_5`$, $`V_K=M(K)\otimes\mathbb Z_5`$. There is no local 5-torsion since the completions have 5-power degree and there is none at the base. The compact local module has rank $`D`$. In characteristic zero its logarithm space is regular by the normal basis theorem and induction. The same holds at $`\bar w`$. In §2 below the CM orbit of $`Z_n`$ has a nonzero logarithmic projection in every nontrivial component. The base has rank three and its localization is onto the invariant local line by the point $`P`$ of the ordinary witness. Hence the global rank is at least $`D+2`$ and localization covers $`U`$ rationally. The usual discrete Selmer group has corank at most $`D+2`$ since the kernel on imposing strictness at $`w`$ lies in the discrete strict/full group. This proves the rank and finiteness assertions.

Write $`5^j=[U:\operatorname{loc}_w V]`$. The kernel of the point localization over $`\mathbb Q_5`$ has dimension two. It is in the invariant space, as every nontrivial character has a nonzero projection onto its local line. The integral kernel lies in $`V_K`$ by flat base change of invariants and the absence of 5-torsion.

For detail on the two uses of $`j`$, the boundary from $`U`$ into compact strict degree two has image of order $`5^j`$. Indeed the preimage of $`U`$ in full-global degree one has rank at most $`D+2`$ and contains the points, so it is Kummer at $`\bar w`$ rationally and integrally by saturation. The compact Selmer group is exactly $`V`$ by finiteness of 5-primary Sha. Dually the image of the discrete strict/full group in the singular quotient at $`\bar w`$ has order $`5^j`$, by adjunction and Kummer orthogonality. Thus imposing the finite condition there divides the finite quotient order by $`5^j`$. The strict/finite group maps onto Sha, since global points with $`\mathbb Q_5/\mathbb Z_5`$ coefficients localize onto the entire Kummer group at $`w`$. The kernel consists of the point classes annihilated by this localization. By Smith normal form it has divisible part of corank two and finite quotient of order $`5^j`$. This is the whole divisible part of the strict/finite group, by corank or by finiteness of Sha. Therefore
```math
\#\mathrm{Ш}(E/L)[5^\infty]=5^{2S-2j}/D^2 .                   \tag{4}
```

## 2. The local CM index

The subgroup $`H`$ is the local decomposition group at $`w`$. Let $`e,f`$ be the local vectors of [`projective-1088.md`](projective-1088.md) (4), supported at one chosen prime over $`w`$, and put $`N_H=\sum_{g\in H}g`$. Inducing from $`H`$ gives
```math
U=R e+\mathbb Z_5[G/H] f,\qquad N_H e=-25 f .
```
For $`H=1`$ use the same convention $`e=-25 f`$. The module $`R e`$ is free of rank one over $`R`$, and $`U/R e`$ is $`(\mathbb Z_5/25)[G/H]`$. Indeed this holds on each summand over a prime, by the two coordinates $`(-25,v),(N_H,0)`$ in the local Kummer formula. The local base group $`U_K`$ is generated by the sum of all translates of $`f`$ indexed by $`G/H`$. It is the image of $`V_K`$ and
```math
[U:U_K+R e]=5^{2(k-1)}.                  \tag{5}
```

Use the CM norm relations
```math
Z_0=(a-2)Y,\qquad
 \operatorname{Tr}_{1/0}Z_1=a Z_0-4Y,\qquad
 \operatorname{Tr}_{i/i-1}Z_i=a Z_{i-1}-Z_{i-2}\quad(i\ge2).      \tag{6}
```
The two horizontal isogenies at 5 act trivially on $`L_0`$ by splitting. At the next step there are four inertia elements at conductor 5 over conductor one. From then on the extra degree is five on both the ring class fields and the $`L_i`$. In particular $`L_i`$ intersects the ring class field of conductor $`5^i s`$ in $`L_{i-1}`$, by the image of the ordinary inertia, so the ascending term has the indicated trace. These arguments use no splitting of $`G`$ over $`H`$. The trace to $`K`$ of $`Y`$, and hence of all these points, is zero modulo torsion by the conductor-one vanishing and the tame Hecke relations.

Define $`b_0=1,\ b_1=a,\ b_{m+2}=a b_{m+1}-5b_m`$. All $`b_m`$ are 5-adic units. Define $`u_0=a-2=-6,\ u_1=a(a-2)-4=20`$ with the same recurrence. Then
```math
\operatorname{Tr}_{n/0} Z_n=u_n Y,\qquad
                  v_5(u_n)=\min(n,2).
```
Indeed $`u_2=-50,\ u_3=100`$, and the recurrence preserves valuation two thereafter.

Identify $`U\otimes\mathbb Q_5`$ with $`\mathbb Q_5[G]e`$, and write $`\operatorname{loc}_w Z_n=q e`$. For each $`\chi\ne1`$ take the resolvent with weights $`\chi(g)`$ on $`g`$ and logarithm at the chosen prime. It calculates $`q(\chi^{-1})`$ as the ratio of the resolvents for $`Z_n`$ and $`e`$.

* Suppose the restriction to $`H`$ has order $`5^m,\ m\ge1`$. The character factors through $`G_m`$. The resolvent for $`Z_n`$ is $`b_{n-m}`$ times the one for $`Z_m`$, by (6) and the absence of that character at level $`m-1`$. After division by the local Gauss sum the latter is $`b^0_{w,B}(\chi)`$ up to a unit by the primitive formula of the ordinary witness. The fixed tame weights remain present. The Gauss-normalized resolvent of $`e`$ is a unit by the integral calculation of [`projective-1088.md`](projective-1088.md) §1 applied to $`H`$. Indeed only elements of $`H`$ contribute, and the class of $`e`$ generates the local quotient modulo its invariants. Thus $`v_5(q(\chi^{-1}))=v_5(\ell(\chi))`$.
* Suppose $`\chi`$ is trivial on $`H`$ and nontrivial on $`G`$. The resolvent for $`Z_n`$ is $`u_n`$ times that for $`Y`$. The latter has valuation $`v_5(\ell(\chi))`$ by the central identity $`b^0_{w,B}(0)=2c_E^{-1}\log_w Y`$ with the horizontal weights retained. The resolvent of $`e`$ is $`-25`$ times the unit logarithm of $`f`$ by the norm relation. Hence $`v_5(q(\chi^{-1}))=v_5(\ell(\chi))+\min(n,2)-2`$.

This proves the nonvanishing used in §1. Multiplication by $`q`$ on the space modulo the trivial character carries the image of $`R e`$ onto the image of $`R Z_n`$. Its determinant valuation is the sum just calculated. This is a comparison of covolumes, with no assertion that the two images are nested. Using (5) yields
```math
[U:U_K+R\,\operatorname{loc}_w Z_n]
                                   =5^{S+\min(n,2)(k-1)}.
```
Since the kernel on $`V`$ is contained in $`V_K`$, division by $`5^j`$ gives the global index. This proves (3) by (4).

## 3. All levels and the real determinant

To pass from (3) to (2), the intersection of $`V_K+R Z_n`$ with the horizontal subspace $`V^H`$ is
```math
V_K+\mathbb Z_5[G/H]u_n Y .
```
Indeed if $`r Z_n`$ has only horizontal components, then $`r`$ vanishes at every character nontrivial on $`H`$, hence is constant on cosets of $`H`$. Thus $`r`$ belongs to $`N_H R`$ integrally. Now use (6). Adding $`Y`$ and its orbit therefore enlarges the point lattice by $`5^{\min(n,2)(k-1)}`$ since its horizontal orbit has rank $`k-1`$, disjoint from the base rationally. All intervening $`Z_m`$ already belong to the enlarged lattice over $`\mathbb Z_5`$. For $`1\le m\le n`$,
```math
\operatorname{Tr}_{n/m}Z_n=b_{n-m} Z_m-b_{n-m-1} Z_{m-1}
```
with $`b_{-1}=0`$. This follows by (6), and induction from the bottom uses the unit $`b_{n-m}`$. This proves (2).

The full real identity has a joint form for all these fields. Use the absolute canonical logarithmic $`x`$-height pairing $`B_{\rm abs}`$. For $`\chi\ne1`$ let $`m`$ be determined by $`\operatorname{ord}\chi|_H=5^m`$, put $`T_0=Y,\ T_m=Z_m`$ for $`m\ge1`$, and use
```math
h_\chi=\sum_{g\in G_m}B_{\rm abs}(T_m,gT_m)\chi(g).
```
Each $`h_\chi>0`$ by the nonvanishing and rationality of the point representation. With $`I_L=[M(L):C]`$ the **full** index, one has
```math
\boxed{\displaystyle
   \operatorname{Reg}_{\rm abs}(E/L)=
       \frac{\operatorname{Reg}_{\rm abs}(E/K)}
       {I_L^2\, k\,5^{k(5^n-1)/4}}\prod_{\chi\ne1}h_\chi .}        \tag{7}
```
Indeed the horizontal orbit has only the relation from its total trace, giving the initial divisor $`k`$ in the determinant. At step $`m`$ the relation lattice after projecting away the old span consists precisely of the $`k5^{m-1}`$ block sums on the fibers of $`G_m\to G_{m-1}`$. Each sum is already in the previous integral lattice by (6). Deleting one orbit vector per block gives an integral basis extension and divides the product of the new nonzero eigenvalues by $`5^{k5^{m-1}}`$, as in the cyclic calculation. The new span is orthogonal to the previous one after projection. This proves (7) by multiplying Gram determinants.

In particular the extra **full** index using just the last conductor is
```math
\frac{[M(L):M(K)+\mathbb Z[G]Z_n]}{I_L}
     =|u_n|^{k-1}\prod_{m=1}^n |b_{n-m}|^{4k5^{m-1}} .              \tag{8}
```
For this formula the raw Gram eigenvalue is $`u_n^2 h_\chi/5^n`$ for a nontrivial horizontal character and $`b_{n-m}^2h_\chi/5^{n-m}`$ for a character first appearing at $`m\ge1`$, by trace adjunction. The raw orbit has only the total-trace relation, and its Gram determinant after deleting one vector divides the eigenvalue product by $`D`$. Comparison with (7) gives (8).

## 4. Examples and limits

For the conductor 11 group of order five the ordinary witness gives all needed ranks, nonvanishing and primary Sha values. The two index valuations become as follows.

| Field over $`K`$ | $`v_5(I_L)`$ | Valuation using only $`Z_n`$ and the base |
|---|---:|---:|
| Pure ordinary, degree $`5^n`$ | $`n`$ | $`n`$ |
| Pure tame, degree 5 | 1 | 1 |
| Nonexceptional cyclic graph with genuine coefficient prime to 5, degree $`5^n`$ | $`n`$ | $`n`$ |
| Exceptional degree-five field | 2 | 2 |
| $`\Gamma_1\times C_5`$ | 3 | 7 |
| $`\Gamma_n\times C_5,\ n\ge2`$ | $`n+2`$ | $`n+10`$ |

These conclusions concern the actual CM lattices under the named inputs. They identify the 5-part of the relative index, including the nontrivial primary Sha factor. They do not determine $`I_L`$ away from 5, and the real determinant (7) retains the base regulator.

The companion calculation is in [`mixed-index-1088.py`](../checks/mixed-index-1088.py).
