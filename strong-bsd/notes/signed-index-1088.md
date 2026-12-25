# Norms, saturation and both signs in the conductor 11 tower

Keep the assumptions of the [ordinary witness](ordinary-witness.md), including its exceptional sign and noncyclic calculations in §§8–10. Use the pure tower and relative index results in [`projective-1088.md`](projective-1088.md) and [`mixed-index-1088.md`](mixed-index-1088.md). This note concerns the finite quotients of
```math
\Gamma\times B,\qquad B=C_5
```
from the conductor 11 example. Let $`G`$ be such a quotient, $`L/K`$ its field and $`D=|G|`$. Put $`R=\mathbb Z_5[G]`$, $`V=E(L)\otimes\mathbb Z_5,\ V_0=E(K)\otimes\mathbb Z_5`$. Let $`C_*`$ be the lattice of CM traces and their conjugates through all levels in [`mixed-index-1088.md`](mixed-index-1088.md), **without** the base points, and put $`C=V_0+C_*`$. All CM traces have zero total trace. We also use the usual CM conjugation relation $`cZ=-\delta Z`$ modulo torsion for some group element $`\delta`$ for each orbit, with the Fricke eigenvalue $`-1`$.

The signed indices are
```math
\boxed{\displaystyle
          [V^+:C^+]=D,\qquad
          [V^-:C^-]=\sqrt{\#\mathrm{Ш}(E/L)[5^\infty]} .}               \tag{1}
```
Thus the second index is five for the exceptional degree-five field and every noncyclic field, and one otherwise. Passing to the signs is integral at 5. The two groups of points are those over $`L^{\langle c\rangle}`$ on $`E`$ and on its twist by $`-151`$, respectively, after tensoring with $`\mathbb Z_5`$.

In fact there is a single saturation defect for the CM lattice. Put
```math
T=\operatorname{Tr}_{L/K}V,\qquad
         W=\ker(\operatorname{Tr}_{L/K}:V\to V_0).
```
Then $`W/C_*`$ is trivial for the purely tame fields, including $`K`$. When the genuine direction is nontrivial it has order five and **plus** sign. We will use the exact sequence
```math
0\longrightarrow W/C_*\longrightarrow V/C
                   \longrightarrow T/D V_0\longrightarrow0 .       \tag{2}
```
Indeed $`V_0`$ has trace multiplication by $`D`$ and is torsion-free. The input from [`mixed-index-1088.md`](mixed-index-1088.md) is
```math
[V:C]=D\,\sqrt{\#\mathrm{Ш}(E/L)[5^\infty]}.         \tag{3}
```

## 1. The trace direction in the pure tower

First use $`K_r`$ for the pure layer of degree $`5^r`$, $`v=\gamma-1`$, and the points $`Z_r`$, $`\beta`$ of [`projective-1088.md`](projective-1088.md). In this section $`Z_r`$ is the **pure** CM trace from conductor $`5^{r+1}`$. Write $`b_0=1,\ b_1=-4,\ b_{i+2}=-4b_{i+1}-5b_i`$. For the weighted operator
```math
\mathcal D_\gamma=\sum_{j=0}^{5^r-1} j\gamma^j
```
we have by the integral lift and trace formula there
```math
\mathcal D_\gamma Z_r\equiv-b_r\beta\bmod5^r V(K_r),
             \qquad V(F)=E(F)\otimes\mathbb Z_5.                    \tag{4}
```
Here $`v\mathcal D_\gamma=5^r-N_\gamma`$ with $`N_\gamma`$ the total trace. For a lift $`vA=Z_r`$, conjugation gives $`cA-\gamma\delta A\in V_0`$, hence its trace is invariant under $`c`$ modulo $`5^r V_0`$. As $`b_r`$ is a unit for every $`r`$, this proves $`c\beta=\beta`$. Also
```math
\beta\in5 V_0\setminus25 V_0,\qquad
       v_5(\log_w\beta)=2.
```
Consequently $`\beta/5\bmod5`$ is a nonzero plus vector in the kernel of the residual logarithm.

## 2. Cyclic fields with nontrivial genuine component

If $`G`$ is cyclic and the image of $`\Gamma`$ is nontrivial, that image generates $`G`$. Indeed an element of $`B`$ has order dividing five. Write $`D=d=5^n,\ n\ge1`$, $`\sigma`$ for the image of $`\gamma`$, and $`v_L=\sigma-1`$. Let $`Z`$ be the CM trace to $`L`$ from conductor $`5^{n+1}\cdot11`$. The horizontal field is $`K`$, so $`C_*=R Z`$ by the unit recurrence. One can use the same conductor when the tame direction is discarded. Its trace factor in the pure tower has unit augmentation $`a_{11}-2=-4`$.

We claim
```math
\mathcal D_\sigma Z
                         \equiv4 b_n\beta\bmod d V.                 \tag{5}
```
For this work first in the compositum $`D_n`$ of $`K_n`$ with the degree-five tame field. Write $`\delta_B`$ for the generator of $`B`$ and suppose its image in $`G`$ is $`\sigma^l`$, with $`5^{n-1}\mid l`$. Let $`Z'`$ be the same orbit traced just to $`D_n`$. Grouping the weighted sum by the fibers of the map onto $`G`$, the weight at $`\gamma^i\delta_B^j`$ is $`i+lj\bmod d`$. Therefore the sum is congruent to
```math
\mathcal D_\gamma \operatorname{Tr}_B Z'
                  +l\,\mathcal D_{\delta_B}\operatorname{Tr}_{\Gamma_n}Z' .
```
The first trace is the split Hecke factor at 11 applied to $`Z_n`$. In the weighted sum its translates give just the augmentation factor $`-4`$ modulo $`d`$, since $`Z_n`$ has trace zero. An overall translate does not matter for the same reason. The second trace is $`u_nY`$ with $`Y`$ the tame CM trace from conductor 11 and $`5\mid u_n`$ by [`mixed-index-1088.md`](mixed-index-1088.md) (6). Thus the second term vanishes modulo $`d`$. Now (4) gives (5). The congruence descends because the invariant submodule in the compositum is saturated and is $`V`$ for the subgroup fixing $`L`$. There is no 5-torsion.

It follows that $`Z=v_L A`$ for
```math
A=(\mathcal D_\sigma Z-4b_n\beta)/d\in V,
                  \qquad \operatorname{Tr}_{L/K} A=-4 b_n\beta.   \tag{6}
```
The quotient $`V/V_0`$ has rank $`d-1`$ with all nontrivial characters occurring once. It is free over $`\mathbb Z_5`$ since the invariants are saturated. Thus multiplication by $`v_L`$ there is injective with determinant of valuation $`n`$.

In the nonexceptional case the index in (3) is $`d`$. The image of $`R Z`$ inside $`V/V_0`$ is contained in $`v_L(V/V_0)`$, which already has that index. Hence equality holds, and $`V=V_0+R A`$. Consequently
```math
T=dV_0+\mathbb Z_5\beta .
```
The quotient by $`dV_0`$ has order $`5^{n-1}`$ and plus sign. By (2) the saturation defect has order five and also has plus sign. For the sign, $`cA-\sigma\delta A\in V_0`$ and $`v_L A=Z`$, so $`c`$ fixes the generator represented by $`A`$ in $`V/C`$.

In the exceptional degree-five field §10 of the ordinary witness supplies a nonzero **minus** norm modulo 5. Explicitly its proof gives $`X=v_L Y'+5Z'`$ for a base vector $`X`$ reducing to a nonzero minus class, hence $`X=N_G Z'`$. The quotient $`V/V_0`$ is free of rank one over the DVR $`\mathbb Z_5[\zeta_5]`$, by its rank, torsion-freeness and annihilation by the norm. Thus $`T/5V_0`$ has dimension at most one, and is exactly this minus line. The saturation defect has order five by (2) and (3). To determine its sign, $`V/C`$ is cyclic of length two over $`\mathbb Z_5[\zeta_5]`$. Reduction modulo $`v_L`$ is the minus norm quotient. Its second grade is plus because $`c v_L c\equiv-v_L\bmod v_L^2`$. This proves both claims in the exceptional case.

## 3. The tame field

In the nontrivial purely tame field of degree five the local compact group at $`w`$ is a regular module. Point localization is onto by the nonzero first coefficient and the torsion-free strict degree-two group, as in the ordinary witness. A lift of a vector supported at one prime with logarithm a unit has norm $`X_B`$ with $`\log_w X_B`$ a unit. This gives a nonzero norm modulo five. From (2) and (3) it generates the norm quotient and the saturation defect is trivial.

For the sign, with $`v_B=\delta_B-1`$ the quotient by $`V_0`$ is again free of rank one over $`\mathbb Z_5[\zeta_5]`$. The orbit of $`Y`$ has index five modulo $`V_0`$, so is $`v_B`$ times this quotient. A lift $`A_B`$ of a module generator with $`v_B A_B\equiv Y\bmod V_0`$ therefore satisfies $`v_B A_B=Y`$ since both sides have trace zero. As in §2 this implies $`c`$ fixes the quotient $`V/C`$. In particular $`X_B\bmod5`$ has plus sign.

## 4. The noncyclic fields

These are $`D_n`$ with group $`G=\Gamma_n\times B`$, $`d=5^n,\ n\ge1,\ D=5d`$. Indeed a closed subgroup giving a noncyclic quotient must meet $`B`$ trivially. It is the graph of a map from an open subgroup of $`\Gamma`$ to $`B`$, and a nonzero map would give a cyclic quotient. Write $`X_-`$ for an exceptional norm reducing to a nonzero minus vector. We prove the exact formula
```math
T= DV_0+\mathbb Z_5(5\beta)
                       +\mathbb Z_5(dX_B)+\mathbb Z_5(dX_-).        \tag{7}
```
All terms on the right are norms, by restricting first from the pure, tame and exceptional subfields respectively. Modulo $`D V_0`$ they generate a group of order $`5^{n-1}\cdot5\cdot5=D`$. Indeed $`\beta/5,X_B,X_-`$ reduce to a basis, by the signs and the two different plus logarithms. For $`n=1`$ the first of the three norm classes is zero.

Here are the details of the upper bound using the marked complexes of the ordinary witness §9. They also cover $`n=1`$. Write $`N_B`$ for the sum of the elements of $`B`$, $`N_\Gamma`$ for the sum of the elements of $`\Gamma_n`$. Use the local generators
```math
e=(-25,\gamma-1),\qquad f=(N_\Gamma,0)
```
at one prime over $`w`$. Put $`\zeta=\zeta_5,\ \pi=\zeta-1,\ \mathcal O=\mathbb Z_5[\zeta]`$. Write the strict entry $`\ell`$ as a unit times $`\gamma-h(\delta_B)`$ and $`a_*=h(\zeta)`$. The ordinary witness gives $`v_\pi(a_*^{d}-1)=4n+2`$. In its torsion coordinates the boundary of $`f`$ is zero, and the boundary of $`e`$ has valuation two in the pair of copies of $`\pi\mathcal O/\pi^{4n+2}\mathcal O`$. Therefore the compact point localization image consists of all
```math
e r+ f s,\qquad r(a_*,\zeta)=0\bmod\pi^{4n}.
```
Indeed the Kummer boundary kernel is the compact point image, as shown there. The ideal imposing this vanishing is precisely $`(\ell,N_B,5^n)`$ in $`R`$, since
```math
R/(\ell,N_B)\simeq\mathcal O/(a_*^d-1).
```
In particular $`5^{n+1}\in(\ell,N_B)`$.

It follows that $`V`$ is generated over $`R`$ by the localization kernel, which lies in $`V_0`$, and lifts of the four elements
```math
\ell e,\qquad N_B e,\qquad 5^n e,\qquad f.
```
The first has a lift of trace zero. In the full-global model with differential $`(\ell J_*,P_*)`$ take the strict coordinates $`-J_*^{-1}P_*e`$ and local coordinates $`\ell e`$. This vector is a cocycle and belongs to the point group by the same boundary-kernel argument. Its augmentation is zero in both blocks because the first column of $`P_*(0,1)`$ vanishes. Here the evaluation is at $`\gamma=1,\delta_B=1`$ in the coordinates $`(\gamma-1,\delta_B)`$. The column vanishes since the base Kummer line lifts globally. Thus its corestriction is zero.

The second generator has a lift restricted from the pure field by surjectivity of pure localization. Its norm lies in $`D V_0+\mathbb Z_5(5\beta)`$. The fourth has a lift restricted from the tame field, with norm $`d X_B`$, by §3. These restrictions correspond to multiplication by $`N_B`$ and $`N_\Gamma`$ on the local models. Finally five times the third generator belongs to the span of the first two since $`5^{n+1}\in(\ell,N_B)`$. Thus modulo $`D V_0`$ the second contributes at most $`5^{n-1}`$, the fourth at most five, and the third at most another factor of five. This proves (7).

By the noncyclic Sha calculation the index (3) is $`5D`$. Hence (2) and (7) give $`[W:C_*]=5`$. For its sign, restriction of the pure trace-zero quotient of §2 injects into this quotient. In fact
```math
C_*\cap V(K_n)=\mathbb Z_5[\Gamma_n]Z_n ,
```
where the right side uses the **pure** $`Z_n`$ of §1. To verify this, write $`C_*=R Z'+R Y`$ with $`Z'`$ as in §2, by the unit recurrence. If $`r Z'+s Y`$ belongs to the pure field, then $`r`$ vanishes at all characters nontrivial on both factors because $`Z'`$ has all these components and $`Y`$ has none. Fourier inversion shows the coefficient array of $`r`$ is a sum of a function of the row index and a function of the column index. This decomposition is integral, by subtracting a fixed row and column and adding back their shared entry. Equivalently $`r\in N_B R+N_\Gamma R`$. The second part and $`sY`$ together are then both horizontal and in the pure field, hence vanish by trace zero. The first part generates exactly the pure CM lattice by the Hecke factor at 11 of unit augmentation. This proves the intersection and the injection. Both saturation quotients have order five, so the sign is plus.

The plus part of $`T/D V_0`$ in (7) has order $`5^n`$, and the minus part has order five. This completes the proof of (1) by (2).

## Scope

The calculations use integral indices of the specified CM sublattices throughout. The arithmetic inputs include the witnessed ranks, primitivity, local cup and comparison statements, and the exceptional sign calculation. The indices account for the prime 5 in the relative height determinants. They do not compare the real regulator on $`E(\mathbb Q)`$ with $`L''(E,1)/2`$.

## Appendix. A direct comparison of the rational indices at every prime

This gives another proof of the regulator comparison of [`tower-real.md`](tower-real.md) using (1). No global isogeny formula or height formula for the analytic derivatives enters this appendix.

Write $`F=L^{\langle c\rangle}`$, $`A=E^{(-151)}`$ and $`m=(D-1)/2`$. For each nontrivial character take the unnormalized CM vector $`P_\chi`$ at **minimal** conductor as in [`tower-real.md`](tower-real.md) §3, with the orbit origins chosen so $`cP_\chi=-P_{\chi^{-1}}`$. The inversion action on the group ring is denoted by $`\#`$. Set
```math
Y^\circ=D^{-1}\sum_{\chi\ne1}P_\chi .
```
It is rational by coefficient Galois invariance and has trace zero and minus sign. For one $`g`$ from each nonidentity inverse pair use
```math
(g-g^{-1})Y^\circ\quad\text{and}\quad
        (g+g^{-1}-2)Y^\circ
```
for the plus and minus columns, respectively. Adjoin them to integral bases of the free rational point groups of $`E`$ and $`A`$ under the twist identification. Write $`J_E,J_A`$ for the positive rational covolume ratios to the full free point lattices over $`F`$. We show
```math
v_5(J_E)=v_5(D),\qquad
                       \frac{J_A}{J_E}=5^\epsilon,                \tag{8}
```
where $`\epsilon=1`$ in the exceptional and noncyclic fields and zero in the other cases. The trivial quotient has no extra columns and is immediate.

### At five

First compare the two trace-zero lattices $`R Y^\circ`$ and $`C_*`$, allowing rational vectors in the former. They have the same determinant valuation in **each** sign.

For details filter the trace-zero space by $`G_j`$ as in [`mixed-index-1088.md`](mixed-index-1088.md). The bottom step is the horizontal trace-zero space. In $`C_*`$ the corresponding successive lattices are the orbit images of $`Y,Z_1,\ldots,Z_n`$ in the new spaces. The intersection with each old space is exactly the previous lattice by the integral block relations (6) there. For $`R Y^\circ`$, the intersection with the space through level $`j`$ is
```math
\mathbb Z_5[G_j]\,N_{\ker(G\to G_j)}Y^\circ .
```
Indeed a multiplier giving just those components vanishes on every other character, since $`Y^\circ`$ has full support off the identity. Its coefficients are constant on the fibers, an integral condition.

At a character appearing first at level $`j`$, the unnormalized $`G_j`$-Fourier sum of this last generator is $`P_\chi`$. For the corresponding genuine orbit generator the sum differs by a 5-adic unit. Labels give roots of unity. The only possible extra tame conductor is 11, with split Hecke factor of augmentation $`-4`$, a unit throughout the 5-group ring. At the bottom $`Y`$ already uses conductor 11 alone. Translate each genuine orbit generator to have minus sign, possible by odd order and the CM conjugation relation. On the new rational component both cyclic presentations now intertwine $`c`$ with minus inversion. Their relative multiplier therefore has equal scalars on inverse characters. Each scalar is a unit, so the determinant on each sign is a unit after extending scalars, hence also over $`\mathbb Q_5`$. The two orbit presentations use the same coefficient lattice on that component, namely the image of $`\mathbb Z_5[G_j]`$. The sign projections are exact at 5, so multiplying the successive determinant comparisons proves the assertion.

The orbit map for $`Y^\circ`$ has kernel $`(N_G)`$ over $`R`$. Its plus columns give the entire plus part of $`R Y^\circ`$, since the coefficient vectors $`g-g^{-1}`$ span the anti-invariants. Its minus columns use exactly the invariant augmentation ideal $`I^+`$ in the coefficient ring. This has index $`D`$ in $`R^{\#=1}/(N_G)`$ by augmentation modulo $`D`$. Indeed an invariant vector of augmentation zero is a combination of $`g+g^{-1}-2`$. Combining with (1) proves
```math
v_5(J_E)=v_5(D),\qquad v_5(J_A)=v_5(D)+\epsilon .
```

### Away from five, including two

Fix a prime $`l\ne5`$. The idempotent $`p_0=N_G/D`$ splits the base point lattice off the actual point groups over $`\mathbb Z_l`$, in both signs. Indeed the trace of an actual fixed or anti-fixed point has that same sign over $`K`$, before quotienting by torsion. Under the twist identification these are precisely the two respective rational base groups.

In $`S=(1-p_0)\mathbb Z_l[G]`$ there is a unit $`\theta`$ with $`\theta^\#=-\theta`$. To see this, decompose by orbits of nontrivial characters under coefficient Galois and inversion together. The corresponding idempotents are integral since $`D`$ is invertible. On each block choose $`g`$ with $`\chi(g)\ne1`$. The element $`g-g^{-1}`$ is a unit there since the character values have odd 5-power order, which is preserved under reduction modulo $`l`$. Combining these elements gives $`\theta`$. Its inverse is also anti-invariant.

Both $`\theta`$ and its inverse can be written $`u-u^\#`$ integrally, even at two. In the full group ring this follows by pairing the coefficients at $`g,g^{-1}`$, with coefficient at the identity necessarily zero. Multiplication by $`1-p_0`$ retains the identity in $`S`$. Thus $`\theta`$ identifies the two actual nontrivial point lattices. In particular applying $`u-u^\#`$ to a point of sign $`\pm`$ amounts to applying $`(1\mp c)u`$ to that point, so the output has the opposite sign already at the point level. This avoids any need to lift an invariant free class across 2-primary torsion.

The plus and minus columns generate $`S^{\#=-1}Y^\circ`$ and $`S^{\#=1}Y^\circ`$ respectively, since $`S`$ is the augmentation ideal here. The same $`\theta`$ identifies these two lattices as well. Taking relative determinants gives $`v_l(J_E)=v_l(J_A)`$. This completes (8).

### The regulator quotient

Use the pairing $`D B_{\rm abs}`$ over $`F`$ and write $`H_\chi=B_{\rm abs}(P_\chi,\overline{P_\chi})`$. The Gram operator on the nontrivial group-ring coordinates for $`Y^\circ`$ in this pairing has eigenvalues $`H_\chi`$, one per character. Under the ordinary Euclidean metric on the coefficients the two column bases have Gram matrices $`2I_m`$ and $`2I_m+4\mathbf1\mathbf1^{\mathsf t}`$, of determinants $`2^m`$ and $`2^m D`$. Passing to the height metric multiplies each by the same product of $`H_\chi`$ over inverse pairs. The base determinants are $`D^2 R_E`$ and $`D R_A`$, orthogonal to the columns by trace. Dividing by the squared relative indices proves
```math
\frac{R_{E,F}}{R_{A,F}}
                       =\left(\frac{J_A}{J_E}\right)^2
                              \frac{R_E}{R_A}
                       =5^{2\epsilon}\frac{R_E}{R_A}.
```
All comparisons in the appendix are arithmetic conditional on the point-space and integral inputs above. They do not assert integrality of every individual column at 5.
