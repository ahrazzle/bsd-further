# One 11-adic scalar in the squarefree rank-two comparison

Use $`E:y^2=x(x-10)(x-17)`$, $`p=11`$, the ordered free basis $`P_1=(1,12),P_2=(8,12)`$ modulo torsion from [`tame-height.md`](tame-height.md) §5, and the integral real symbols at the **connected** real period. We give a proposed comparison with no restriction on the $`p`$-parts of the orders $`\#E(\mathbb F_q)`$ at the tame primes. In particular it applies when such a prime detects a rational point modulo $`p`$. The comparison covers every character order $`p^a`$.

The main inputs are the characterwise cyclotomic argument of [`tame-transfer.md`](tame-transfer.md), its integral comparison in [`tame-weierstrass.md`](tame-weierstrass.md), and the Poincaré extension construction of [`tame-height.md`](tame-height.md). The proposed arguments, including the specialization to the point lattice here, need independent proof review.

## 1. Statement

Take $`M`$ squarefree and prime to $`Np`$, $`N=19040`$. For $`d\mid M`$ let $`G_d`$ be the $`p`$-primary quotient of $`(\mathbb Z/d)^\times`$. Write $`J_d`$ for the augmentation ideal in $`\mathbb Z_p[G_d]`$. Let
```math
\Theta_d=\sum_{a\bmod d}^* k_d(a)[\mathbf a_d],\qquad
 A_M=\sum_{d\mid M}(-1)^{\omega(M/d)}\nu_{d,M}\Theta_d,
 \qquad k_d(a)=\frac{\Re F_E(a/d)}{\omega_E}.
```
Here $`\Theta_1=0`$, $`F_E(0)=0`$, $`\omega_E`$ is the connected period, and $`\nu`$ sums lifts in the full unit groups before passage to the $`p`$-primary quotients. These are the conventions in [`mixed-tests.md`](mixed-tests.md) at $`D=1`$.

Use the normalized Poincaré lifts $`W_{ij}`$ in the extension by the torus with parameter $`P_i`$, over $`bP_j`$, $`b=2`$. Put $`H_q=E(\mathbb F_q)`$, $`h_q=\#H_q`$ and $`h_M=\prod_{q\mid M}h_q`$. Choose an integer matrix $`U`$ with positive determinant whose columns are a basis for
```math
\ker\left(\mathbb Z^2\longrightarrow\prod_{q\mid M} H_q\right),
            \qquad (v_1,v_2)\longmapsto
                     \left(\sum_j v_j P_j\bmod q\right)_{q\mid M}.
```
Then $`(WU)_{ij}`$ reduces to the torus at every prime of $`M`$. Put
```math
R_M=\frac{h_M}{\det U}\,
      \det\left(\sum_{q\mid M}
           \delta_q(\operatorname{red}_q(WU)_{ij})\right)_{i,j=1,2}
                       \in J_M^2/J_M^3,                              \tag{1}
```
where $`\delta_q(z)=[\mathbf z_q]-1\bmod J_M^2`$ uses the $`q`$-coordinate. This is the integral regulator of the mixed-tests note §2. In particular $`h_M/\det U`$ is an **integer**, the order of the cokernel of the displayed reduction map. All finite signs in the lifts disappear at this odd prime.

**Proposed conclusion.** There is one $`c_{11}\in\mathbb Z_{11}^{\times}`$, independent of $`M`$, for which
```math
\Theta_M\in J_M^2,\qquad
    \boxed{\displaystyle b^2 A_M\equiv
             (-1)^{\omega(M)}c_{11}R_M \pmod{J_M^3}} .              \tag{2}
```
This is an assertion in the actual group ring of the $`p`$-primary quotient, also when $`p^a\mid q-1`$ for large $`a`$. It is equivalent to the $`p`$-primary part of this degree-two assertion in the full unit group by the averaging idempotent for the prime-to-$`p`$ part. For this curve the expected scalar is 2. The finite checks of [`tame-precision.md`](tame-precision.md) determine residues of $`c_{11}`$. They leave the equality in $`\mathbb Z_{11}`$ open.

## 2. The base and the strict complex

First suppose every $`q\mid M`$ satisfies $`q\equiv1\bmod p`$. Write $`P=E(\mathbb Q)\otimes\mathbb Z_p`$. In the notation of the integral comparison take the ordinary Selmer complex $`C_1`$ and reduce at $`X=0`$. Its groups in degrees one and two are
```math
P,\qquad P^\vee=\operatorname{Hom}(P,\mathbb Z_p).
```
Indeed rational $`p`$-primary Sha is zero under the stated inputs, there is no rational $`p`$-torsion, and the local conditions are Kummer on both sides by ordinary reduction and the component hypotheses. Apply the compact Selmer description in degree one and Poitou–Tate duality in degree two. Equivalently, reduction modulo $`p^a`$ gives the residual Kummer groups and their perfect dual groups for every $`a`$. Use the basis $`P_1,P_2`$ in degree one and the dual basis in degree two. Choose bases lifting these in the minimal two-term model over $`\Lambda`$ of §4 of the integral comparison. At $`X=0`$ the differential is the zero matrix. Denote by $`U_1(X)`$ the resulting quotient of the ordinary series by the determinant as in (6) there. Changing the lifted bases while preserving the two specialized bases leaves $`U_1(0)`$ unchanged.

Now put $`X=0`$ in the strict-at-$`M`$ complex $`C_M`$, retaining the tame variables. Write $`J=J_M`$ and $`T=T_pE`$. By the cone convention of that same section its differential, reduced modulo $`J`$, is
```math
\begin{pmatrix}
        0 & 0\\
        L & -B
 \end{pmatrix}\!:\quad
 P\oplus\bigoplus_{q\mid M} T
   \longrightarrow P^\vee\oplus\bigoplus_{q\mid M} T,
 \qquad B=\bigoplus_{q\mid M}(\Phi_q-1),                            \tag{3}
```
where $`\Phi_q`$ is arithmetic Frobenius. The map $`L`$ represents localization, so modulo $`B`$ it is point reduction in the $`p`$-primary groups. This follows from the Kummer map into $`T/(\Phi_q-1)T`$, or by taking the inverse limit of the unramified Kummer maps. In particular $`\det B=h_M\ne0`$. The kernel of the bottom row projects isomorphically onto the strict point lattice $`U\mathbb Z_p^2`$. Tensor the full reduction sequence with $`\mathbb Z_p`$ to see this for the **integer** matrix $`U`$ in §1.

The deformed determinant belongs to $`J^2`$, since the two top rows vanish modulo $`J`$. Write $`(D,H)`$ for those rows modulo $`J^2`$. We have the following integral formula for its degree-two term.
```math
\det C_M\big|_{X=0}
           \equiv\frac{h_M}{\det U}
                    \det\big(DU+H B^{-1}LU\big)\pmod {J^3}.         \tag{4}
```
Here the determinant notation means the determinant of the chosen differential. In (4) the product $`B^{-1}LU`$ is formed over $`\mathbb Z_p`$ **before** application of $`H`$, since each column of $`LU`$ belongs to $`B(\bigoplus T)`$. To prove (4), first put independent polynomial variables in the first two rows, leaving the bottom rows equal to those in (3). Over $`\mathbb Q_p`$ the Schur determinant identity gives (4) exactly, since the size of $`B`$ is even. Both sides are integral polynomials. Equality over $`\mathbb Z_p`$ follows by injectivity into $`\mathbb Q_p`$. Substitution in the graded pieces now proves (4). Variations of the bottom rows cost a third augmentation factor. Cancelling a nonunit in an augmentation quotient would not justify the same calculation.

The matrix in parentheses is intrinsic. It is the first connecting map from the kernel in (3) to degree two, projected onto $`P^\vee`$ and evaluated on the two columns of $`U`$. Indeed lift a kernel vector $`(v,B^{-1}Lv)`$ to the deformed source and apply the differential modulo $`J^2`$. Its top entries are independent of the lift. Projection onto $`P^\vee`$ is the map to the ordinary complex which forgets the local trivializations at $`M`$.

## 3. Computing this connecting map at arbitrary depth

Test $`J/J^2`$ by an additive character $`w:G_M\to\mathbb Z/p^a`$. In the first-order deformation this sends $`[g]`$ to $`1+\varepsilon w(g)`$, $`\varepsilon^2=0`$. The characters for all $`a`$ separate $`J/J^2=G_M`$. We must compute the **entries** before taking the determinant. This avoids any assumption that evaluations of higher-degree polynomials detect their integral coefficients.

For a column $`v`$ of $`U`$ set $`Q=\sum_j v_jP_j`$. It reduces to zero at every $`q\mid M`$. For a row $`i`$ let $`W=(Wv)_i`$ be the normalized lift of $`bQ`$ in the extension $`G_{P_i}`$ with parameter $`P_i`$. We claim that the entry of the connecting map tested by $`w`$ is
```math
b^{-1}\sum_{q\mid M}
                              w_q(\operatorname{red}_q W)            \tag{5}
```
with the common pairing convention of the height note. Reversing the convention simultaneously on both rows would leave (4) unchanged.

Here are the details because at these primes local invariants modulo $`p^a`$ can be nonzero. Work with $`m=p^a`$, $`V=E[m]`$, $`A=(\mathbb Z/m)[\varepsilon]/(\varepsilon^2)`$, and $`V_w`$ with action twisted by $`1+\varepsilon w`$. Identify $`w`$ with the global Galois character by the arithmetic Frobenius convention. Write $`x=\kappa_m(bQ)`$. At $`q\mid M`$ use the trivialization coming from the **unique formal** $`m`$-division of $`bQ`$, since $`q\ne p`$. This is the reduction of the compact trivialization in (3). Indeed the compatible formal divisions give that trivialization, and two compatible systems can differ only by an element of $`T^{G_{\mathbb Q_q}}=0`$. Existence of other individual division points over $`\mathbb Q_q`$ does not change the compact choice.

Take an unrestricted global lift $`x+\varepsilon z`$ of $`x`$ to $`V_w`$. For existence, local lifts exist at the strict places by lifting the specified trivializing zero-cochain, and elsewhere by the local constructions below. The local-global obstruction in degree two vanishes as in [`tame-bockstein.md`](tame-bockstein.md) §2, also at order $`m`$. Indeed the central element $`-I`$ kills $`H^1(\operatorname{Gal}(\mathbb Q(V)/\mathbb Q),V)`$ since 2 is invertible. Every nonzero global class is therefore detected by a Frobenius fixing $`V`$, using Chebotarev. For a prescribed finite ramification set, enlarge it by finitely many such tests for its finite group of classes. Classes locally zero on the enlarged set are unramified at the new primes and descend to the original group. Duality gives injectivity of localization in degree two for the enlarged set. The additional places may be treated with the ordinary unramified conditions.

At each place choose local lifts $`x+\varepsilon z_v`$ of the same cocycle. Use a coboundary of the lifted specified trivialization at $`M`$, and the ordinary local condition elsewhere. The projected obstruction for $`bQ`$, paired with $`P_i`$, is
```math
\sum_v {\rm inv}_v\big((z-z_v)\cup_e\kappa_m(P_i)\big)
                        \quad\text{in }\mathbb Z/m.                 \tag{6}
```
In fact the connecting map in the fiber is obtained by taking the differential of the lifted global and local cochains. Since the global part lifts as a cocycle, the only terms are the local differences. After forgetting the strict conditions their map to the ordinary dual Selmer group is precisely the sum of local cup products by Poitou–Tate duality. At $`q\mid M`$ the **cochain** trivialization has already been fixed. Changing its lift by $`\varepsilon`$ times a zero-cochain adds only an ordinary coboundary to (6).

To evaluate (6), use the torsion extension $`H=G_{P_i}[m]`$ and the Kummer class $`Z=\kappa_m(W)`$ above $`x`$. As in the height note §1 use
```math
0\longrightarrow\varepsilon\mu_m\longrightarrow H_w
                   \longrightarrow H\times_V V_w\longrightarrow0 .
```
The difference of the two connecting classes for simultaneous lifts differing by $`\varepsilon u`$ in the second coordinate is $`\kappa_m(P_i)\cup_e u`$. A torus class $`k`$ in the first coordinate contributes $`w\cup k`$. Both identities follow by the same splitting calculation at order $`m`$, using the torsor of $`m`$-divisions of $`P_i`$. Match the projections as cocycles. For the global pair and each local one, the connecting class lives in $`H^2(\mu_m)`$. Summing invariants of the global class gives zero. Thus (6) is minus the sum of the connecting invariants of the chosen local pairs.

Away from $`M`$ these simultaneous lifts can be chosen with connecting invariant zero. If the local character is trivial take the constant lift. Otherwise use the unramified cyclic extension cutting it out. The normalized lift $`W`$ has order zero in the integral extension. After multiplying both arguments by a component-killing $`p`$-unit, the connected-model norm argument in the height note §3 supplies an integral preimage under norm. That proof applies verbatim in cyclic degree $`p^e`$ for $`e\le a`$, by Lang's theorem and residue trace on the successive congruence quotients. Corestrict the constant-coordinate Kummer lift of the preimage in $`H_w`$. This produces a pair lifting simultaneously, with the required local condition. At $`p`$ the finite Kummer condition over the unramified extension is the image of the ordinary plus line. Indeed the unit root $`-4\bmod11`$ does not become one after a degree of 11-power order, so the residual invariant and saturation argument of the transfer note §2 applies. Corestriction preserves the plus condition. Elsewhere the lifts are unramified. The component-killing multiplier is undone by its unit action in both variables. Matching the projections introduces no ambiguity at $`p`$ by absence of invariants. At the remaining places off $`M`$ a possible invariant zero-cochain contributes only an unramified cup product of degree two and hence zero.

At a strict place $`q\mid M`$, choose an integral lift $`W'_q`$ of the unique formal $`m`$-division point of $`bQ`$. Then
```math
z_q^*=W-[m]W'_q\in\mathbb Z_q^\times
```
in torus notation. Use that division point to make the projected local cocycle zero, simultaneously in $`Z`$ and the lifted trivialization. Equivalently, the local lift of the projected class is zero in this gauge, and $`Z`$ is represented by the Kummer class of $`z_q^*`$ in the torus. Thus the local invariant is
```math
{\rm inv}_q(w\cup\kappa_m z_q^*)=
          w(\operatorname{rec}_q z_q^*)=
                   -w_q(\operatorname{red}_q W).
```
Here $`W'_q`$ reduces into the torus, and multiplication by $`m`$ has zero character. The gauge change is simultaneous because both division choices project to the very same point. In particular there is no unrecorded boundary from $`H^0(\mathbb Q_q,V)`$ in the fiber product. This proves (5) after dividing (6) by $`b`$.

Testing the entries at all depths now gives the full matrix in $`J/J^2`$ in (4). Its determinant and (1) yield
```math
b^2\det C_M\big|_{X=0}
                               \equiv R_M\pmod{J^3}.                \tag{7}
```

## 4. Returning to the symbols

Use the unit of (6)–(7) in the integral comparison. Its augmentation in the above bases is $`(-1)^{\omega(M)}U_1(0)`$. Write $`e_p=(1-\alpha^{-1})^2`$, a $`p`$-unit. We obtain
```math
b^2\mathscr L_M(0)\equiv
          (-1)^{\omega(M)} U_1(0) R_M\pmod{J^3},\qquad
                            \mathscr L_M(0)\in J^2 .
```
In (3) of that note all the proper-divisor terms preserve augmentation powers, since each additive transfer is an inclusion followed by multiplication by a norm sum and a scalar. Induction on $`M`$, using the invertible stabilization factors of (2) there, gives $`\Theta_M\in J^2`$. The two stabilization factors have product $`e_p`$ in augmentation, and every extra $`u_q`$ is one there after setting $`X=0`$. Inversion acts as $`+1`$ on $`J^2/J^3`$. Thus $`\mathscr L_M(0)\equiv e_p A_M\bmod J^3`$. This proves (2) with
```math
c_{11}=U_1(0)/e_p .                   \tag{8}
```

If a further good prime $`q\nmid Mp`$ has $`q\not\equiv1\bmod p`$, its tame $`p`$-group is trivial. The raw projection law puts the new symbol in degree at least two, and the corrected projection law multiplies the leading coefficient by $`-h_q`$. The integral point regulator is multiplied by $`h_q`$ by the projection identity of the mixed-tests note §2, valid before reduction. This proves (2) for every $`M`$ stated in §1.

The single-prime witness at $`q=23`$ gives $`c_{11}\equiv2\bmod11`$. The stronger precision checks use (2) at individual tame primes of larger 11-power order. Neither exact equality of the analytic and algebraic ideals nor a succession of finitely many congruences settles the remaining unit in (8). The absolute real rank-two leading formula would still require a comparison with the archimedean period and regulator.

The companion calculation is in [`tame-border.cc`](../checks/tame-border.cc).

The companion calculation is in [`tame-border.py`](../checks/tame-border.py).
