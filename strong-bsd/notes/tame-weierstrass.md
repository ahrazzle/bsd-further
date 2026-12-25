# From separate character divisibilities to one integral determinant

A comparison up to a different unit at each character need not give a comparison in a group ring. Here the cyclotomic variable supplies a division algorithm before that variable is set to zero. The result is a single unit in a possibly nonnormal ring, even when some of the primes in the tame level have local $`p`$-torsion.

We work with $`E:y^2=x(x-10)(x-17)`$, $`N=19040`$, $`p=11`$, $`T=T_p E`$. Let $`M`$ be any squarefree integer supported at good primes $`q\ne p`$ with $`q\equiv1\bmod p`$. Use the full $`p`$-power part $`G`$ of $`(\mathbb Z/M)^\times`$. Put
```math
R_0=\mathbb Z_p[G],\qquad R=R_0[[\Gamma]],\qquad
 \Gamma=1+p\mathbb Z_p,\qquad \Lambda=\mathbb Z_p[[\Gamma]].
```
Write $`\Gamma`$ multiplicatively and identify its completed ring with a power series ring by $`1+X=[\langle2\rangle^{-1}]`$ as in [`tame-transfer.md`](tame-transfer.md). Use the order of vanishing and the **characterwise divisibility** in §§1–4 there as inputs. In particular they include a proposed application of Kato's integral bound. We give the argument with those dependencies explicit. No implication from an equality at one complex value to an equality of Iwasawa ideals is assumed.

## 1. Integral division

Let $`P`$ be any finite abelian $`p`$-group, $`A=\mathbb Z_p[P]`$, $`\mathfrak m=(p,\{g-1:g\in P\})`$. This is a complete Noetherian local ring, since the augmentation ideal modulo $`p`$ is nilpotent. Suppose $`D,L\in A[[X]]`$, $`\bar D\ne0`$ over $`A/\mathfrak m`$, and
```math
D_\chi\mid L_\chi\qquad\text{in }O_\chi[[X]]
                                                                    \tag{1}
```
for all characters of $`P`$, including the trivial one. The rings $`O_\chi`$ can be any finite extensions of the $`p`$-adic integers containing the character values. Then
```math
L=DU,\qquad U\in A[[X]].
```
If $`\bar D,\bar L`$ have the same finite order in $`X`$, then $`U`$ is a unit.

Indeed prepare $`D`$ into a unit times a monic distinguished polynomial of degree $`\operatorname{ord}_X\bar D`$ and divide $`L`$ by that polynomial in $`A[[X]]`$. The reduction of every character is trivial. Thus the polynomial stays distinguished of exactly the same degree at every character. The specialized remainder is zero by uniqueness of division and (1). Each coefficient of the original remainder is zero since evaluation at all characters is injective after inverting $`p`$ and $`A`$ has no $`p`$-torsion. The unit assertion follows by reduction to the residue field. Monicity also gives uniqueness of $`U`$.

In particular, a scalar at the augmentation cannot be changed independently on different character lines. This conclusion would fail for an arbitrary list of units after deleting the variable $`X`$. No division by $`\#P`$ occurs in the integral ring.

## 2. The analytic element with Euler factors

For $`d\mid M`$ let $`G_d`$ be the corresponding tame quotient, and let $`\mathbf a_d`$ denote the image of a unit $`a`$ in $`G_d`$. For $`p\nmid a`$ use the notation $`\langle a\rangle`$ for its principal-unit part. Use the real primitive $`F_E`$ and connected period $`\omega_E`$ of [`prime-selmer.md`](prime-selmer.md). Put $`k_m(a)=\Re F_E(a/m)/\omega_E`$, which is integral for these denominators by [`cassels-period-proof.md`](cassels-period-proof.md). Here $`F_E(0)=0`$. Write
```math
\theta_d=\sum_{a\bmod d}^{*} k_d(a)[\mathbf a_d]^{-1},
              \qquad\theta_1=0 .
```
This convention inverts the tame group elements in the plane note. On degree two this has no effect.

Take the normalized ordinary series $`L_d\in\mathbb Z_p[G_d][[\Gamma]]`$ at once for the whole group. Namely in §1 of the transfer note replace $`\bar\chi(a)`$ by $`[\mathbf a_d]^{-1}`$. At finite cyclotomic level $`n`$ the sum before stabilization uses modulus $`dp^{n+1}`$ and includes $`[\langle a\rangle^{-1}]`$. With $`\alpha`$ the unit root of $`Z^2-a_p Z+p`$, multiply the sum minus $`\alpha^{-1}`$ times the additive transfer of the previous one by $`\alpha^{-(n+1)}`$. These expressions for $`n\ge1`$ are compatible by the Hecke identity. In particular
```math
L_d(0)=
              (1-\alpha^{-1}[\mathbf p_d])
              (1-\alpha^{-1}[\mathbf p_d]^{-1})\,\theta_d.           \tag{2}
```
Indeed the projection of the sum at modulus $`dp`$ is $`(a_p-[\mathbf p_d]-[\mathbf p_d]^{-1})\theta_d`$, and the next Hecke relation has correction $`(p-1)\theta_d`$.

For $`q\mid M`$ write $`u_q=[\mathbf q_{M/q}][\langle q\rangle]`$, using the inclusion with trivial $`q`$-coordinate. Let $`\nu_{d,M}`$ be the additive sum of the lifts in the **full unit groups**, projected to the tame quotients. Thus for each missing $`q`$ multiply the sum over its $`p`$-group by $`(q-1)/\#G_q`$. Define
```math
\mathscr L_M=\sum_{d\mid M}(-1)^{\omega(M/d)}
        \left(\prod_{q\mid M/d}u_q\right)\nu_{d,M} L_d\in R .          \tag{3}
```
Here $`\omega(m)`$ counts distinct prime factors. For any character $`\chi`$ of $`G`$ with primitive conductor $`d_0`$, write $`L_\chi`$ for the series at that primitive conductor, and $`u_{q,\chi}`$ for the specialized unit. Then
```math
\mathscr L_{M,\chi}
       = L_\chi\prod_{q\mid M/d_0}
                  (a_q-u_{q,\chi}^{-1}-q u_{q,\chi}).                \tag{4}
```
To verify this, only terms with $`d_0\mid d`$ survive. The raw projection removing $`q`$ contributes $`a_q-u_q^{-1}-u_q`$ by the good Hecke relation. This holds at each cyclotomic level and commutes with stabilization. The correction contributes $`-(q-1)u_q`$. The factor $`u_q`$ in (3) matters for (4) over the integers. Reducing modulo a uniformizer would conceal its effect.

## 3. A complex with the same local factors

Let $`\Psi`$ be the tautological character of the tame and cyclotomic groups. Its value on arithmetic Frobenius away from $`Mp`$ is $`[\mathbf l_M][\langle l\rangle]`$ at $`l`$. Use the compact coefficient $`\mathbb T=T\otimes R(\Psi)`$. This is the convention giving inverse group action on Iwasawa cohomology under Shapiro, as in §2 of the transfer note. Write $`C_M`$ for the compact Selmer complex with the following local conditions.

* At $`p`$ take the ordinary submodule $`\mathbb T^+`$.
* At $`q\mid M`$ use the zero local complex, even at specializations where the character becomes unramified.
* At every other finite prime away from $`p`$ use unramified cochains, with inertia-invariant coefficients.

Explicitly this is the homotopy fiber of global cochains unramified outside $`NMp`$, together with the indicated local condition complexes at these primes, mapping by restriction minus inclusion to the full local cochains. The archimedean Tate term is zero at odd $`p`$. At good primes outside the set one may enlarge the set with the unramified condition by excision. The zero complex at the varying primes is essential. Inertia invariants there need not commute with reduction to one character.

We use the usual finiteness, perfectness, base change and Poitou–Tate duality of continuous Galois cochain complexes. Here are details of the applications that bear on the calculation. The global and local coefficients are free of finite rank over $`R`$ and the ordinary sequence is split over the coefficient ring. At fixed bad primes the variable twist is unramified, so taking inertia invariants gives the fixed free invariant lattice tensored with $`R`$. The unramified complexes there are two-term free complexes. At $`q\mid M`$ there is no invariant lattice to base change. For the global and full local cochains one can first take finite free coefficient quotients over the finite layers, or use continuous cochains. In the latter description the cochains with values in a free compact module reduce to those for each finite coefficient quotient. The usual perfect complex theorem uses finite residual cohomology and finite $`p`$-cohomological dimension. Equivalently, lift a basis of the last residual cohomology, take a cone, and continue down the degrees, with derived completeness and Nakayama; free cochain resolutions give the coefficient change. These arguments require no regularity of $`R`$. This gives a perfect complex and derived specialization to the same local conditions. The unramified conditions on the **compact** coefficients use the compact inertia invariants. At the fixed bad primes the $`p`$-unit component hypothesis also gives the usual residual conditions.

At the residue field of $`R`$, global invariants of $`E[p]`$ vanish, as do those of the Tate dual. The local condition complexes in degree zero inject into the full local ones. Thus degree zero vanishes, and degree three vanishes by duality with the degree-zero group for the orthogonal conditions. The residual Euler characteristic is zero. For instance start with the ordinary complex with no extra strict places, for which the residual Kummer conditions are self-dual. Removing the unramified complexes at $`q\mid M`$ changes the Euler characteristic by zero. Thus a minimal free model for $`C_M`$ has a single **square** differential from degree one to degree two. Denote its determinant in chosen bases by $`D_M`$.

At a tame character of primitive conductor $`d_0`$, the specialized complex is the compact complex in §4 of the transfer note with additional zero conditions at $`q\mid M/d_0`$. At $`q\mid d_0`$ nontrivial scalar inertia has no invariant vector on the compact lattice, even for a local character whose order is smaller than the global order. At $`q\mid M/d_0`$ the omitted unramified complex is
```math
[\,T\otimes O_\chi[[\Gamma]]
             \xrightarrow{\ u_{q,\chi}\Phi_q-1\ }
                           T\otimes O_\chi[[\Gamma]]\,]
                       \quad\text{in degrees }0,1 ,
```
with $`\Phi_q`$ arithmetic Frobenius on $`T`$. Its determinant is
```math
1-a_q u_{q,\chi}+q u_{q,\chi}^2
           =-u_{q,\chi}(a_q-u_{q,\chi}^{-1}-q u_{q,\chi}).
```
The fiber adds this determinant as a factor. This follows directly by writing the map to the unramified complexes and its two-term cone. It also follows by the exact triangle for imposing the stricter conditions. Hence (4) and the divisibility $`d_\chi^{\rm prim}\mid L_\chi`$ of the transfer note imply
```math
D_{M,\chi}\mid\mathscr L_{M,\chi}
                          \quad\text{in }O_\chi[[\Gamma]]             \tag{5}
```
for every character, where $`d_\chi^{\rm prim}`$ denotes the determinant before adding the zero conditions.

## 4. The common unit

Take the trivial tame character. The primitive complex here is just $`C_1`$ over $`\Lambda`$. At the residual point its degree-one group has dimension two, by the rank and the vanishing of the rational 11-primary group. Equivalently, the two independent point classes give at least two dimensions and the upper bound below forces equality. The ordinary condition at 11 is Kummer by nonanomalous good ordinary reduction. At the other primes use the $`p`$-unit geometric component numbers. Thus the determinant of the minimal model over $`\Lambda`$ has order at least two in $`X`$ modulo $`p`$. It divides $`L_1`$, whose reduction has order exactly two by the coefficient at denominator 121 in the transfer note. Consequently $`D_1\bmod p`$ has order two and $`L_1/D_1`$ is a unit.

Each additional local factor for the trivial tame character has nonzero reduction as a series. Indeed $`q\equiv1\bmod p`$, and if $`a_q\equiv2\bmod p`$ then the reduction is a unit times $`([\langle q\rangle]-1)^2`$, nonzero since $`\langle q\rangle\ne1`$. In the other cases the constant term is a unit. Thus $`D_M,\mathscr L_M`$ reduce modulo the maximal ideal of $`R_0`$ to series of the **same finite order**. By (5) and §1,
```math
\mathscr L_M=U_M D_M,\qquad U_M\in R^\times.   \tag{6}
```
This reasoning needs only the characteristic divisibility for each primitive character. It does not require an integral equivariant main conjecture as another input.

Choose bases compatibly at the trivial tame character as follows. Use a fixed matrix for $`C_1`$. At the trivial tame character take the two-term cone with the local maps $`\Phi_q[\langle q\rangle]-1`$ in full rank two. Its degree-one terms are those of $`C_1`$ followed by all local degree-zero terms, and similarly in degree two. The matrix has the base differential at upper left, zero at upper right, local restriction at lower left and minus the local differentials at lower right. This cone model may be used after lifting to $`R`$. Indeed over the local ring $`\Lambda`$ remove the contractible unit blocks from the cone, identify the resulting minimal complex with the specialized minimal complex, and add back the same identity blocks over $`R`$. The two changes of bases lift since the rings are local and $`R\to\Lambda`$ is split. Use the resulting determinant for (6).

With this choice there is an **exact** specialization, including the sign,
```math
U_M\big|_{G=1}=U_1
                   \prod_{q\mid M}(-[\langle q\rangle]^{-1}).          \tag{7}
```
Indeed the local modules have rank two and the sign of their negative differential does not change their determinant. Cancel the determinants in the domain $`\Lambda`$ by (4). In particular after also setting $`X=0`$, the scalar is $`(-1)^{\omega(M)}U_1(0)`$ in $`\mathbb Z_p^\times`$. Its meaning depends on the base determinant bases. The point normalization and the integral passage to the first nonzero term are given in [`tame-border.md`](tame-border.md).

This method preserves a common $`p`$-adic unit. Even when the leading determinant has a nonzero reduction it does not supply a real leading coefficient or prove that the unit equals a specific rational number.
