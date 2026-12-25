# A ramified cubic with a new group of order nine

Let
```math
E:y^2=x(x-10)(x-17),\qquad D=793=13\cdot61,\qquad
  A=E^D:\ y^2=x(x-10D)(x-17D).
```
Let $`F`$ be the cyclic cubic in $`\mathbb Q(\mu_{19})`$. Use the total real period, the period over $`F`$ including the inverse square root of the absolute discriminant, and the ordinary finite component numbers.

**Proposed result.** With the rational rank-zero formula, the integral period inputs for $`E`$, and the proposed integral Kato comparisons of [`prime-selmer.md`](prime-selmer.md) and [`prime-selmer-local.md`](prime-selmer-local.md), one obtains
```math
\begin{aligned}
     A(F)&=A(\mathbb Q)=(\mathbb Z/2)^2,\\
     \mathrm{Ш}(A/\mathbb Q)&\simeq(\mathbb Z/2)^2,\qquad
     \mathrm{Ш}(A/F)\simeq(\mathbb Z/6)^2,\\
     \frac{L(A/F,1)\,\#A(F)_{\rm tors}^2}
               {\Omega_{A,F}\prod_{v\nmid\infty}c_v(A/F)}
          &=36=\#\mathrm{Ш}(A/F).                                         \tag{1}
 \end{aligned}
```
Both ranks over $`F`$ are zero. On the new three-primary part a generator of $`\operatorname{Gal}(F/\mathbb Q)`$ acts by a single Jordan block of length two.

The point-count hypothesis of the cyclic argument in [`prime-selmer-fields.md`](prime-selmer-fields.md) fails here. The missing local condition gives both a lower bound and a bounded loss in the opposite direction. This note uses the integral character estimates as inputs for review, and does not assume the formula over $`F`$.

## 1. Half sums and periods

Write $`\eta=(D/\cdot)`$ and choose the order-three character $`\chi`$ modulo 19 with $`\bar\chi(2)=\zeta=\zeta_3`$. Both characters are even. For $`\rho=\eta,\chi\eta,\bar\chi\eta`$ let $`m_\rho`$ be the primitive conductor, and use the real symbols $`I(a/m)`$ of [`prime-selmer-exact.md`](prime-selmer-exact.md) §1 for the original curve $`E`$, normalized by its connected period. The half sum is
```math
C_\rho=\sum_{\substack{1\le a<m_\rho/2\\(a,m_\rho)=1}}
                            \bar\rho(a)I(a/m_\rho)
              =\frac{\tau(\bar\rho)L(E,\rho,1)}{\Omega_E}.
```
The integral symbols use the certificate in [`cassels-period-proof.md`](cassels-period-proof.md). The finite evaluations are
```math
C_\eta=64,\qquad C_{\chi\eta}
                         =126+132\zeta+126\zeta^2=6\zeta .            \tag{2}
```
The last three entries sum the $`\eta`$-weighted symbols in the three logarithm classes modulo 19, at denominator $`15067`$. They sum to $`384=(a_{19}-2\eta(19))64`$, since $`a_{19}=4`$ and $`\eta(19)=-1`$.

The twist is locally trivial at 2 and 7, by $`D\equiv1\bmod8`$ and $`(D/7)=1`$. At 5 and 17 it is unramified, retaining type $`I_2`$ and component number two. At 13 and 61 the ramified quadratic twist of good reduction gives type $`I_0^*`$ with component number four by full rational two-torsion. The differential scaling gives $`\Omega_A=\Omega_E/\sqrt D`$, exactly as in [`tame-triples.md`](tame-triples.md), using minimality also under unramified twists at the old primes. Consequently
```math
\frac{L(A,1)}{\Omega_A}=64,\qquad
 \prod_{v\nmid\infty}c_v(A/\mathbb Q)=2^4\cdot4^2=256.
```
There is no rational point of order four. At each root of the cubic the two differences from the other roots would both have to be squares for the corresponding torsion point to be a double. This fails by signs or by the prime 13. The rational two-torsion implies that all higher two-division fields have two-power degree, so the two-primary torsion cannot grow over $`F`$. At every odd prime the full-image argument of [`tame-triples.md`](tame-triples.md) §9 excludes torsion over any abelian extension. The rational rank-zero formula of the October 7 low-corank preprint, with [the forward analytic rank-zero theorem](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/02-classical.tex#L57-L67), now gives rank zero and
```math
\#\mathrm{Ш}(A/\mathbb Q)=64\cdot16/256=4.
```

At 19 the curve $`A`$ is good and $`\#A(\mathbb F_{19})=24`$. The prime 19 is totally ramified in $`F`$. Of the bad primes, 7 splits completely and the others are inert, by testing sixth powers modulo 19. The component product therefore gains $`2^2`$, and the minimal differential remains minimal. The discriminant is $`19^2`$, so the period ratio is $`\Omega_{A,F}/\Omega_A=\Omega_A^2/19`$. By (2), Artin factorization and inverse Gauss sum pairing give
```math
\frac{L(A/F,1)}{\Omega_{A,F}}=64\cdot36.
```
This gives analytic rank zero and the left-hand side of (1), with rank-zero regulator one once the algebraic rank is checked.

## 2. A local class giving a lower bound

Write $`q=19`$, $`v\mid q`$ in $`F`$, and $`G=\operatorname{Gal}(F/\mathbb Q)`$. The extension $`F_v/\mathbb Q_q`$ is totally ramified cyclic of degree three. The norm on the reduction of the good elliptic curve is multiplication by three since the residue action is trivial. Every rational formal point is a norm because multiplication by three on the formal group is invertible. Thus
```math
A(\mathbb Q_q)/N A(F_v)
                    \simeq A(\mathbb F_q)/3 A(\mathbb F_q)
                    \simeq \mathbb Z/3 .
```
By local Tate duality the kernel of restriction on local Weil–Châtelet groups has order three and is killed by three.

The base group $`\operatorname{Sel}_3(A/\mathbb Q)`$ is zero by §1. The Poitou–Tate sequence for $`A[3]`$, with self-dual Kummer conditions, gives surjectivity of
```math
H^1(\mathbb Q,A[3])\longrightarrow
                 \bigoplus_u H^1(\mathbb Q_u,A)[3].
```
Indeed the cokernel injects into the dual of that Selmer group. Choose a preimage of a nonzero element of the local kernel at $`q`$, with every other local entry zero. Its image in $`H^1(\mathbb Q,A)[3]`$ is nonzero. To restrict this class we first use the independent rank conclusion of §3. The kernel on Weil–Châtelet groups is $`H^1(G,A(F))`$. Once $`A(F)=A[2]`$ is known, $`H^1(G,A(F))=0`$ by coprimality. The restricted class is then a nonzero member of $`\mathrm{Ш}(A/F)[3]^G`$.

## 3. The loss in the integral upper bound

Let $`S_F=\operatorname{Sel}_{3^\infty}(A/F)`$, $`W=A[3^\infty]`$, $`\mathcal O=\mathbb Z_3[\zeta]`$ and $`\pi=\zeta-1`$. With diagonal action the first cyclic projection sequence of [`prime-selmer-fields.md`](prime-selmer-fields.md) is
```math
0\longrightarrow W^\dagger
           \longrightarrow W\otimes_{\mathbb Z_3}\mathbb Z_3[G]
           \longrightarrow W\longrightarrow0,\qquad
       W^\dagger=W\otimes_{\mathbb Z_3}\mathcal O(\bar\chi).
```
Here the integral lattice kernel is the augmentation ideal generated by a generator minus one with annihilator the group norm. The quotient map corresponds under Shapiro to corestriction. The global $`H^0`$ of $`W`$ vanishes and the base three-primary Selmer group is zero. Thus every class of $`S_F`$ has a unique global lift in $`H^1(\mathbb Q,W^\dagger)`$, giving an injection.

Outside $`3,q`$ this lift is unramified, since the class on the middle term is locally zero and the sequence splits on inertia. At 3 it satisfies the finite condition by the integral local comparison of [`prime-selmer-fields.md`](prime-selmer-fields.md) §1. Its hypotheses at 3 hold since $`A`$ has good reduction, the extension there is unramified, and the geometric component numbers are powers of two. That local step handles the unramified degree three without assuming division by three in the lattice.

At $`q`$, the middle-term class is locally zero by the Kummer condition on divisible coefficients away from 3. The lift therefore has localization in the image of the local connecting map from $`H^0(\mathbb Q_q,W)`$. This image is a quotient of
```math
A(\mathbb Q_q)[3^\infty]/3 A(\mathbb Q_q)[3^\infty]
                           \simeq\mathbb Z/3 .
```
Indeed an invariant vector tensored with the sum of the three elements of $`G`$ maps to three times that vector. The group before reduction modulo three has order three by good reduction and the point count 24. This bounds by three the index of the subgroup of lifts locally zero at $`q`$. Such lifts belong to Kato's twisted Selmer group, even without using that its local condition at $`q`$ may allow more than zero.

The character value for $`A`$ in the integral estimate is
```math
\Theta_\chi=\frac{\tau(\bar\chi)L(A,\chi,1)}{\Omega_A/2}
                  =2\chi(D)\eta(19)C_{\chi\eta},\qquad
                    v_\pi(\Theta_\chi)=2.
```
This uses coprime Gauss sum factorization as in [`tame-triples.md`](tame-triples.md) §9. By [`prime-selmer-local.md`](prime-selmer-local.md) (1), whose **base** bound imposes no point-count restriction at $`q`$, the twisted Selmer group has length at most two over $`\mathcal O`$, hence order at most nine. We conclude
```math
\#S_F\le 3\cdot9 .
```
This proves rank zero over $`F`$ and gives $`A(F)=A[2]`$ by §1. Now $`S_F=\mathrm{Ш}(A/F)[3^\infty]`$ is finite. Its perfect alternating pairing makes its order a square, so the upper bound improves to nine. The nonzero element of §2 and the same pairing give order exactly nine and group $`(\mathbb Z/3)^2`$.

For the action, inflation–restriction identifies $`H^1(\mathbb Q,A)`$ with $`H^1(F,A)^G`$ since $`H^i(G,A(F))=0`$ for $`i=1,2`$. At every unramified place the local restriction kernel on three-primary Weil–Châtelet classes is zero. This follows from $`H^1`$ vanishing for the connected integral model over an unramified extension, by Lang on the reduction and trace on the successive congruence quotients, and from the prime-to-three component orders, as in [`tame-towers.md`](tame-towers.md) §1. Infinity has no odd-primary obstruction. Thus the invariant three-primary Sha injects into the single local kernel in §2 since the corresponding base Sha is zero. The invariant line has order three, as asserted.

## 4. The other primes

For every odd coefficient prime $`\ell\ne3`$, use the nonconstant character comparison of [`prime-selmer-exact.md`](prime-selmer-exact.md) §4 and [`tame-triples.md`](tame-triples.md) §9. The restriction to invariants is an isomorphism on the base $`\ell`$-primary group by averaging. Both nonconstant values are $`\ell`$-units by (2), so all nonconstant summands vanish. To specify the local checks, at 19 the curve is good and the ramified character is nontrivial of order three, strictly smaller than $`19-1`$. Thus the ramified logarithm argument there applies even though the twist is nonsquare at 19. At $`\ell=13,61`$ the curve is additive, the local character field is unramified, and the twist becomes the original good curve over an extension of ramification degree two less than $`\ell-1`$. The additive extension of the local bound in [`tame-triples.md`](tame-triples.md) §9 applies. At all other odd primes the good or multiplicative argument applies.

For the two-primary part let $`e`$ project off the $`G`$-invariants. We use the two-descent of [`prime-selmer-exact.md`](prime-selmer-exact.md) §2 at conductor 19 and degree three, giving $`e\operatorname{Sel}_2(E/F)=0`$. In this field the class number is one already by the Minkowski bound $`2\cdot19/9<5`$ and inertness of 2 and 3. For the signature check the three real embeddings of the norm of $`\zeta_{19}+\zeta_{19}^{-1}`$ have signs $`+,-,+`$, in the order $`1,2,4`$. Its conjugates thus realize every sign pattern.

The corresponding projection of $`\operatorname{Sel}_2(A/F)`$ is unchanged. At 2 and 7 and infinity the twists are locally isomorphic and the isomorphism is the canonical identification on two-torsion. At 5, 17, 13 and 61 the extension has one unramified place of odd degree. Its local $`H^1`$ on rational two-torsion is entirely invariant, since a rational uniformizer and nonsquare residue unit generate the local squareclasses. At the remaining good odd places the common local condition is unramified. This proves equality on the projected Selmer groups, just as in [`tame-triples.md`](tame-triples.md) §6. Thus no nonconstant part can occur in two-primary Sha, since any nonzero such part would contain a nonzero element of order two. Restriction identifies the invariant group with the rational one by averaging. It has order four and is $`(\mathbb Z/2)^2`$ by the alternating pairing. This completes (1).

The finite checks use the period table and the reverse path of [`prime-selmer.py`](../checks/prime-selmer.py). Run from the checks directory.

```sh
python3 -B tame-ramified.py
```

They verify the half sums, residue tests, two point counts and unit signatures, independently of the cohomological proof.

The companion calculation is in [`tame-ramified.py`](../checks/tame-ramified.py).
