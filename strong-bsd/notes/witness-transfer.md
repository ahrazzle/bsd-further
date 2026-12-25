# From one primitive Heegner moment to an integral unit comparison

Proof note. Assume the finite complex, duality, prime prescriptions and kernel arguments of [`leading-unit.md`](leading-unit.md) §§1–5. Keep $`E,K,p,\phi`$ fixed. Use compatible orientations and fixed support, allowing places with acyclic full local complex as in [`determinant-example.md`](determinant-example.md). A tuple always means a list of the individual tame characters there, each ramified only at its own split moving prime and trivial at the common nonacyclic fixed support. Old characters need not be trivial at one another's moving primes. When adding the control directions of §3 one can impose triviality at the entire current support. Put
```math
n(m,k)=m+\lfloor\log_p(k+2m)\rfloor,\qquad
  C_{m,k}=(\mathbb Z/p^m)[\mathbf u]/(\mathbf u)^{k+1}.
```
Depth at least $`n`$ means that each character has order at least $`p^n`$. Write $`Z_T,W_T`$ for the unnormalized weighted point class and signed Pfaffian column of tuple $`T`$, using the minimal Kummer model. Assume $`d`$ odd.

## A finite witness

Fix a strict drop
```math
\nu(k_0)<\nu(k_0-1),\qquad m_0=\nu(k_0)+1
```
with $`\nu(-1)=\infty`$. Suppose we can choose, at arbitrary depth away from any finite set, a tuple $`U`$ with $`W_U\ne0`$ over $`C_{m_0,k_0}`$. For $`k_0=h-1`$, where $`h=\max(d_+,d_-)`$, we have $`m_0=1`$ and this follows from §4 alone, including $`h=1`$. For other strict drops one can use §6 under its hypotheses.

Suppose **one** tuple $`A`$ of depth at least $`n(m_0,k_0)`$ has at least one actual moment through degree $`k_0`$ outside $`p^{m_0}E(H_A)`$, writing $`H_A`$ for its ring class field. Then, for every $`m\ge m_0`$, $`k\ge k_0`$ and every $`T`$ of depth at least $`n(m,k)`$,
```math
Z_T=g_TW_T\quad\text{in }C_{m,k}^d,
                    \qquad g_T\in C_{m,k}^\times.                 \tag{1}
```
No interpolation identity, assumption (B), or tower of lifts of the witness characters is used.

## Specialization of the two columns

Setting the new variables to zero in a larger tuple recovers the old complex by inflation. The extra local complexes and the corresponding unramified conditions are acyclic. The equivalence carries the conjugate compact cup pairing to the old one up to homotopy, by naturality of cup, restriction and the sum of local invariants. In the compact cone the new unramified local cup factors through the unramified scalar complex, whose degree-two invariant is zero. One can also choose the same derived comparison before and after minimal cancellation. This uses the pairing of §2, not an arbitrary change of the self-duality.

Here is the coordinate check, valid even with nontrivial Smith blocks and nilpotents. Write $`F=(D,B)`$ for a comparison from the old minimal model to the specialized new one in degrees one and two, so $`BJ=J'D`$. Its components are invertible by reduction modulo the maximal ideal. For the standard pairings the adjoint is $`F^\dagger=(B^{\mathsf t},D^{\mathsf t})`$. Set $`S=F^\dagger F`$. It is self-adjoint, homotopic to identity and hence identity modulo the maximal ideal. Replace $`F`$ by $`F S^{-1/2}`$. The finite binomial polynomial exists because $`2`$ is invertible and the maximal ideal is nilpotent. The change is null-homotopic since the correction is a multiple of $`S-1`$ by a chain map. Now $`B=D^{-\mathsf t}`$, whence $`J=D^{\mathsf t}J'D`$. The polynomial congruence identity for the signed Pfaffian column gives
```math
W(J')=(\det D)^{-1}D\,W(J).
```
In degree one there are no boundaries. The specialized point class is $`uD Z`$ for a unit $`u`$, by the trace factors of §5 and Kummer injectivity. Each extra split prime contributes $`a_q-\chi(\mathrm{Fr}_q)-\chi(\mathrm{Fr}_q)^{-1}`$ with nonzero residue $`a_q-2`$, and changing the orbit origin contributes a group-like unit. Thus specialization preserves a unit multiple relation and preserves nonvanishing of either old column. The same argument works for reduction in precision or degree, with no trace factors.

## Proof of (1)

Choose a fresh $`U`$ avoiding both $`A`$ and $`T`$, of depth at least $`n(m,k)`$ with $`W_U\ne0`$ at the witness precision. Join $`A`$ and $`U`$ at the low precision $`(m_0,k_0)`$, enlarging by the controls of §§3–4. In the enlarged model $`Z=gW`$ over $`C_{m_0,k_0}`$ by the two-degree loss argument, which starts with degree $`k_0+2m_0`$. Every coefficient of $`W`$ below degree $`k_0`$ vanishes at this precision, and every remaining coefficient is divisible by $`p^{m_0-1}`$. Consequently any nonunit $`g`$ kills $`W`$. The projection to $`A`$ is nonzero for $`Z`$ by the witness and §5, forcing $`g`$ to be a unit. Projecting instead to $`U`$ gives $`Z_U\ne0`$ at the low precision.

Discard $`A`$. Join $`U`$ to $`T`$ at $`(m,k)`$ with fresh control primes. The same kernel argument again gives a multiplier. Projecting to $`U`$ at $`(m_0,k_0)`$ forces its constant residue to be nonzero. Projecting to $`T`$ at $`(m,k)`$ proves (1). This two-stage construction permits primes common to $`A`$ and $`T`$, even with unrelated character choices there. It avoids lifting a fixed shallow prime to arbitrarily high order. All joins use independent coordinates by inertia.

## Consequences and limits

For any compatible marked limit as in §7, with $`R=\mathbb Z_p[[\mathbf u]]`$, (1) implies $`Z=gW`$ for $`g\in R^\times`$. The unit solution sets at finite precision lift to closed subsets of the compact $`R^\times`$ with the finite intersection property. One can increase both $`m`$ and $`k`$ to handle a finite collection of congruences. If $`W=0`$ this only asserts $`Z=0`$. Otherwise the multiplier is unique. Specializations by continuous local substitutions preserve a unit relation.

When $`c_E\prod_\ell c_\ell(E)`$ is a $`p`$-unit, this proves the scalar assertion (6) of §7 on these tame slices. With its marked localization and interpolation hypotheses and determinant calculation one obtains the corresponding bounded comparison **on the slice with the genuine anticyclotomic variable set to zero**. Indeed the Haar equalities and (7) then give the unit relation directly after substitution, including when both series vanish. Under §6's hypotheses and retaining its tests this gives $`b_k=\nu(k)`$. The conductor-1088 example has $`d_+=2,d_-=1,p=5`$ and $`k_0=1,m_0=1,n(m_0,k_0)=1`$, exactly a witness for (1), conditional on the finite arguments there. This does not prove a comparison in the genuine variable, establish interpolation, or compute a complex leading coefficient.

Even without a witness, projection from an enlarged tuple gives $`Z_T=g_TW_T`$ with $`g_T`$ integral at every allowed precision. Compactness gives an integral multiplier in a compatible limit. Integrality alone supplies no primitivity. For example, replacing a modular parametrization by its multiple by $`p`$ preserves the homogeneous trace relations and multiplies every $`Z_T`$ by $`p`$. A normalization must enter any argument that fixes its valuation. An additional nonzero moment on a plateau of $`\nu`$ can come from a positive-degree coefficient of the multiplier. For instance $`W=(x,y,0)^{\mathsf t}`$ is the signed column for an alternating matrix of size three with entries $`J_{23}=x,J_{13}=-y,J_{12}=0`$. The multiplier $`x`$ gives nonzero degree two but has zero constant term. Likewise a constant coefficient of valuation $`e>0`$ does not suffice to put a series in $`p^e R^\times`$, as $`p^e+x`$ shows. These are limits of scalar reasoning, not counterexamples to the arithmetic prediction. Relations between different quadratic twists would require a comparison of their distinct Kummer modules and classes.

## A common leading valuation without a witness

Under §6 put $`k_*=r-1`$, $`v=\nu(k_*)`$. All lower coefficients of $`W`$ vanish integrally. For any $`m>v`$ take tuples of depth at least $`n(m,k_*)`$ whose $`W`$ through $`k_*`$ has content exactly $`v`$. For such a tuple let $`b_T(m)`$ be the minimum point divisibility through $`k_*`$, truncated at $`m`$. Then
```math
b_T(m)=\min(m,v+e)
```
with one $`e\in\mathbb Z_{\ge0}\cup\{\infty\}`$ independent of $`m,T`$. Indeed any two disjoint tuples admit an enlarged model with a common multiplier $`g`$. On projection only $`g(0)`$ acts in degree $`k_*`$, and the comparison matrices and trace factors are units or invertible. Thus both truncated contents equal $`\min(m,v+v_p(g(0)))`$, using §5 to identify vector and point divisibility. If the tuples overlap, compare both to a third disjoint sharp tuple from §6. Higher precision tuples remain sharp at lower precision, proving compatibility of the truncated values. This supplies a common leading valuation but leaves its value open without a witness or another normalization.
