# Comparing two higher pairings by one twisted cup

Calculation. This gives a proposed replacement for the quadratic-field Selmer corestriction in [`cassels-higher.md`](cassels-higher.md) (6). The computation uses one Selmer lift on each of two rational curves and a global primitive with twisted scalar coefficients. In particular the comparison below is not a formula in central values alone. The points needing review include the local normalizations in §3 and the application of the cohomological pairing in §4.

## 1. Setup

Take $`A/\mathbb Q`$ with $`M=A[2]`$ of image $`S_3`$. Let $`n=2^k,\ k\ge1`$, $`T=A[n]`$, and $`B=A^{(D)}`$ for a positive squarefree $`D>1`$. Use the geometric identification so $`B[n]=T^\chi`$, the twist of $`T`$ by the quadratic sign $`\chi`$ of $`D`$. Impose these conditions.

* The primes $`p\mid D`$ are good for $`A`$, are $`1\bmod 2n`$, and are $`1\bmod8`$. Their Frobenius on $`M`$ is a transposition or a three-cycle.
* At every bad prime of $`A`$ the twist is split, except possibly at one odd multiplicative prime $`p_0`$ with odd valuation of the minimal discriminant. At $`p_0`$ allow the unramified nonsplit twist.

Write $`V_k(A),B_{k,A}`$ for the space and pairing of [`cassels-higher.md`](cassels-higher.md) §1, and similarly for $`B`$. For $`x,y\in V_k(A)\cap V_k(B)`$, choose cocycles
```math
X\in\operatorname{Sel}_n(A),\qquad
          Y'\in\operatorname{Sel}_n(B)
```
lifting $`x,y`$ respectively. A Selmer cocycle here means a representative of the indicated class. Use the common Weil pairing to form $`X\cup Y'`$ in $`\mu_n^\chi`$, in additive notation. Take a normalized continuous scalar 1-cochain satisfying
```math
d_\chi\epsilon=X\cup Y'.                    \tag{1}
```
We specify its local normalizations in §3. For $`p\mid D`$ choose $`b_p\in T^\chi`$ with $`Y'=d_\chi b_p`$ locally and choose an arithmetic Frobenius lift $`F_p`$ with $`\chi(F_p)=1`$. Such lifts exist since the character ramifies. Write $`j:\mu_2\to\mathbb F_2`$ for the additive identification.

The proposed formula is
```math
\boxed{\displaystyle
 B_{k,A}(x,y)+B_{k,B}(x,y)
   =\sum_{p\mid D}j\!\left(\epsilon(F_p)
                  +\langle X(F_p),F_p b_p\rangle_n\right).}       \tag{2}
```
The **sum inside** $`j`$ belongs to $`\mu_2`$. Individual terms need not. A single summand may depend on the choice of global primitive. No independence of the summands is required.

## 2. Existence and local data

At each place split by $`\chi`$, the cup in (1) vanishes in local cohomology by Kummer isotropy. At a nonsplit place the map from $`H^2(\mu_n^\chi)`$ to $`H^2(\mu_2)`$ induced by raising to the $`n/2`$ power is injective. Indeed its local Tate dual includes $`\mathbb Z/2`$ as all the invariants of $`(\mathbb Z/n)^\chi`$. The projected cup is the ordinary $`x\cup y`$, locally zero since both belong to $`\operatorname{Sel}_2(A)`$.

The local-global kernel in degree two for $`\mu_n^\chi`$ vanishes by finite Poitou–Tate duality. Its dual is the locally trivial subgroup of $`H^1(\mathbb Q,(\mathbb Z/n)^\chi)`$, which is zero. Over the quadratic field of $`\chi`$ such a class is a locally trivial homomorphism and hence zero by Chebotarev. The remaining inflated class from the group of order two is detected at any nonsplit place by inflation-restriction. This proves existence in (1).

At $`p\mid D`$, both $`x`$ and $`y`$ are locally zero, since the two mod-two Kummer conditions are transverse by the norm argument in [`double-theta.md`](double-theta.md) §1. Moreover $`B(\mathbb Q_p)[2^\infty]`$ is killed by two. Indeed inertia acts through a sign with nontrivial value on the entire two-power torsion of the twist, by good reduction of $`A`$. The local group modulo its open pro-$`p`$ subgroup is finite. Therefore $`B(\mathbb Q_p)/nB(\mathbb Q_p)\to B(\mathbb Q_p)/2B(\mathbb Q_p)`$ is an isomorphism. The class of $`Y'`$ is locally zero and $`b_p`$ exists. The parenthesis cochain
```math
z_p=\epsilon+X\cup b_p                 \tag{3}
```
is a cocycle in $`\mu_n^\chi`$ by (1) and the cup differential rule. The normalization for $`F_p`$ lets us write $`F_pb_p`$ without the sign.

## 3. Normalizing the primitive

At a nonsplit good odd prime outside $`D`$, $`X,Y'`$ are unramified as cochains. Require $`\epsilon`$ to be unramified there. In fact the restriction of $`\epsilon`$ to inertia is a homomorphism, equivariant for Frobenius by (1), since the normalized right side vanishes if either argument is inertia. Tame conjugation raises to the prime power, whereas the action on $`\mu_n^\chi`$ has an extra minus sign. The image on inertia is therefore contained in $`\mu_2`$. There is just one possible nonzero such inertia character. Adding the ordinary quadratic character of that prime via $`\mu_2\subset\mu_n^\chi`$ removes it without introducing ramification at any other odd prime. Only finitely many corrections are needed. At two and infinity the twist splits.

If $`p_0`$ is nonsplit, make an additional normalization there. Write $`d_A,d_B`$ for the respective module differentials. The Tate parametrization over the unramified splitting extension gives a common geometric torus torsion line in $`T`$. Choose local decompositions
```math
X=X_0+d_A a,\qquad Y'=Y'_0+d_B b,               \tag{4}
```
with $`a\in T,\ b\in T^\chi`$ and $`X_0,Y'_0`$ unramified Kummer cocycles on the torus line for the respective actions. To see this, the component quotient has odd order and the formal kernel is uniquely 2-divisible. Thus every local class can be represented on the connected torus by a prime-to-$`p_0`$ root of unity in Tate coordinates, with the appropriate Frobenius action. Its $`n`$-division points on the torus can be taken unramified. Put
```math
\epsilon_0=\epsilon-a\cup Y'+X_0\cup b .         \tag{5}
```
Its twisted differential is $`X_0\cup Y'_0=0`$ as a cochain by isotropy of the line. Require $`\epsilon_0`$ to be unramified, using the same inertia argument and quadratic correction at $`p_0`$. These choices are local for one embedding at each place. The construction has no normalization requirement at primes dividing $`D`$ or at split places.

## 4. Comparing the two obstruction cochains

Take also $`X'`$ lifting $`x`$ on $`B`$, adjusting by a coboundary so its reduction to $`M`$ is the same cocycle as that of $`X`$. Use the reduction of $`Y'`$ for the common representative of $`y`$. The argument will remove $`X'`$ from the answer.

Put $`\delta=(1-\chi)/2`$, with values in $`(\mathbb Z/n)^\chi`$. It is a crossed homomorphism and $`2\delta=d_\chi(-1)`$. Choose cochain halves $`\widetilde X,\widetilde X'`$ in geometric $`2n`$-torsion. Then $`W=\widetilde X'-\widetilde X`$ has values in $`T`$, since the two mod-two reductions coincide. View it as a $`T^\chi`$-cochain. The difference of the two $`M`$-valued obstruction cocycles satisfies
```math
\Theta=d_B\widetilde X'-d_A\widetilde X
                         =d_B W-\delta\cup X.                     \tag{6}
```
This follows from $`(\chi(g)-1)g\widetilde X(h)=-\delta(g)gX(h)`$. Thus one may use
```math
Z=W\cup Y'+\delta\cup\epsilon               \tag{7}
```
as a global primitive of $`\Theta\cup y`$ in ordinary $`\mu_n`$ coefficients. Indeed pairing the embedded $`M`$ with $`Y'`$ at level $`n`$ agrees with pairing against its reduction at level two. The other two differential terms cancel by (1) and (6). As usual a change of the primitive in multiplicative coefficients contributes zero to the sum by Brauer reciprocity.

Locally choose $`Q,Q'`$ on the respective geometric curves with $`d_AQ=X,\ d_BQ'=X'`$, and halves $`q,q'`$ of these points. The cohomological Cassels–Tate formula uses the $`M`$-cochains $`\lambda=\widetilde X-d_A q,\ \lambda'=\widetilde X'-d_B q'`$. Set
```math
U_v=d_B q'-d_A q .
```
It takes values in $`T^\chi`$ as a cochain because $`U_v=W-(\lambda'-\lambda)`$, and $`d_B U_v=\delta\cup X`$ by (6). Subtracting the two pairing formulas leaves the negative of the sum of local invariants of
```math
U_v\cup Y'+\delta\cup\epsilon.          \tag{8}
```
These are closed ordinary $`\mu_n`$-cochains. The sign has no effect on the final order-two sum. This use of the pairing is the one in [`cassels-signs.md`](cassels-signs.md) §4 with the first variable an $`n`$-torsion class in Sha and the second a two-torsion class.

## 5. Local terms away from the support

At a split place $`U_v=d_A(q'-q)`$ takes values in $`T`$. Thus $`n(q'-q)`$ is rational locally and $`U_v`$ is itself Kummer. The cup in (8) has zero invariant and $`\delta=0`$. At a good nonsplit prime off $`2D`$, the local primitives are inertia fixed since $`X,X'`$ vanish on inertia. Halves may be chosen inertia fixed by good reduction. The choices of §3 make (8) unramified there as well.

For the nonsplit multiplicative prime extend (4) by writing $`X'=X'_0+d_B a'`$, again using an unramified torus cocycle. We may arrange
```math
(n/2)(a'-a)=0.                       \tag{9}
```
Indeed reduction of the two decompositions for $`X,X'`$ shows the coboundary of $`(n/2)(a'-a)`$ on $`M`$ is unramified. This vector is inertia fixed and hence on the torus line by the odd discriminant valuation. Subtract a torus lift of this vector from $`a'`$ and add its coboundary to $`X'_0`$, preserving the required form of the decomposition.

Choose torus primitives $`Q_0,Q'_0`$ for $`X_0,X'_0`$ and unramified halves $`q_0,q'_0`$, using prime-to-$`p_0`$ roots of unity as in §3. Put $`q=q_0+\widetilde a,\ q'=q'_0+\widetilde a'`$ for halves of the adjusting torsion points. Then $`\widetilde a'-\widetilde a\in T`$ by (9). Consequently, writing $`U_0=d_B q'_0-d_A q_0`$,
```math
U_v=U_0+d_B(\widetilde a'-\widetilde a)
                                   -\delta\cup a .
```
It follows that $`U_0`$ takes values in the torus torsion line in $`T`$ and $`d_B U_0=\delta\cup X_0`$. The assertion about the line also follows directly in Tate coordinates, where the torsion of any prime-to-$`p_0`$ group of roots of unity embeds in the curve. Discarding the coboundary and using $`U_0\cup d_B b\sim d_B U_0\cup b`$, (8) is cohomologous to
```math
U_0\cup Y'_0+\delta\cup\epsilon_0.
```
The first term is zero by the torus line and the second unramified by (5). This explains why normalizing the raw $`\epsilon`$ at this prime would not suffice in arbitrary representatives.

## 6. The ramified bits

At $`p\mid D`$, use $`Y'=d_B b_p`$ and $`U_v\cup d_B b_p\sim d_B U_v\cup b_p`$. Equation (8) becomes $`\delta\cup z_p`$, with $`z_p`$ as in (3).

Here is an explicit computation. Choose a primitive $`2n`$-th root of unity locally, possible by the condition on $`p`$, and identify $`\mu_n^\chi`$ with $`(\mathbb Z/n)^\chi`$ by its square. Write $`z=z_p`$. The cocycle is trivial on wild inertia since $`p`$ is odd, and on tame inertia its restriction is a multiple $`c\delta`$, as is seen on a topological generator. Thus $`z-c\delta`$ is unramified with values fixed by inertia, necessarily in $`\mu_2`$. It has Frobenius value $`z(F_p)`$, since $`\delta(F_p)=0`$. In particular this value lies in $`\mu_2`$ and is independent of the indicated Frobenius lift.

The term $`\delta\cup(c\delta)`$ has zero invariant. In the chosen coordinates its value on $`g,h`$ is $`-c\delta(g)\delta(h)`$, and in ordinary $`\mu_{2n}`$ it is the differential of $`-c\delta`$ in the primitive $`2n`$-th root coordinates, since the ordinary integer differential of $`\delta`$ is $`2\delta(g)\delta(h)`$. This suffices for the Brauer class. The remaining cup is the ordinary ramified quadratic character against an unramified order-two character, giving $`j(z(F_p))`$ by local reciprocity. The sum of these invariants is (2). This proof also shows independence of all the choices in the total.

For $`n=2`$ the sign on $`\mu_2`$ is trivial. If $`X(F_p)=(F_p-1)t`$ then the second term inside $`j`$ is $`\langle t,Y'(F_p)\rangle_2`$, by invariance and the characteristic. With the same normalizations this recovers [`cassels-signs.md`](cassels-signs.md) (6).

## 7. Application to odd as well as even dimension

Use the plane construction in [`cassels-higher.md`](cassels-higher.md) §4 with the additional congruence $`p\equiv1\bmod 2n`$ on each prime, possible by the same Chebotarev conditions. For $`x,y`$ independent in $`V_k(A)`$, it gives $`B`$ with $`V_k(B)=\langle x,y\rangle`$, subject to the induction input there. The local hypotheses of §1 hold. Thus under the rank-zero two-primary input of that note one obtains
```math
B_{k,A}(x,y)=(Z_k(D)\bmod2)
                       +\sum_{p\mid D} j(z_p(F_p)).              \tag{10}
```
Only the normalized central value on $`B`$ enters the analytic part, even when $`\dim V_k(A)`$ is odd. This still requires arithmetic computation of (1), including a primitive with the stated normalizations, and the two level-$`n`$ Selmer lifts. Its finite scalar cochain computation may be difficult. In contrast to the norm test, one does not have to compute a Selmer group over the quadratic field. The formula does not give a fixed field controlling all twists at once, since (1) uses the chosen twist.
