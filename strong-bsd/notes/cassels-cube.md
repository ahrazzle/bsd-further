# A mixed difference of the second Cassels–Tate pairing

Proof attempt. The new step proposed here is to arrange survival of a specified plane through the second lifting obstruction, so that the layer-three test of [`cassels-higher.md`](cassels-higher.md) is applicable. This uses only two additional primes, with a choice among four twists. The formulas here need independent review, particularly the simultaneous local lift choices. No claim of novelty for governing fields or higher differences is intended.

## 1. A square of twists

Let $`A/\mathbb Q`$ have mod-two image $`S_3`$ on $`M=A[2]`$. Suppose $`V_2(A)`$ contains independent $`x,y`$, with $`V_i,B_i`$ as in (1)–(2) of [`cassels-higher.md`](cassels-higher.md). Thus $`x,y`$ lift to 4-Selmer and the second pairing uses a 4-Selmer lift in its first variable, against the original 2-Selmer class in the second. Write $`\mathcal S`$ for a fixed finite set containing 2, infinity and all bad primes, and allow extra finite congruences requiring splitting.

I obtain positive primes $`r,p`$ outside $`\mathcal S`$, both three-cycles on $`M`$, squares at the finite places of $`\mathcal S`$, with $`(p/r)=(r/p)=1`$, such that for $`d=1,r,p,rp`$ the twists $`A_d`$ have the same $`V_1,B_1`$ and hence the same $`V_2`$, while
```math
\sum_{d=1,r,p,rp} B_{2,A_d}(x,y)=1
                                 \quad\text{in }\mathbb F_2.       \tag{1}
```
One can first fix $`r`$, then take $`p`$ in a set containing a positive-density Chebotarev class. The fields used to choose $`p`$ may depend on $`r`$.

Use the alternating convention on Cassels–Tate pairings and the cohomological formula of [`lattice-dual.md`](lattice-dual.md) §§2,4. Overlines of algebraic closures and choice of decomposition groups are implicit. All products with a cup symbol are ordinary inhomogeneous cochain cups (with the Weil pairing when both entries are in $`M`$); juxtaposition of a character and a 1-cochain in parentheses denotes pointwise multiplication of values.

Choose $`r`$ from the full-space family with $`J(r)=0`$ in [`cassels-signs.md`](cassels-signs.md). Choose $`p`$ with $`J(p)=0`$ for the same base $`A`$ and all the stipulated splitting conditions, with one further prescription to be made in §5. Then the local Kummer spaces at level two are unchanged everywhere. Here and below 'level two' means coefficients $`M`$. Equation (6) of the pairing note adds over the ramified primes for $`rp`$. Indeed with the additive quadratic characters $`\gamma=\chi_r,\ \delta=\chi_p`$ the character for $`rp`$ is $`\gamma+\delta`$; at each of the two ramifying primes the other character vanishes locally, and the same local computation gives that prime's contribution. This proves preservation of $`B_1`$.

## 2. Compatible lifts on the square

Use the untwisted differential $`d_0`$ and the differential $`d_\rho`$ for the action twisted by the sign $`(-1)^\rho`$. The differential on $`M`$ is independent of $`\rho`$. Choose cocycles for $`x,y`$ vanishing on the decomposition group at $`r`$. This is possible by changing each by a coboundary since $`H^1(\mathbb Q_r,M)=0`$. Extend them to representatives of a basis of $`V_1`$. Use the normalization of §2 of the pairing note for the corresponding cochains (4), unramified away from the fixed exceptional places. This can be done after the choice of $`r`$, keeping the field unramified at $`r`$. The equality $`B_{1,A_r}=B_{1,A}`$ already holds independently of those choices.

Take 4-Selmer cocycles $`X,X_r,X_p`$ lifting $`x`$ on $`A,A_r,A_p`$. Their doubles can be made exactly the same cocycle $`x`$ by adjusting by coboundaries of points in $`A[4]`$. Compare cochains on the common geometric group. Similarly choose $`Y,Y_r`$ lifting $`y`$. Set
```math
u=X_r-X,\qquad v=X_p-X,\qquad w=Y_r-Y .
```
These are $`M`$-valued cochains with
```math
d_0u=\gamma\cup x,\quad
                    d_0v=\delta\cup x,\quad
                    d_0w=\gamma\cup y .                           \tag{2}
```
At $`r`$ one may arrange $`v=0`$ by a global coboundary of a point in $`M`$, since $`\delta_r=0`$ and local $`H^1(M)`$ vanishes. This does not change the double or local conditions.

Use $`X_{rp}=X+u+v`$. Equation (2) makes it a cocycle for the $`rp`$-twist. It is a 4-Selmer lift. At the fixed exceptional places all actions are identical and the local condition is additive. At other good odd places outside $`rp`$ the cocycles are unramified. At each twisting prime the local $`H^1`$ of the twisted 4-torsion is zero by the exact sequence with both end terms $`M`$. This proves the claim.

## 3. The mixed obstruction

Lift $`X`$ to an 8-torsion 1-cochain $`\widetilde X`$ and take halves $`\widetilde u,\widetilde v`$ in $`A[4]`$ by fixed sections sending zero to zero. Use the four lifts
```math
\widetilde X,\quad \widetilde X+\widetilde u,\quad
          \widetilde X+\widetilde v,\quad
          \widetilde X+\widetilde u+\widetilde v .
```
Let $`\Theta`$ be the sum of their four differentials with the respective actions. Each differential has values in $`M`$, so signs in this sum are immaterial, but take the mixed difference before reducing. For a lifted cochain $`\widetilde X_d`$ the change in its differential at $`(g,h)`$ from the action alone is
$`-\rho_d(g)g X_d(h)`$ with $`\rho_d(g)`$ lifted to 0 or 1. Use the integer lift $`\gamma+\delta-2(\gamma\delta)`$ for the last sign exponent. The ordinary mixed difference cancels, leaving
```math
\Theta=(\gamma\delta)\cup x+\gamma\cup v+\delta\cup u
        =\delta\cup(u+\gamma x)+v\cup\gamma+d_0(\gamma v).         \tag{3}
```
Indeed the cochain differential of the pointwise product $`\gamma v`$ is
$`\gamma\cup v+v\cup\gamma+(\gamma\delta)\cup x+\delta\cup(\gamma x)`$.

Define the fixed 2-cochain
```math
K=(u+\gamma x)\cup y+x\cup w .
```
It is a cocycle since $`d_0(u+\gamma x)=x\cup\gamma`$ and $`d_0w=\gamma\cup y`$. It is locally trivial. At $`r`$ both $`x,y`$ are zero. At the fixed exceptional places $`\gamma=0`$ and $`u,w`$ are local Kummer classes: their images in the ordinary cohomology of the curve vanish because the two lifts each satisfy the 4-Kummer condition for the same local action. Both cups have zero invariant by local self-duality. Elsewhere all cochains are unramified. Consequently there is a normalized scalar 1-cochain $`\epsilon`$ with
```math
d_0\epsilon=K .                   \tag{4}
```
Use the Brauer local-global injection and the adjustment by quadratic characters as in §2 of the pairing note so that $`\epsilon`$ is unramified outside $`\mathcal S\cup\{r\}`$. Only the fixed data and $`r`$ are needed for this choice.

By (2)–(4), a global primitive for $`\Theta\cup y`$ is
```math
Z=(\gamma v)\cup y+v\cup w+\delta\cup\epsilon.             \tag{5}
```
In particular the cross term $`v\cup w`$ trades the varying lift $`v`$ for the fixed lift $`w`$ when its differential is taken. Although a single pairing uses a primitive in $`\overline{\mathbb Q}^{\,*}`$, the mixed difference may use (5) in $`\mu_2`$. The difference of two choices is a global Brauer class and contributes zero to the sum of local invariants.

## 4. Local terms

Write $`\lambda_d=\widetilde X_d-d_{\rho_d}\widetilde Q_d`$ locally, where $`d_{\rho_d}Q_d=X_d`$ and $`2\widetilde Q_d=Q_d`$. The existence of $`Q_d`$ is the local 4-Kummer condition. The mixed invariant is that of $`(\sum_d\lambda_d)\cup y+Z`$.

At the exceptional places the actions agree, so choose the primitives and their halves additively for the fourth vertex. The sum of the four $`\lambda_d`$ is zero; the only term left from (5) is $`v\cup w`$, with zero invariant by the Kummer condition as in §3. At $`r`$, $`v=\widetilde v=0,\ \delta=0`$ locally, so the two pairs with the same action may use identical data, and (5) vanishes. At all remaining places except $`p`$ the invariant vanishes by unramifiedness, using inertia-fixed halves at good odd places.

At $`p`$ the character $`\gamma`$ vanishes and we have $`u=d_0a,\ w=d_0b`$ locally for some $`a,b\in M`$. Take $`Q_r=Q_1+a,\ Q_{rp}=Q_p+a`$, adding a fixed half of $`a`$ to the corresponding halves. The mixed sum of the $`\lambda_d`$ is $`\delta\cup a`$, by subtracting the actions on this half. Also $`v\cup w`$ is cohomologous, up to the coboundary $`d_0(v\cup b)`$, to $`\delta\cup x\cup b`$. The net invariant is therefore that of
```math
\delta\cup(\epsilon+a\cup y+x\cup b).
```
The parenthesis is an unramified character by (4). Since $`\delta`$ is ramified, the desired mixed difference equals
```math
\epsilon(F_p)+\langle a,y(F_p)\rangle
                         +\langle x(F_p),F_p b\rangle               \tag{6}
```
for Frobenius $`F_p`$. The final action on $`b`$ is dictated by the cochain cup with a 0-cochain. All entries determining (6) are fixed before $`p`$ is chosen. The choice of $`a,b`$ is unique by the three-cycle action.

## 5. The last central coordinate

Take the finite quotient recording the data of (5) of the pairing note for $`A`$, together with $`\gamma,u,w,\epsilon`$ and the required cyclotomic coordinates. The formulas (2),(4) furnish its multiplication law by evaluating cochains on products, so the simultaneous zero kernel (identity on the action and cyclotomic coordinates) is normal. Finite image follows from continuity. Above the data preceding $`\epsilon`$ the last coordinate is central.

Let $`\tau`$ be inertia at $`r`$ with $`\gamma(\tau)=1`$. Its action on $`M`$ and its old coordinates (5) of the pairing note are trivial by unramifiedness. Choose an element $`h`$ trivial on $`M`$ with $`x(h)`$ an arbitrary nonzero vector and $`y(h)=0`$, possible by the joint translation image in §2 of that note. Then $`k=[\tau,h]`$ has trivial old coordinates, trivial cyclotomic coordinates and $`\gamma(k)=0`$. From (2), $`u(k)=x(h)`$ and $`w(k)=0`$. In fact on the subgroup acting trivially on $`M`$ the cross terms in the product law are $`\gamma(g)x(h)`$ and $`\gamma(g)y(h)`$, and $`x(\tau)=y(\tau)=0`$.

Choose $`h'`$ acting trivially on $`M`$ with $`\langle x(h),y(h')\rangle=1`$. Now $`[k,h']`$ is trivial on every preceding coordinate including $`u,w`$. Its value in the last coordinate is 1, by subtracting the two product terms of (4), namely $`K(k,h')+K(h',k)=\langle u(k),y(h')\rangle`$. This toggles (6) while preserving every requirement on $`p`$.

To finish choose a three-cycle with zero old translations and zero old central coordinates, and cyclotomic coordinate 1 including the modulus $`r`$. This is possible by the sign-intersection calculation of the pairing note. It gives $`J(p)=0`$ and $`\gamma(F_p)=0`$. Lift it to the larger quotient and use the last commutator if necessary to make (6) equal to 1. Chebotarev applied to its conjugacy class gives the primes claimed in §1. A Frobenius representative can be chosen equal to the prescribed element; the pairing calculation for that representative is independent of the local embeddings.

## 6. Consequence for a plane

Suppose $`V_2(A)=\langle x,y\rangle`$ has dimension two. The four second pairings in (1) are alternating forms on the same plane. Both possible forms occur. For a vertex where the entry is zero one has $`V_3(A_d)=V_2(A_d)`$. For a vertex with entry one, $`V_3(A_d)=0`$, and hence the 2-primary Sha is finite with one pair of factors of order four and all remaining factors of order two. No analytic input is needed to deduce these two alternatives from (1).

Given a specified plane in $`V_3(E)`$, first take $`A=E^{(q)}`$ as at the end of [`cassels-higher.md`](cassels-higher.md) with $`V_2(A)`$ equal to that plane. Choose $`r,p`$ away from $`q`$ with the stated splitting requirements. The zero vertex for the second pairing gives a twist of $`E`$ of discriminant $`q d`$ with $`V_3(E^{(qd)})`$ equal to the prescribed plane. It can be selected using the layer-two central residue on the four vertices under the rank-zero two-part input of that note. Equation (6) of the higher note then measures the original third pairing on this plane using a central value and **8-Selmer corestriction** in the quadratic field. This is still a finite descent requirement. The argument does not reach all layers or evaluate the real leading coefficient in general.
