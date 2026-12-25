# Checks of the integral fiber pairing and its first connecting map

Calculation on the draft [`quadratic-third-power.md`](quadratic-third-power.md) §§2–4, as of December 20, 2026. The local norm calculation in [`cassels-patch.md`](cassels-patch.md) gives a separate check in the three-cycle and transposition cases. Here I check the signs and the first connecting map assuming the cochain models, the usual duality trace and the stated compatibility with specialization. I did not verify the entire finite-model construction of the foundational manuscript.

## 1. Homotopy on the fiber

Use the convention of the draft. For inputs $`x=(a,u,h)`$, $`y=(b,v,k)`$ in degrees $`j,l`$, write $`A,B`$ for the restrictions of $`a,b`$, and $`U,V`$ for the images of $`u,v`$. Thus the third coordinate of $`dx`$ is $`A-U-dh`$. Suppress the scalar truncation projections in all the formulas below. Let $`Q`$ be the coefficient cup map, with $`K`$ a degree $`-1`$ null-homotopy of its restriction to the local conditions, so that $`\partial K=dK+K d=Q|_{U\otimes V}`$. The pairing into the scalar fiber has entries
```math
Q(a,b),\qquad
                  Q(h,B)+(-1)^j Q(U,k)+K(u,v).                   \tag{1}
```
Directly, applying the local differential and adding the expression (1) on $`dx,y`$ and $`(-1)^j x,dy`$ gives
```math
Q(A-U,B)+Q(U,B-V)+Q(U,V)=Q(A,B).
```
This is the chain map identity with the minus differential on the third coordinate of the target fiber.

First change $`Q`$ to $`Q'`$ with $`Q-Q'=\partial D=dD+Dd`$ for a natural degree $`-1`$ homotopy, and change $`K`$ to $`K'`$ satisfying
```math
K-K'-D|_{U\otimes V}=\partial E=dE-E d .
```
This last homotopy exists by the vanishing in §2 below. The difference of the two fiber pairings in the **same order** (1) is $`\partial S`$ for the following degree $`-1`$ homotopy into the scalar fiber:
```math
S_{\rm glob}=D(a,b),\qquad
 S_{\rm loc}=-D(h,B)-(-1)^jD(U,k)-E(u,v).                          \tag{2}
```
Indeed the terms containing the third coordinates with internal differentials give $`\partial D(h,B)+(-1)^j\partial D(U,k)`$. The other terms, apart from $`\partial E`$, give
```math
D(A,B)-D(A-U,B)-D(U,B-V)=D(U,V).
```
These signs include the degree shift on the third coordinate, so no division by two has entered.

Now take $`Q'`$ to be the negative graded transpose of $`Q`$. The usual cochain homotopy for the cup product, natural under restriction, gives the $`D`$ in (2) because the coefficient Weil form is alternating. Take $`K'`$ to be the negative graded transpose of $`K`$ on the local subcomplexes. The negative graded transpose of the **fiber pairing** has the order of the two local correction terms changed. In the $`Q'`$ notation these are $`(-1)^j Q'(A,k)+Q'(h,V)`$. Subtracting this version from the same-order version for $`Q'`$ leaves
```math
Q'(h,B-V)-(-1)^jQ'(A-U,k).
```
It is $`\partial S'`$ for $`S'_{\rm glob}=0,\ S'_{\rm loc}=(-1)^j Q'(h,k)`$. The terms involving $`dh`$ and $`dk`$ cancel with the minus target differential. Combining with (2) gives the skew homotopy, hence also after the trace.

For cochain implementations, the ordinary cup-interchange homotopy is used **before** projecting the local scalar outputs to the truncations. Its naturality concerns the cochain restriction maps. If a periodic model at infinity is used, one can make this calculation with the original cochains and transport the result by comparison maps. Strict naturality of an arbitrary choice of contracted cochain models is unnecessary.

## 2. Existence and uniqueness of the local homotopies

For bounded projective representatives of the local conditions in degrees at most one the tensor source is in degrees at most two. At finite places the truncated scalar target is $`R[-2]`$, with $`R`$ the integral group ring of the draft. Degree-zero maps into this target up to homotopy are determined by their map on the top cohomology: a degree-two functional descends through the incoming differential. At odd places the top source is torsion over $`\mathbb Z_2`$, whereas $`R`$ has no such torsion. At two the top pairing is zero by local Kummer isotropy at each finite level and separation for the 2-adic topology. At infinity the truncated compact scalar complex has cohomology starting in degree three since the action on the scalar twist is $`-1`$. This proves nullity. The same degree bound kills maps to any of the truncated targets shifted by $`-1`$, so that $`K-K'-D|`$ in §1 is null-homotopic.

The real-place check should be performed integrally here. The cohomology in degree two of the scalar truncation can reappear after reduction. In the periodic scalar complex the differential into degree two is zero and the one out is multiplication by $`-2`$. Keeping the tail beginning in degree two gives the correct derived reduction, including the real invariant of a two-torsion Brauer class.

## 3. The first Bockstein

Specialize to one curve and reduce the fiber from four to two. Represent a class $`x`$ in degree one by $`(a,u,h)`$ with $`a`$ the chosen two-Selmer cocycle. One may choose the local $`u`$'s as the reductions of **cocycles** $`\tilde u`$ in the local conditions at four. The ordinary local point quotients modulo four surject onto those modulo two. With the chosen representatives their reductions differ from $`a_v`$ only by a coboundary, absorbed by $`h`$. Choose any cochain lifts $`\tilde a,\tilde h`$. Then the connecting cocycle in degree two is represented by
```math
\big(d\tilde a,\ 0,\
                 \operatorname{res}\tilde a-i\tilde u-d\tilde h\big)
```
read in the submodule killed by two, using the kernel identification in the coefficient sequence. If free complexes are used, this means division of the divisible cochains by two and reduction. Against $`y=(b,v,k)`$ of degree one, the only local summand in (1) is the first. The global term is $`(d\tilde a)\cup b`$.

For the local identification choose a point $`Q_v`$ with $`d Q_v=a_v`$ on the geometric curve and a half $`q_v`$ of it. Both $`d q_v`$ and $`i\tilde u+d\tilde h`$ represent local four-Kummer classes with the same doubled cocycle $`a_v`$. Their difference lies in the two-torsion module and is Kummer at level two by the map to cohomology of the curve. Thus replacing the second by the first does not change its invariant against $`b_v`$. In particular one need not assume that a chosen four-Kummer lift comes from the same local rational point as an arbitrary initial representative.

The global degree-three cup has a scalar primitive at level two on the group unramified outside the support: restriction in degree three detects it at the real place, where the local correction just exhibited gives a primitive. Under the fiber trace one subtracts the restriction of a global primitive from the local terms. This gives exactly the cohomological Cassels–Tate expression with local primitive $`\tilde a_v-dq_v`$. At finite good places outside the support both can be taken unramified and the invariants vanish. Its diagonal is therefore zero by the alternating elliptic Cassels–Tate pairing, using that input explicitly. Skew symmetry in characteristic two by itself would not show this.

## 4. Consequence for the minimal differential

If the perfect fiber reduces to equal free ranks in degrees one and two with differential $`J`$, take dual bases for the forward pairing and denote the reverse matrix by $`B`$. The chain identity is $`J^tB=J`$. Evaluating the skew homotopy on inputs in degrees two and one gives $`B+1=HJ`$ for the integral matrix $`H`$ on two degree-two inputs. Hence $`J+J^t=J^t H J`$. At an invertible specialization this indeed gives $`H=J^{-1}+J^{-t}`$. The first Bockstein is $`J(D)/2\bmod2`$ in these dual bases up to transpose, immaterial for an alternating binary matrix. I found no sign or factor-of-two discrepancy in these steps.
