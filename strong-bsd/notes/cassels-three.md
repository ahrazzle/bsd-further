# Two independent classes at three for the twist at 15121

Descent argument pending independent review. Let $`D=15121,\ K=\mathbb Q(\sqrt D)`$ and $`E:y^2=x(x-10)(x-17)`$. Translate the twist $`A=E_D`$ by $`9D`$ to obtain
```math
Y^2=X^3+aX+b,\quad a=-73D^2,\quad b=72D^3.
```
I obtain
```math
(\mathbb Z/3)^2\ \hookrightarrow\ \mathrm{Ш}(A/\mathbb Q)[3]
                       \ \hookrightarrow\ \mathrm{Ш}(E/K)[3].              \tag{1}
```
The second arrow lands in the minus eigenspace. For the first arrow use the algebraic rank-zero calculation by two-descent in [`cassels-odd.md`](cassels-odd.md) §1. At three the two classes constructed below are locally zero already in cohomology with finite coefficients. At the other places they satisfy the Kummer conditions. This calculation uses no central value or finiteness assertion about Sha.

## 1. Field and incidence tests

Let $`V=A[3]`$ and let $`s`$ be the tangent slope at a nonzero point. Since the tangent cuts the point three times, $`s^2=3X`$. The three-division polynomial and slope polynomial are
```math
f(X)=3X^4+6aX^2+12bX-a^2,\qquad
 H(s)=27 f(s^2/3)=s^8+18as^4+108bs^2-27a^2 .
```
Every root gives one point via $`X=s^2/3,\ Y=(3X^2+a)/(2s)`$. The negative point has slope $`-s`$. Write $`L=\mathbb Q[s]/H`$.

Consider an affine line of three points in the vector space $`V`$ missing zero. Their sum is zero so they lie on a single geometric line $`Y=rX+v`$. Their abscissae are distinct and omit one root of $`f`$. Comparing the two cubic polynomials gives the omitted root $`-r^2`$ and $`v=-(a+r^4)/(2r)`$. With $`t=3r`$ the line field is $`L'=\mathbb Q[t]/J`$, where
```math
J(t)=t^8+162at^4-2916bt^2-2187a^2.
```
Indeed $`J(3r)=3^7 f(-r^2)`$. Each choice of the omitted abscissa and sign gives such a line by
```math
C(X)=X^3-r^2X^2+(a-2rv)X+(b-v^2),\qquad
                      (X+r^2)C(X)=f(X)/3.
```
Thus these are all eight lines. Both octics are irreducible by the single slopes at 3 with ordinates at zero respectively 3 and 7, coprime to 8. The intermediate degrees with zero or higher coefficients lie above each segment. In the cubic algebra $`L'[X]/C`$ set $`w=(3X^2+a)/(2(rX+v))`$.

For $`\alpha=P(s)\in L^\times`$, impose
```math
P(s)P(-s)\in L^{\times3},\qquad
    \operatorname{Norm}_{(L'[X]/C)/L'}P(w)\in L'^{\times3}.       \tag{2}
```
These are sufficient for $`\alpha`$ modulo cubes to arise by Weil pairing from a class in $`H^1(\mathbb Q,V)`$. Here is the argument, including the issue of descending the identities from the splitting field.

Write $`M`$ for the module of functions $`V\setminus0\to\mu_3`$, using additive notation on its values. By Shapiro and Kummer, $`H^1(\mathbb Q,M)=L^\times/L^{\times3}`$. Split off the odd functions $`M^-`$ by the projector for negation on the argument. The first test places the class in $`H^1(\mathbb Q,M^-)`$. Let $`G`$ be the division group acting on $`V`$, and $`N`$ the absolute group over the division field. This field contains $`\mu_3`$ by Weil pairing. Transitivity on the eight slopes gives $`8\mid |G|`$, so $`G\cap\mathrm{SL}_2(\mathbb F_3)`$ has even order. The only involution in that special linear group is $`-1`$. This central element acts as minus one on both $`V`$ and $`M^-`$, since its determinant is one.

Consequently the restriction maps for both modules $`W`$ are isomorphisms
```math
H^1(\mathbb Q,W)\ \simeq\ \operatorname{Hom}(N,W)^G .
```
Indeed the central subgroup of order two has no invariants and no higher cohomology, so $`H^1(G,W)`$ and $`H^2(G,W)`$ vanish. It matters here that the module of functions has been projected to the odd part before descent.

For each element of $`N`$, its image under the restricted Kummer class is odd and has sum zero on each of the eight lines by the second test of (2). On extending by zero at the origin, such a function is linear. For independent $`P,Q`$ use the line $`P,Q,-P-Q`$, and for dependent points use oddness. Linear functions are exactly the image of $`V`$ by Weil pairing. The two restriction isomorphisms give the desired class and identify its image in the original Kummer group.

## 2. Local conditions

Over any field of characteristic zero the map $`H^1(V)\to H^1(M)`$ induced by this pairing is injective, even without transitivity. To see this, take a cocycle whose pairings vanish on each point stabilizer, which is exactly the condition by Shapiro. On the kernel of the action on $`V`$ its values are zero since all pairings vanish and the action on the roots of unity is trivial. It therefore factors through the finite image. Restrict to a Sylow three-subgroup of this image. Restriction is injective by corestriction. The only nontrivial case is cyclic of order three with generator $`g`$ unipotent. A nonzero fixed point $`T`$ spans $`(g-1)V`$, and the Weil pairing against $`T`$ detects $`V/(g-1)V`$. The pairing on the preimage of this cyclic subgroup is an actual zero homomorphism since this subgroup acts trivially on the roots of unity. Thus the cocycle value at $`g`$ is in $`(g-1)V`$, proving injectivity.

Suppose every ideal valuation of $`\alpha`$ is a multiple of three. At every $`p\ne3`$, its Kummer characters on the intersections of inertia with the point stabilizers are trivial. Locally a cube power of a uniformizer can be removed and a unit acquires a cube root over the maximal unramified extension. Apply the preceding injectivity over that extension of $`\mathbb Q_p`$. This shows the class on $`V`$ is unramified even at the multiplicative primes with nontrivial action of inertia.

The Kummer image there equals the unramified subgroup. All geometric component groups at these places have order prime to three by the types III, $`I_2`$, $`I_0^*`$ in [`cassels-odd.md`](cassels-odd.md) and [`cassels-full-analytic.md`](cassels-full-analytic.md). Over the maximal unramified extension, division by three is surjective on the connected special fiber and lifts by smoothness and invertibility of three, so point classes are unramified. Both spaces have size $`\#V(\mathbb Q_p)`$, by the local point index and the kernel-cokernel count for Frobenius minus one on inertia invariants. At infinity the cohomology vanishes. At three we will test the stronger condition that the scalar itself is a local cube, sufficient by the same injectivity.

## 3. Exact certificates

The two rational polynomials $`P_i`$ are written in full in [`cassels-three.gp`](../checks/cassels-three.gp). Run the following command with PARI/GP. I used 2.19.1.

```bash
gp -f -q cassels-three.gp
```

The program checks the field, line, and slope identities. For each of the four tests in (2) it finds a root of the corresponding cubic in the indicated number field and verifies the cube identity there. The nonzero ideal exponents of the two elements in the point field are
```math
(3,3,6,3,3),\qquad(9,3,3).
```
For comparison the absolute norms are
```math
(2\cdot3\cdot5^2\cdot7^2\cdot1526929883)^3,\qquad
 (2^3\cdot195691\cdot34574791)^3 .
```
The ideal check is needed in addition to the norms.

At the unique prime over three write $`u=s^3/3`$, of valuation one, with $`v(3)=8`$. Set
```math
h_1=-u^8-u^7+u^6+u^4-u^3+u^2-1,\qquad
 h_2=-u^4-u^3+u^2+u+1.
```
The valuations of $`P_1(s)/u^3-h_1^3`$ and $`P_2(s)-h_2^3`$ are 17 and 18. The approximants are units and both precisions exceed $`2v(3)`$, proving cubeness by Hensel.

To separate the two classes take the following simple roots of the slope polynomial. The last two columns give the values of $`P_i(s)^{(p-1)/3}`$ modulo $`p`$.

| $`p`$ | $`s`$ | First | Second |
|---:|---:|---:|---:|
|163|70|58|1|
|193|69|1|108|

Any product that is a global cube must be a cube at both primes. Thus the two images in $`L^\times/L^{\times3}`$ are independent. Sections 1 and 2 now give independent three-Selmer classes. The rank of $`A`$ is zero and its rational torsion has order four, so the rational Kummer subgroup at three vanishes. This proves (1), using restriction with the quadratic twisting isomorphism for the last arrow. In particular the arithmetic side contains the factor of nine computed on the analytic side of [`cassels-odd.md`](cassels-odd.md) without an appeal to a rank-zero leading term theorem.

For discovery I used a class-group and unit computation in the point field. I kept products whose reductions at split primes obeyed the linearity tests, and tested them at three. Multiplying each by a cube from the inverse of the cube root ideal made the representatives small. The short-vector calculation weights each embedding by the cube root of the absolute value of the starting element there. None of these searches, their completeness, or a class-number bound is required to verify the two displayed examples. An upper bound on the whole three-primary group would require further input.
