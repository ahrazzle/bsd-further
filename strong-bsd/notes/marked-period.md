# A marked elliptic curve with a balanced period at the central point

Consider the conductor-19040 curve
```math
E:\ y^2=x(x-10)(x-17),\qquad
       P_1=P=(1,12),\qquad P_2=Q=(8,12),\qquad \omega=dx/(2y).
```
Use the full canonical abscissa height $`H(A)=\lim 4^{-n}h(x(2^n A))`$, with bilinear form
$`H(A,B)=(H(A+B)-H(A)-H(B))/2`$.
Write $`R=\det(H(P_i,P_j))`$, and write $`\omega_E>0`$ for the integral of $`\omega`$ around the identity component of the real curve. This is the **connected** real period. The full period is $`2\omega_E`$. We use the point, component and analytic rank calculations of [`cassels-full-analytic.md`](cassels-full-analytic.md), including that $`P,Q`$ are a free basis modulo torsion.

The relative integral and Schur complement in [`heights.md`](heights.md) §1 and [`rigidity.md`](rigidity.md) §1 are the starting point. Here the finite local corrections are incorporated into rational divisors on the curve, and we keep the integral index of the invariant closed cycles. We construct a six-dimensional relative cohomology object $`M`$ on one open curve, with explicit rational bases and an integral Betti lattice. It has two boundary directions of each of the weights zero and two. Denote by $`\mathcal P(M)`$ its positive period determinant of §4. The identities are
```math
\boxed{\quad
     L(M,s)=\zeta(s)^2L(E,s)\zeta(s-1)^2,\qquad
     L(M,1)=L''(E,1)/8,\qquad
     \mathcal P(M)=8\omega_E R.\quad}                                \tag{1}
```
The Euler factors in (1) include the primes of bad reduction. Although the product of the graded $`L`$-functions suggests the first formula, local splitting is needed with the usual definition by inertia invariants. The correction of the marked divisors below arranges this splitting.

Consequently the normalized rational leading factor is
```math
\mathcal B_{\mathbb Q}
               =\frac{L''(E,1)}{4\omega_E R}
               =16\,\frac{L(M,1)}{\mathcal P(M)} .                  \tag{2}
```
Here the Tamagawa product and the squared torsion order are both 16. The desired value $`\mathcal B_{\mathbb Q}=1`$ becomes the exact period identity $`L(M,1)=\mathcal P(M)/16`$. Equation (1) realizes the proposed regulator as a single period determinant. It leaves that last identity open. In particular no rationality conjecture for periods of a pure motive is applied to a mixed extension.

## 1. Explicit markings

Let $`O`$ be the origin, $`S=\{O,P,Q\}`$, $`U=E\setminus S`$, and $`T=(10,0)`$. Put
```math
B_1=P+T=(160/9,280/27),\qquad
       B_2=Q+T=(45,210),\qquad A_i=[P_i]-[O].
```
The degree-zero divisor $`D'_j=[B_j]-[-B_j]`$ represents $`2P_j`$. The following matrix determines the correction.
```math
(r_{ij})=
            \begin{pmatrix}151&1/11\\1/11&37\end{pmatrix}.
```
Set $`a=x-8,\ b=x-1,\ c=(x-1)(x-8)`$ and use
```math
f_j=\frac{c^2+r_{1j}a^2+r_{2j}b^2}{c^2+a^2+b^2},
                   \qquad D_j=D'_j+\operatorname{div}(f_j).          \tag{3}
```
These functions take values $`1,r_{1j},r_{2j}`$ at $`O,P,Q`$ respectively. Their divisors have no real support, as both numerator and denominator are positive at every real abscissa. All $`D_j`$ are rational divisors supported on $`U`$.

For a finite place $`v`$ over the rational prime $`l`$ take $`|l|_v=l^{-1}`$, and at infinity take ordinary absolute value. Use the local Néron pairing $`g_v(A,D)`$ of degree-zero divisors with disjoint support. Its sign convention here gives
```math
g_v(A_i,\operatorname{div}f)
                         =-\log|f(P_i)/f(O)|_v .
```
We use the ordinary local Néron function $`\lambda_v`$ for $`[O]`$, with $`\sum_v\lambda_v(X)=H(X)/2`$ on rational points other than $`O`$. Two properties used below are evenness and the finite-place formula on a minimal equation. For a rational point $`X`$ write $`d_X`$ for the positive square root of the denominator of $`x(X)`$ in reduced terms. Then
```math
\lambda_v(X)=v_l(d_X)\log l+
                              c_v(\operatorname{comp}_v X)
```
with the correction depending only on the geometric component of the Néron model. Indeed the horizontal intersection with the origin is $`v_l(d_X)`$ and the vertical correction is constant on a component. The model here is minimal, also at 2.

Evenness gives
```math
g_v(A_i,D'_j)
                 =\lambda_v(P_i-B_j)-\lambda_v(P_i+B_j).
```
Both arguments have the same component at every finite prime. Their difference is $`2B_j`$ up to sign, and all component groups have exponent dividing two. The rational group law gives
```math
(d_{P_i-B_j})=
               \begin{pmatrix}1&22\\22&1\end{pmatrix},\qquad
         (d_{P_i+B_j})=
               \begin{pmatrix}151&2\\2&37\end{pmatrix}.
```
Thus $`r_{ij}=d_{P_i+B_j}/d_{P_i-B_j}`$ entry by entry. This proves
```math
g_v(A_i,D_j)=0\quad(v\text{ finite}),\qquad
         g_\infty(A_i,D_j)=-2H(P_i,P_j).                            \tag{4}
```
For the latter equality sum the pairing on $`D'_j`$ to obtain
$`(H(P_i-B_j)-H(P_i+B_j))/2=-2H(P_i,B_j)`$, use torsion invariance, and then use the product formula on (3). This checks the factor two with the full abscissa convention.

## 2. The relative realization

Let $`Z`$ be the finite reduced union of the supports of the two divisors $`D_j`$. In reduced degree-zero homology of $`Z`$, take the copy $`Y=\mathbb Z D_1+\mathbb Z D_2`$. It is saturated since the coefficients at $`B_1,B_2`$ give the identity matrix. In relative homology take
```math
L_B=\partial^{-1}(Y)\subset H_1(U(\mathbb C),Z(\mathbb C);\mathbb Z).
```
This is an extension of $`Y`$ by $`H_1(U(\mathbb C),\mathbb Z)`$, hence free of rank six. We take $`M`$ to be the **dual** cohomological realization. It is the quotient of relative degree-one cohomology dual to this sublattice, with the same construction in de Rham and étale cohomology. Its graded pieces in increasing weights are
```math
\mathbb Q^2,\quad H^1(E),\quad \mathbb Q(-1)^2.
```
Here the punctures give the last term and the relative boundary gives the first term. The two specified divisors and the three punctures with their one degree relation make both boundary pieces split over $`\mathbb Q`$.

Equivalently the homological object is the 1-motive
```math
\mathcal N=[Y\longrightarrow G],\qquad
       G=J(E,S),\quad D_j\longmapsto W_j=[D_j]\in G(\mathbb Q).      \tag{5}
```
Here $`J(E,S)`$ is the generalized Jacobian with reduced modulus $`S`$. A divisor disjoint from $`S`$ uses its canonical trivialization at $`S`$. Thus $`G`$ is an extension of $`E`$ by the split torus $`\mathbb G_m^S/\mathbb G_m`$, with characters $`A_i`$ as basis. Pushing out along $`A_i`$ gives the extension with parameter $`P_i`$, up to the uniform line-bundle sign.

For clarity, the Abel map $`U\to G`$ based at a rational point of $`U`$ induces an isomorphism on first integral homology. Its compact quotient is the ordinary Abel map to $`E`$. On the puncture loops it gives the torus cocharacters with their single sum relation, by the local orders of the tautological trivializations. These are isomorphisms on both ends of the homology sequences. For relative chains of boundary $`D_j`$, lifting along the multiplication-by-$`m`$ cover of $`G`$ gives a division point of $`W_j`$, with ambiguity $`G[m]`$ from the closed cycles. More explicitly one lifts the Abel images of paths to the endpoints and takes the signed sum according to the divisor. The basepoint contributions cancel because the divisor has degree zero. This also works for a Galois-invariant sum of endpoints over the algebraic closure. With finite coefficients the resulting extensions agree by the comparison of topological and étale covers, and the construction by division points is Galois equivariant. Equivalently the extension class of the relative Tate lattice over $`D_j`$ is the Kummer class of $`W_j`$. This gives the realization used below.

## 3. Local splitting at every finite place

Take a finite place $`v`$ of residue characteristic $`l`$ and a coefficient prime $`\ell\ne l`$. The homological Tate module of $`G`$ is an extension
```math
0\longrightarrow\mathbb Z_\ell(1)^2\longrightarrow T_\ell G
                     \longrightarrow T_\ell E\longrightarrow0.
```
Its two extension classes under the Weil pairing are the Kummer classes of the extension parameters $`\pm P_i`$. This is the Tate-module description of the Poincaré extension, also used in [`tame-height.md`](tame-height.md). At level $`\ell^k`$, a division point of the parameter gives a splitting on $`E[\ell^k]`$ by pulling back the divided line bundle under multiplication by $`\ell^k`$. Changing the division point changes this splitting by the corresponding Weil character. This gives the Kummer description on passage to the limit. Since $`E(\mathbb Q_v)`$ is compact with an open pro-$`l`$ subgroup, both classes vanish rationally over $`\mathbb Q_\ell`$.

One must also handle the Kummer classes of $`W_j`$. Compactness of $`E(\mathbb Q_v)`$ alone would not suffice for these classes. In the divisor description of $`G(\mathbb Q_v)`$ the map
```math
[D]\longmapsto
                  \big(g_v(A_1,D),g_v(A_2,D)\big)
```
is a continuous homomorphism to $`\mathbb R^2`$. It is well defined by the principal divisor rule, since a trivialized principal relation uses a function constant on $`S`$. One may use rational divisors disjoint from $`S`$ by the usual moving lemma with prescribed evaluations, or write the point locally as a lift of $`[X]-[X_0]`$ and a torus element. For this latter description choose $`X_0`$ so that both endpoints avoid $`S`$ on the neighborhood in question. This also gives continuity. On the torus it is the pair of valuations times $`\log l`$, up to sign. Its kernel is compact. Indeed the map to $`E(\mathbb Q_v)`$ has local sections as above, so the compact base is covered by finitely many compact neighborhoods with bounded lifts. On these lifts the homomorphism is bounded. To get into the kernel requires torus coordinates of bounded valuations, hence in a compact set. This proves compactness by closedness.

By (4) both $`W_j`$ lie in this compact subgroup. It has an open pro-$`l`$ subgroup, by the formal group of $`G`$. Thus the $`\ell`$-adic Kummer classes of the $`W_j`$ also vanish rationally. This proves local splitting of the entire representation in (5). Dualizing and taking inertia invariants now gives the asserted product of Euler factors at $`v`$, even at a bad prime or a prime where marked points coincide on reduction. At each finite place we may choose $`\ell`$ away from its residue characteristic.

This proves the $`L`$-function formula in (1) by the Euler product in its region of convergence and continuation. At $`s=1`$ the two poles of $`\zeta(s)^2`$ cancel the rational double zero, with coefficient $`L''(E,1)/2`$. The remaining factor is $`\zeta(0)^2=1/4`$.

## 4. The period and its integral factor

On $`M_{\rm dR}`$ the subspace $`F^1`$ has basis the three logarithmic differentials
```math
\omega,\qquad
          \alpha_i=\frac{y+12}{x-x(P_i)}\,\omega\quad(i=1,2).
```
The residues of $`\alpha_i`$ are $`+1`$ at $`P_i`$ and $`-1`$ at $`O`$, with no other poles. This follows in a local parameter at each point. The logarithmic de Rham complex on the compact curve, with evaluation at the relative boundary, places the boundary functions in filtration zero. Thus $`F^1`$ consists of the regular and logarithmic forms just displayed. This can also be seen by residues and the dimension of regular differentials.

Let $`c`$ denote complex conjugation. Define
```math
\mathcal P(M)=
           \left|\det\left(\int_{\gamma_k}\beta_j\right)_{k,j=0}^2\right|,
       \quad (\beta_0,\beta_1,\beta_2)=(\omega,\alpha_1,\alpha_2),
```
where $`\gamma_k`$ form a basis of $`L_B^+=\ker(c-1)`$ in the **integral** lattice. We determine the image of this lattice on the closed cycles and on the relative boundary.

The identity component of $`E(\mathbb R)`$ is a primitive generator of $`H_1(E(\mathbb C),\mathbb Z)^+`$, oriented by the positive integral of $`\omega`$. For example this follows from the rectangular period lattice of an elliptic curve with two real components. To lift this loop to $`U`$, detour around $`O`$ in one half-plane. Call the resulting loop $`a`$. The difference $`a-ca`$ is, up to sign, a small loop around $`O`$. In the kernel of $`H_1(U)\to H_1(E)`$ it is primitive, since the only relation on the three small loops is their sum. The kernel is anti-invariant. Hence the difference at any other lift changes by twice an element of this kernel. No invariant lift of the primitive loop exists. The sum
```math
\gamma_0=a+ca
```
generates $`H_1(U)^+`$, with $`\int_{\gamma_0}\omega=2\omega_E`$.

Each $`D_j`$ has an invariant integral lift $`\gamma_j`$. Join $`-B_j`$ to $`B_j`$ on the unbounded real component through $`(17,0)`$, avoiding $`O`$. The remaining divisor of $`f_j`$ is a sum of nonreal conjugate pairs of total degree zero. Join one representative from each pair with the prescribed multiplicities by a chain in $`U`$ and add its conjugate. The representatives have total degree zero, so such a chain exists. These two lifts with $`\gamma_0`$ form the required integral basis.

Replace each $`\alpha_i`$ by
```math
\alpha_i^\circ=
                    \alpha_i-\frac{\int_{\gamma_0}\alpha_i}{2\omega_E}
                                                   \omega .
```
This column operation preserves the determinant. All real parts of the periods of $`\alpha_i^\circ`$ on closed loops in $`U`$ vanish. The invariant part is killed by construction and the integral on the anti-invariant part is purely imaginary. Therefore the real part of a primitive is a single-valued harmonic function on $`U`$ with logarithmic singularities of divisor $`A_i`$. It agrees up to a constant with $`-g_\infty(A_i,[\,\cdot\,])`$ in the usual Green function notation. Indeed the singularities cancel in their difference, which is harmonic on the compact curve and hence constant. Evaluation on a divisor of degree zero eliminates the constant.

The integrals along the invariant chains are real. Consequently
```math
\int_{\gamma_j}\alpha_i^\circ
                       =-g_\infty(A_i,D_j)=2H(P_i,P_j),
                             \qquad i,j=1,2 .
```
Expansion on the first row gives
```math
\mathcal P(M)=2\omega_E\cdot4R .
```
This proves all of (1). Using an invariant rational half of the compact cycle instead would divide this period by two.

### Comparison with the complementary determinant

The determinant above can equivalently be written using the plus Betti to de Rham comparison for $`M(1)`$, in explicit bases. Here are the factors. Extend the three logarithmic forms to a de Rham basis by using $`x\omega`$ as the second-kind class on the compact elliptic curve and the two relative boundary functions dual to $`D_j`$. For the functions one can take the indicators of $`B_1,B_2`$ on $`Z`$. Use the zero-residue representative $`x\omega`$ with its usual polar primitive on a neighborhood of $`O`$. In the relative description its lift can use the form away from $`O`$ and zero boundary values. Changing these lifts by a relative boundary function changes no full determinant.

In absolute value the full six-by-six period determinant is $`(2\pi)^3`$. For the graded pieces the two boundary functions give an identity matrix, the two small loops give $`2\pi i`$ each, and the compact Legendre relation for $`\omega,x\omega`$ gives $`2\pi i`$ up to sign. In the last assertion the residue of $`(\int\omega)x\omega`$ at $`O`$ is one using the parameter $`-x/y`$. Adapted bases give the product because the period matrix is block triangular in the filtration by closed and small cycles.

Extend the basis of $`L_B^+`$ to an integral basis of $`L_B`$, possible since the invariant lattice is saturated. In its dual basis the last three forms span the anti-invariant cohomology lattice. Indeed annihilating the invariant lattice is equivalent to annihilating every $`\gamma+c\gamma`$. The complementary minor of the inverse full comparison matrix has absolute determinant $`\mathcal P(M)/(2\pi)^3`$. The twist identifying these anti-invariants with the plus Betti space of $`M(1)`$ multiplies each of the three columns by $`2\pi i`$. Thus the resulting absolute determinant to $`M_{\rm dR}/F^1`$ is exactly $`\mathcal P(M)`$ in these bases.

## 5. A real integral with only one elliptic parameter

The marking gives a check independent of duplicating the rational points in an archimedean height algorithm. For $`x\ge17`$ put $`t=\arccos\sqrt{17/x}`$ and define
```math
J(t)=\int_0^t\frac{2\,du}{\sqrt{17-10\cos^2u}},\qquad
  J_i(t)=\int_0^t
          \frac{2\cos^2u\,du}{(17-x(P_i)\cos^2u)\sqrt{17-10\cos^2u}}.
```
Writing $`b=\pi/2,\ t_j=\arccos\sqrt{17/x(B_j)}`$, one has
```math
J(b)=\omega_E,\qquad
     2H(P_i,P_j)=
           12\left(J_i(t_j)-J_i(b)\frac{J(t_j)}{J(b)}\right)
                  +\log r_{ij}.                                      \tag{6}
```
Indeed on the real path from $`-B_j`$ to $`B_j`$ the term $`dx/(2(x-x(P_i)))`$ in $`\alpha_i`$ integrates to zero by cancellation between the two branches. The remaining term gives $`12J_i(t_j)`$, while $`\omega`$ gives $`J(t_j)`$. Integrating around the compact real component gives the corresponding limiting terms at $`b`$, with any imaginary contribution of the detour cancelled in $`\gamma_0`$. The contribution of the principal divisor in (3) to the normalized real integral is $`+\log r_{ij}`$.

Here is a check in Python with mpmath. It evaluates (6) numerically, without claiming interval certification.

```python
import mpmath as m
m.mp.dps=42
T=m.pi/2
def kernel(t,x=None):
    co=m.cos(t)**2
    k=2/m.sqrt(17-10*co)
    return k if x is None else k*co/(17-x*co)
def J(t,x=None):
    return m.quad(lambda z:kernel(z,x),[0,t])
om=J(T)
r=m.matrix([[151,m.mpf(1)/11],[m.mpf(1)/11,37]])
B=[m.mpf(160)/9,m.mpf(45)]
H=m.matrix(2)
for i,x in enumerate([1,8]):
    for j,b in enumerate(B):
        t=m.acos(m.sqrt(17/b))
        H[i,j]=(12*(J(t,x)-J(T,x)*J(t)/om)+m.log(r[i,j]))/2
print(om);print(H);print(m.det(H));print(2*om*m.det(H)); print(8*om*m.det(H))
```

It gives
```math
R\simeq3.48392505938217146539,\qquad
         2\omega_E R\simeq6.54706221079229535497,\qquad
         \mathcal P(M)\simeq26.18824884316918141988 .
```
The middle number agrees to the displayed precision with the separate second-derivative calculation of [`cassels-full-analytic.md`](cassels-full-analytic.md). This comparison is numerical only.

## 6. Isogenies of the marked object

Work with rational 1-motives up to isogeny. The torus character space $`X=\mathbb Q A_1+\mathbb Q A_2`$ maps to the dual elliptic curve by the extension class $`e`$. Under the principal polarization, choose the uniform sign so that $`e(A_i)=P_i`$. The boundary space $`Y_\mathbb Q`$ maps to $`E`$ by $`u(D_i)=2P_i`$. Both lists are independent modulo torsion.

An endomorphism of (5) acts on $`E`$ by a scalar $`c\in\mathbb Q`$. Indeed the rational endomorphism algebra over $`\mathbb Q`$ is scalar, or one may use the non-CM property from the nonintegral $`j`$-invariant. Functoriality of extensions requires the action on $`X`$ to multiply $`e`$ by $`c`$. Thus it too is scalar. Compatibility with $`u`$ similarly forces multiplication by $`c`$ on $`Y_\mathbb Q`$. Finally a map on $`G`$ trivial on the abelian and torus pieces factors through a map from $`E`$ to the torus, hence is zero. Consequently
```math
\operatorname{End}^0(\mathcal N)=\mathbb Q .
```
In particular one cannot transport this marking by an isogeny to a split assembly of elliptic and Tate pieces. Changing bases or applying an isogeny preserving the marked realization transports the two determinant lines by rational changes of basis. An exact scalar comparison must record these changes, including the integral index in §4.

There is little freedom in the point lifts once finite splitting is fixed. Two lifts in $`G(\mathbb Q)`$ of the same $`2P_j`$ differ by a rational torus point. If both have zero finite valuations in every component of the torus as in §3, that point has coordinates $`\pm1`$. They give the same rational 1-motive and the same real logarithms. Without this normalization a torus change can add logarithms of positive rational numbers to the matrix in §4.

### Polarization in the isogeny category

We record the duality used next. Use the standard description of Cartier duality of 1-motives by the Poincaré biextension and its compatibility with the Hodge realization. In that description the point lifts give a trivialization $`\tau(y,x)`$ of the Poincaré fiber at $`(u(y),e(x))`$ for $`y\in Y,\ x\in X`$ integral, bilinear in the two lattices in the biextension sense. The dual interchanges the lattices and transposes this trivialization.

Let $`\mu:Y\to X`$ send $`D_i`$ to $`2A_i`$, using the chosen sign. Under the principal polarization $`e\mu=u`$. The two elements
$`\tau(D_i,\mu D_j)`$ and $`\tau(D_j,\mu D_i)`$
therefore lie in identified fibers by symmetry. Their ratio is rational and is a unit at every finite prime. Indeed the valuation of the first in the canonical local Poincaré metric is twice the corresponding local pairing of (4), up to convention, and likewise for the second. One may see this directly with the local divisor description. The valuation extends the torus valuation, is additive in either variable and is symmetric by the Néron pairing and Weil reciprocity. In a fixed extension it is unique, since any continuous difference factors through the compact elliptic group and has values in $`\mathbb R`$. Thus the ratio is $`\pm1`$. Squaring removes every discrepancy, so this duality gives a polarization up to isogeny, using twice the maps if needed. On the Hodge realization the resulting alternating form pairs the boundary with the torus perfectly over $`\mathbb Q`$, and induces a nonzero multiple of the elliptic pairing in weight $`-1`$.

## 7. A restriction on reduction to mixed Tate periods

For a separate conditional statement about actual numerical algebraic independence under an additional period orbit theorem, see [`heights.md`](heights.md) §§2–5. Here we use rational mixed Hodge structures, their neutral Tannakian description with the underlying rational vector space as fiber functor, and the standard description
```math
\operatorname{Ext}^1_{\rm MHS}(\mathbb Q(0),H_1(E,\mathbb Q))
                            \simeq E(\mathbb C)\otimes\mathbb Q
```
by the Abel integral modulo rational periods. We use also that polarizable pure Hodge structures are semisimple. The assertion concerns the tensor category and variation of the comparison, with **no** assertion of numerical transcendence.

Let $`V`$ denote the homological realization of $`\mathcal N`$, and put $`W=H_1(E,\mathbb Q)`$. Using the polarization in §6, the weight-graded space is
```math
Y_\mathbb Q,\qquad W,\qquad
                               Y_\mathbb Q^*(1)
                           \quad\text{in weights }0,-1,-2 .
```
Let $`\mathcal G`$ be the group of the tensor category generated by $`V`$, its dual and the Tate object. The kernel of the map to the group of the graded objects is unipotent by its action on the filtration. It is the unipotent radical since the graded group is reductive. Write $`\mathfrak u`$ for its Lie algebra and use the induced weight filtration on endomorphisms. These statements can equivalently be read in a splitting by a lift of the central weight cocharacter from the reductive quotient, available by a Levi decomposition in characteristic zero.

First the image in $`\operatorname{Hom}(Y_\mathbb Q,W)`$ of degree $`-1`$ is the whole space. Otherwise this submodule of $`W^2`$ is killed by a nonzero scalar combination of the two coordinates. Indeed $`W`$ is simple with scalar Hodge endomorphisms since $`E`$ is non-CM. Thus for some nonzero $`y\in Y_\mathbb Q`$ the weight-$`(-1,0)`$ extension restricted to $`\mathbb Q y`$ has trivial action of the unipotent radical. It would split by semisimplicity of the reductive quotient. Its extension class is $`u(y)`$ by the Abel description, contradicting independence of the points.

The alternating form determines the other degree-$`-1`$ block from the first. In graded symplectic coordinates an element with first block $`f:Y_\mathbb Q\to W`$ has second block $`W\to Y_\mathbb Q^*(1)`$ given, up to the uniform sign, by $`w\mapsto(y\mapsto\langle f(y),w\rangle)`$. Hence brackets of two such elements have degree-$`-2`$ block
```math
(y,y')\longmapsto
             \langle f(y),g(y')\rangle+\langle f(y'),g(y)\rangle .
```
These span all symmetric forms with values in $`\mathbb Q(1)`$. Indeed take $`f,g`$ supported on individual basis vectors, with elliptic values pairing to one in Tate coordinates. The polarization allows only symmetric forms in degree $`-2`$, and there is no lower block. In particular the full center of these degree-$`-2`$ translations is generated by brackets.

Any mixed Tate subquotient of finite direct sums of tensor products of $`V,V^*`$ and Tate objects therefore splits as a sum of Tate structures. A lift of the weight cocharacter shows that the degree-$`-1`$ operators act by zero on a space whose weights are all even. Their brackets act by zero as well, exhausting the radical. What remains is semisimple. The same conclusion holds after adjoining arbitrary polarizable pure objects, since the radical acts trivially on them and surjects onto the radical for $`V`$.

There is also a direct test on the period itself. In a formal tensor-compatible comparison one can apply the degree-$`-2`$ translations to the Betti basis first. They add arbitrary symmetric combinations of the small loops to the two relative chains, leaving the compact cycle fixed. In the coordinates where the loops around $`P_1,P_2`$ integrate the two residues to $`2\pi i`$ times the identity, the resulting signed determinant, with its initial positive orientation, is
```math
2\omega_E\det\big(2(H(P_i,P_j))_{ij}+2\pi i B\big)
                     \qquad (B=B^t).                               \tag{7}
```
The uniform scalar from $`\mu`$ has been absorbed into the arbitrary $`B`$. For example a change in the first diagonal alone changes the determinant by a nonzero term since $`H(Q,Q)>0`$.

These translations can still be made while fixing the comparisons of any finite list of adjoined pure and mixed Tate objects. Indeed the larger Tannakian group surjects onto $`\mathcal G`$, hence its unipotent radical surjects onto the one considered above. To see the latter assertion, the image is a normal unipotent subgroup and the quotient by its image is a quotient of a reductive group, hence reductive. Lift the two degree-$`-1`$ elements using a common weight splitting. They act by zero on the pure and mixed Tate objects for the weight reasons above. Their brackets lift the translations in (7) and still act by zero there.

Consequently the signed determinant cannot be deduced as a function of just these pure and mixed Tate comparisons by tensor identities in these Hodge structures. The actual analytic integrals are fixed throughout this argument about the formal comparison. The translations need not preserve complex conjugation on the integral cycles. In particular the argument neither excludes a numerical identity nor evaluates the comparison of (2).

## 8. The symmetric-group cover and the exterior point cycle

The two basis points have the same ordinate, which gives an explicit correspondence. Write $`f(x)=x(x-10)(x-17)`$. The off-diagonal equation of $`f(x)=f(y)`$ is the conic
```math
C:\quad x^2+xy+y^2-27(x+y)+170=0.
```
It is smooth and rational, with rational points $`(1,8)`$ and $`(0,10)`$. Let $`Y'`$ be the smooth projective curve with function field obtained by adjoining $`z`$ with $`z^2=f(x)`$ to $`\mathbb Q(C)`$. The three coordinate maps to $`E`$ are
```math
u=(x,z),\quad v=(y,z),\quad
                       w=(27-x-y,z)=-u-v.
```
The last relation follows from the horizontal line on the cubic. The double cover of $`C`$ branches at the six ordered pairs of distinct roots of $`f`$, and at the two points at infinity, where $`x`$ has simple poles. All eight branch points are simple in the branch divisor, so $`Y'`$ has genus three.

There is a function on $`C`$ with divisor $`[(1,8)]-[(0,10)]`$. For example take the ratio of the lines through these two respective points and a common third rational point of the conic different from both. Its pullback to $`Y'`$ has divisor whose image on $`E^2`$ under $`(u,v)`$ is
```math
[(P,Q)]+[(-P,-Q)]-2[((0,0),(10,0))].
```
Project a zero-cycle $`[(A,B)]`$ to $`([A]-[O])\times([B]-[O])`$ by subtracting the two axis projections and adding the degree at $`(O,O)`$. This respects rational equivalence by proper pushforward. The classes of $`[-P]-[O]`$ and $`[-Q]-[O]`$ are the negatives of the original degree-zero classes on $`E`$. The torsion term is killed by two. Thus we obtain integrally
```math
2\,([P]-[O])\times([Q]-[O])=0
                                      \quad\text{in }\operatorname{CH}_0(E^2).
                                                                    \tag{8}
```
This explicit rational equivalence has no odd denominator. It concerns a zero-cycle. The marked extension classes in §6 are still nontorsion.

### A generic rank-two calculation and specialization

The symmetric group on the three roots $`x,y,27-x-y`$ acts over $`z`$. The field over $`\mathbb Q(z)`$ has degree six, since the map to $`E`$ via $`u`$ has degree two and the ordinate on $`E`$ has degree three. The quotient by the alternating subgroup is the elliptic quartic obtained by the discriminant
```math
C':\quad v_0^2=1190^2+3888z^2-27z^4.
```
It has rational points at $`z=0`$. With $`c_0=1190,\ b_0=3888`$ a Weierstrass equation is
```math
Y_0^2=X_0(X_0^2-7776X_0+168055344),
      \qquad X_0=b_0+2c_0(v_0+c_0)/z^2,\quad Y_0=2c_0X_0/z .
```
The constant $`168055344=2^4 3^3 73^3`$, and $`7776`$ is a unit at 73. This equation has multiplicative reduction at 73 by its discriminant and $`c_4`$, whereas $`E`$ has good reduction. Thus $`C'`$ and $`E`$ are not isogenous.

The quotient maps $`u,v`$ give two homomorphisms $`J(Y')\to E`$. Their Gram matrix for the pairing of a homomorphism with the transpose of another in the principal polarizations is
```math
\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
```
Indeed a diagonal entry is the degree of the map, and $`u+v=-w`$ also has degree two. The cross entries coincide by scalar endomorphisms. Together with the quotient $`C'`$ this gives an isogeny decomposition $`J(Y')\sim E^2\times C'`$ by dimension. Moreover $`u,v`$ give an integral basis of $`\operatorname{Hom}_{\mathbb Q}(J(Y'),E)`$. Its Gram pairing is integral by integral endomorphisms of $`E`$ and the displayed determinant three is squarefree, excluding any proper finite index.

For the quadratic twist of $`E`$ over $`\mathbb Q(C)`$ cut out by $`z^2=f(x)`$, sections identify with maps $`Y'\to E`$ that are negated by the covering involution. Use the rational branch point over $`(0,10)`$ as origin for the Abel map of $`Y'`$. The involution acts as $`-1`$ on its Jacobian since the quotient has genus zero. Thus every homomorphism just considered contributes an anti-invariant map, and the allowable constant translations are precisely $`E[2](\mathbb Q)`$. The generic free group therefore has basis $`u,v`$. In the full abscissa height over $`\mathbb Q(C)`$ the quadratic value of such a map is its degree. Indeed after base change the abscissa degree is twice the map degree, divided by the cover degree two, and multiplication by $`m`$ multiplies that degree by $`m^2`$. This gives generic regulator three.

At the point $`(1,8)`$ choose the square root $`z=12`$. The cover splits there and the two basis sections specialize to $`P,Q`$. The specialization on free lattices is an isomorphism under the base point input. It changes the regulator from $`3`$ to $`R`$, and the actual real periods of §4 retain that change.

Finally the pullback of the markings of §§1–2 via $`u`$, followed by pushforward, multiplies the corresponding rational relative classes by two. For punctures one uses the reduced inverse image, and for boundary divisors the pullback with multiplicities. One can check the assertion on the torus, divisors and compact elliptic part, or directly by the norm of each pulled back rational function. Thus this symmetric-group construction recovers the same marked object as a direct factor up to isogeny. The pure extra factor $`H^1(C')`$ does not remove the translations of (7). The specialization and the zero-cycle relation have not produced the analytic equality in (2).

## 9. A parity check using finite characters

The marked comparison has a simple opposite-parity determinant. Write $`L_B^-`$ for the anti-invariant integral lattice and choose the primitive anti-invariant cycle in the compact curve with period $`i\omega^-`$, $`\omega^->0`$. The anti-invariant lattice lies in the closed cycles, because the boundary lattice is invariant. Every lift of that primitive anti-invariant cycle to $`U`$ is anti-invariant. Indeed the sum of the lift and its conjugate belongs to the small-loop lattice and is invariant there, hence zero. The two small loops complete it to a basis of $`L_B^-`$. Therefore the signed determinant of the same three logarithmic forms on this basis is
```math
D_-=(i\omega^-)(2\pi i)^2 .
```
The relative height entries do not occur in this determinant.

Let $`\chi`$ be a nontrivial primitive Dirichlet character of conductor $`m`$ coprime to $`19040`$, and use
```math
B_\chi=\frac1m\sum_{a=1}^m a\chi(a),\qquad
   T_\chi=\sum_{a=1}^{m-1}\chi(a)\log|1-\zeta_m^a|,\qquad
   \tau=\tau(\bar\chi).
```
Write $`L_\chi(M,s)`$ for the twist in the convention with Dirichlet factors $`L(\chi,s)`$. The local splitting in §3 gives
```math
L_\chi(M,s)=L(E,\chi,s)L(\chi,s)^2L(\chi,s-1)^2.
```
For $`\chi`$ odd set $`k_\chi=\tau L(E,\chi,1)/(i\omega^-)`$, and for $`\chi`$ even set $`k_\chi=\tau L(E,\chi,1)/\omega_E`$. In both cases $`k_\chi\in\mathbb Q(\chi)`$, by the modular-symbol period relations. Explicitly, the even or odd part of the primitive at the rational cusps is a rational multiple of the respective compact period, since the cusp images differ by torsion, and primitive Gauss summation supplies the factor $`\tau`$.

The normalizations give the two identities below.
```math
\begin{array}{ll}
    \displaystyle L_\chi(M,1)=
         \frac{D_-}{4\tau^3}\,
                       k_\chi(B_\chi B_{\bar\chi})^2,
                                           &\chi\ \text{odd},\\[6pt]
    \displaystyle \lim_{s\to1}\frac{L_\chi(M,s)}{(s-1)^2}
          =\frac{\omega_E}{4\tau^3}\,
                        k_\chi(T_\chi T_{\bar\chi})^2,
                                           &\chi\ \text{even}.
 \end{array}                                                       \tag{9}
```
For odd $`\chi`$ use $`L(\chi,0)=-B_\chi`$ and $`L(\chi,1)=-\pi i B_{\bar\chi}/\tau`$. For nontrivial even $`\chi`$ use $`L(\chi,0)=0`$, $`L'(\chi,0)=-T_\chi/2`$ and $`L(\chi,1)=-T_{\bar\chi}/\tau`$. The evaluations at 1 follow by Fourier expansion of $`-\log(1-z)`$ with radial limits and pairing $`a`$ with $`-a`$. The even derivative follows from the Hurwitz zeta derivative at zero and the reflection formula for the gamma function, or from the Dirichlet functional equation. The formulas include the case $`L(E,\chi,1)=0`$, in which they return zero.

Thus every nontrivial character in (9) is accounted for at these orders by pure elliptic periods, algebraic numbers and logarithms of algebraic numbers. The even nontrivial characters have lost the two poles at $`s=1`$ and acquired at least two zeros instead. The trivial character has the cancellation of §3. Even with both parities present, a finite collection of the displayed comparisons cannot supply the missing translation dependence of (7) through formal Hodge tensor operations. This leaves open methods using infinite analytic limits or additional mixed objects.

## 10. Marking a full basis in any rank

Here is a general construction that keeps the integral index visible. Let $`E_0/\mathbb Q`$ be any elliptic curve with free basis $`P_1,\ldots,P_r`$ modulo torsion, $`r>0`$. Use a minimal equation and differential and write $`S=\{O,P_1,\ldots,P_r\}`$, $`U=E_0\setminus S`$. Fix a nontorsion rational point $`X\in U`$. Choose $`b>0`$ divisible by all the geometric component orders and large enough that
```math
X_j=X+bP_j\quad (1\le j\le r)
```
lie in the same connected interval of $`U(\mathbb R)`$ as $`X`$. Such $`b`$ exist arbitrarily large. The tuples of multiples of the prescribed component-order multiple of $`(P_1,\ldots,P_r)`$ return arbitrarily close to zero in the compact real group. This follows by taking differences in a convergent subsequence with arbitrarily large gaps. The points $`X,X_j`$ are distinct by independence.

Take $`D'_j=[X_j]-[X]`$, $`A_i=[P_i]-[O]`$. As in §1 the component corrections cancel at every finite place, this time separately for the pairs $`P_i-X_j,P_i-X`$ and $`X_j,X`$. Set
```math
r_{ij}=\frac{d_{X_j}d_{P_i-X}}
                           {d_{P_i-X_j}d_X}.
```
Choose rational functions $`f_j`$ taking positive values $`1,r_{1j},\ldots,r_{rj}`$ at the points of $`S`$, respectively, and without real zeros or poles. For instance, for $`x_i=x(P_i)`$ put $`g(x)=\prod_i(x-x_i)`$ and $`g_i=g/(x-x_i)`$. The abscissae are distinct by independence. Then
```math
f_j=\frac{g^2+\sum_i r_{ij}g_i^2}
                              {g^2+\sum_i g_i^2}
```
works. The $`D_j=D'_j+\operatorname{div}f_j`$ represent $`bP_j`$ and have pairings zero at every finite place, by the calculation of §1 with these four endpoints. At infinity their pairings with $`A_i`$ are $`-bH(P_i,P_j)`$. Their coefficients at $`X_i`$ give the identity matrix, and invariant integral lifts exist by the interval choice and the nonreal support of the corrections. In the special construction of §1 use (3) directly, with $`b=2`$.

Use the same notation $`M,\mathcal N,G,Y`$ for the corresponding objects in rank $`r`$. Then $`\dim M=2r+2`$. Write $`c_\infty=\#\pi_0(E_0(\mathbb R))`$, $`\Omega_{E_0}=c_\infty\omega_{E_0}`$ for the full period, $`t_0=\# E_0(\mathbb Q)_{\rm tors}`$ and $`C_0`$ for the Tamagawa product. Put
```math
i_\infty=
       \begin{cases}
          2 &\text{if the real curve has two components and } S
                       \text{ meets both},\\
          1 &\text{otherwise}.
       \end{cases}
```
This is the index on the invariant closed cycles. In fact a real component represents a primitive generator of the invariant compact homology. If there is an unpunctured component use it. Otherwise detour in a common half-plane at every puncture of one component. The difference with the conjugate is up to sign the sum of the small loops on that component. This vanishes if it contains all punctures, and is primitive in the small-loop lattice if it contains a nonempty proper subset. As in §4 this proves the index claim.

The local splitting, period and central cancellation of §§3–4 now give
```math
\begin{aligned}
             L(M,s)&=\zeta(s)^r L(E_0,s)\zeta(s-1)^r,\\
             \mathcal P(M)&=i_\infty\omega_{E_0}\, b^r R_{E_0},\\
             L(M,1)&=(-1/2)^r\,L^{(r)}(E_0,1)/r!
              \qquad\text{if }\operatorname{ord}_{s=1}L(E_0,s)\ge r .
 \end{aligned}                                                       \tag{10}
```
Use differentials with residues $`+1,-1`$ at $`P_i,O`$, which exist over $`\mathbb Q`$ by the residue sequence. They and the minimal differential give the first filtered piece. The local Néron calculation again subtracts their invariant compact periods to obtain the height matrix. Thus, when the analytic rank is $`r`$, the normalized leading quotient is exactly
```math
(-2b)^r\frac{i_\infty t_0^2}{c_\infty C_0}
                            \frac{L(M,1)}{\mathcal P(M)} .             \tag{11}
```
In particular the construction is valid for rank-one curves as well. It makes the rank visible in the two Tate boundary multiplicities even when the marked central value itself is nonzero.

## 11. The finite Selmer complex of the marking

Let $`p`$ be an odd prime of good reduction for $`E_0`$, prime to $`b,t_0`$ and all geometric component orders. Fix $`k\ge1`$, $`m=p^k`$. Write $`R_m=\mathbb Z/m`$, $`T_m=\mu_m^r`$, $`A_m=E_0[m]`$, $`B_m=G[m]`$, and $`V_m=\mathcal N[m]`$, where the last group is the $`m`$-torsion realization of the 1-motive (5). The relevant coefficient sequences are
```math
\begin{aligned}
     &0\longrightarrow T_m\longrightarrow B_m
                             \longrightarrow A_m\longrightarrow0,\\
     &0\longrightarrow B_m\longrightarrow V_m
                             \longrightarrow Y/mY\longrightarrow0 .
  \end{aligned}                                                       \tag{12}
```
For the second sequence one may use pairs $`(y,z)`$ with $`y\in Y`$ and $`mz=W(y)`$ in $`G`$, modulo $`(m y',W(y'))`$. Its connecting map on $`Y/mY`$ is Kummer of $`W_j`$ on the basis.

For any of these coefficients $`D`$, use the following Selmer complex over $`\mathbb Q`$. Choose a finite set $`\Sigma`$ containing $`p,\infty`$, all bad reduction primes and all ramification. Write $`G_{\mathbb Q,\Sigma}`$ for the Galois group unramified outside the set. Take the homotopy fiber
```math
C_f(D)=\operatorname{fib}\left(
      R\Gamma(G_{\mathbb Q,\Sigma},D)
           \oplus\bigoplus_{v\in\Sigma} U_v(D)
        \longrightarrow \bigoplus_{v\in\Sigma}R\Gamma(\mathbb Q_v,D)
                        \right) ,                                  \tag{13}
```
with the difference of the restriction maps. At infinity use zero local terms on both sides, equivalently the acyclic Tate complex at odd $`p`$. At finite $`v\ne p`$ take $`U_v(D)=R\Gamma(\mathbb F_v,D^{I_v})`$, mapped by inflation. At $`p`$ take
```math
U_p(D)=\tau_{\le1}R\Gamma_{\rm fppf}
                                      (\mathbb Z_p,\mathcal D),
```
with the finite flat models from (12) below. Only the degrees zero and one of flat cohomology are used. We write $`H^j_f(D)=H^j(C_f(D))`$. The following calculation uses finite local Tate and global Poitou–Tate duality, with the ordinary finite flat Kummer sequence at the good prime. We include the compatibility checks because an arbitrary extension need not have an exact sequence of the corresponding Selmer complexes.

**Claim.** With $`X_m=\mathrm{Ш}(E_0/\mathbb Q)[m]`$,
```math
H^0_f(V_m)=H^3_f(V_m)=0,\qquad
        H^1_f(V_m)\simeq X_m,\qquad
        H^2_f(V_m)\simeq X_m^\vee .                                  \tag{14}
```
Here the dual is the finite Pontryagin dual. The isomorphism in degree one comes from the Kummer sequence and the two triangles. For the duality in degree two we use a prime-to-$`p`$ polarization as checked below. No finiteness assumption on the full Sha is made.

### Local exactness away from $`p`$

For a finite $`v\ne p`$, the maps in (12) remain surjective on inertia invariants. For the first one, the parameters $`P_i`$ are divisible by $`m`$ over the maximal unramified extension of $`\mathbb Q_v`$. Multiplication by $`m`$ is bijective on the formal subgroup, surjective on the connected special fiber over an algebraically closed residue field, and bijective on the finite component group here. The divided Poincaré bundles as in §3 therefore give a splitting over inertia.

For the second one it suffices to divide each $`W_j`$ by $`m`$ over that same extension. First divide $`bP_j`$ within the identity component, obtaining $`T\in E_0^0(L)`$ for a finite unramified $`L/\mathbb Q_v`$. A lift of $`T`$ to $`G(L)`$ exists by split torus cohomology. Its local valuation vector, expressed in units of $`\log l`$ for the underlying rational prime $`l`$, is integral. To check this, use a representative $`[T+Z_0]-[Z_0]`$ off the punctures, with $`Z_0\in E_0(L)`$ chosen to avoid the finitely many forbidden points. In each coordinate the component corrections to the two differences cancel because $`T`$ is on the identity component. The remaining intersections are integral over $`L`$, using unramifiedness. Any other lift changes these valuations by integers. Multiply by torus uniformizer powers to make them zero. Now $`W_j`$ minus $`m`$ times this lift lies in the unit subgroup of the torus by (4) and its general version. Each unit has an $`m`$-th root after a finite unramified extension by residue-field extraction and Hensel lifting. This proves the required division. In particular $`V_m`$ is unramified at every good prime outside $`p`$, since the two sequences split on inertia there.

The unramified local complexes are thus exact triangles on (12). On $`A_m`$ the unramified condition agrees with local Kummer. Indeed local points acquire an $`m`$-division after unramified extension, and the local quotient by $`m`$ has order $`\#A_m(\mathbb Q_v)`$ since an open formal subgroup is uniquely $`m`$-divisible. This is also the order of $`H^1(\mathbb F_v,A_m^{I_v})`$ by the Frobenius kernel and cokernel formula.

### Flat models and exactness at $`p`$

Extend the good elliptic curve to its abelian scheme $`\mathcal E/\mathbb Z_p`$. The integral points $`P_i`$ and the Poincaré bundle give a semiabelian extension $`\mathcal G`$ of $`\mathcal E`$ by the split torus. This construction uses the point parameters even if the punctures coincide after reduction. The group $`\mathcal G(\mathbb Z_p)`$ surjects onto $`\mathcal E(\mathbb Z_p)`$ since $`\operatorname{Pic}(\mathbb Z_p)=0`$, and is compact. Therefore the valuation homomorphism of §3 vanishes there. Conversely its kernel is precisely this integral group, since one can subtract an integral lift with the same elliptic projection and the torus kernel is the unit subgroup. All $`W_j`$ thus extend integrally. Use the $`m`$-torsion of these group schemes and of this 1-motive over $`\mathbb Z_p`$. These are finite flat, with (12) exact for the flat topology by local divisibility under $`m`$. For the 1-motive the fiber over each constant $`y\bmod mY`$ is the torsor of divisions of its integral lift, so finiteness and flatness also follow by that description.

For every such group scheme $`\mathcal D`$, restriction at $`p`$ on degree zero is an isomorphism and in degree one is injective. This follows from properness of the finite scheme or of a finite flat torsor with a rational point. On $`A_m`$ the image is the local Kummer subgroup by $`H^1_{\rm fppf}(\mathbb Z_p,\mathcal E)=0`$, using Lang's theorem and smooth lifting.

For the first row of (12) flat $`H^1`$ maps onto the last $`H^1`$, since $`H^2_{\rm fppf}(\mathbb Z_p,\mu_m)=0`$ by the Kummer sequence, the Picard group and the Brauer group of the local ring. For the second row, flat $`H^1`$ of the constant quotient is generated by unramified classes $`\psi`$ in each coordinate. Their connecting images in degree two are up to sign
```math
\psi\cup\kappa_m(W_j).
```
Indeed the extension in that coordinate is the torsor of $`m`$-divisions of $`W_j`$, and the connecting map is Yoneda composition with this extension, equivalently the cup by its local Kummer class. Each $`W_j`$ is a norm from $`\mathcal G(\mathcal O_L)`$ for the unramified degree-$`m`$ extension $`L/\mathbb Q_p`$. The norm is onto on the connected special fiber. For example, writing $`F`$ for residue Frobenius, the endomorphism $`1+F+\cdots+F^{m-1}`$ is an isogeny there since its product with $`F-1`$ is $`F^m-1`$. A preimage of an $`F`$-fixed point is $`F^m`$-fixed. The norm on successive congruence quotients is the surjective residue-field trace on the tangent space. Inductive lifting and completeness give surjectivity on the integral group. The cup is consequently zero by the projection formula for this finite étale base extension, since $`\psi`$ restricts to zero there.

These surjections on $`H^1`$ imply that the truncated flat complexes in (13) form triangles for both rows. Indeed the cone of the map of the first two truncations maps to the third with the same cohomology through degree one by the exact sequence, and has no other cohomology. Equivalently one can check that the truncation of the fiber of the last two terms is the fiber of their truncations, using the surjection to eliminate a possible degree-two group. Together with the checks away from $`p`$ this gives the two global triangles.

### Duality and the computation

The duality from §6 extends to rank $`r`$, with $`Y\to X`$ the diagonal map $`D_i\mapsto b A_i`$ in the chosen coordinates. The $`W_j`$ are normalized in every coordinate and the same symmetric comparison of Poincaré fibers gives only rational signs. Doubling the maps kills the signs. The resulting morphism to the dual 1-motive has graded maps $`2b`$ on the lattice and dual torus coordinates, and twice the principal polarization in the middle, up to uniform sign. They are invertible modulo $`m`$. At $`p`$ the isomorphism on $`m`$-torsion respects the flat models. The group-scheme morphisms are induced by the Poincaré biextension over $`\mathcal E`$ and these integral maps on the torus and lattice, with compatibility of the two integral sections checked on the generic fiber by separatedness. Equivalently one may use the finite flat Cartier pairing of the two dual 1-motives. Thus $`V_m`$ identifies with its Cartier dual $`V_m^*(1)=\operatorname{Hom}(V_m,\mu_m)`$ with the indicated local conditions.

Here are size and orthogonality checks. At $`v\ne p,\infty`$ the unramified subgroups for dual coefficients annihilate one another by residue-field cohomological dimension, and their orders are the respective $`H^0`$ orders. They are full annihilators by the local Euler characteristic and Tate duality. At $`p`$ flat classes pair trivially into $`H^2_{\rm fppf}(\mathbb Z_p,\mu_m)=0`$. For the flat groups the ratios $`\#H^1/\#H^0`$ are $`m`$ for each copy of $`\mu_m`$, $`m`$ for $`A_m`$, and one for each copy of $`R_m`$. These follow respectively from the unit Kummer sequence at odd $`p`$, the local elliptic point quotient at good reduction, and unramified characters. The ratios multiply by the exactness just proved, so the flat subgroup for $`V_m`$ has order
$`m^{r+1}\#H^0(\mathbb Q_p,V_m)`$.
The local Euler characteristic of $`V_m`$ and self-duality make this the square root of the full $`H^1`$ order. This verifies the exact dual conditions. The same calculations check duality for the separate Tate terms $`T_m,Y/mY`$.

All local condition maps have the full degree-zero group and inject on degree one. Thus $`H^0_f`$ is ordinary global $`H^0`$, and $`H^1_f`$ is the Selmer kernel. With the full annihilators above, finite Poitou–Tate gives $`H^2_f`$ dual to the Selmer kernel for the Cartier dual, and $`H^3_f`$ dual to its global $`H^0`$. For the complex version, the cup map restricted to the two local condition complexes is null in the derived category. Its target after invariant is $`\mathbb Q_p/\mathbb Z_p[-2]`$, and the only possible degree-two contribution is the pairing of the two $`H^1`$ subgroups, already zero. This uses injectivity of $`\mathbb Q_p/\mathbb Z_p`$ and the absence of higher local-condition terms. The induced pairing identifies the cone of the local condition inclusion with the shifted dual of the opposite condition, by local duality and the full annihilator checks. Apply the compact-support Poitou–Tate comparison to the global fibers to obtain the asserted degree-three duality.

Globally $`H^1_f(T_m)=0`$. The local conditions force every finite valuation of a representing rational number to be divisible by $`m`$, and the sign is an $`m`$-th power. Also $`H^1_f(Y/mY)=0`$ since a finite abelian extension of $`\mathbb Q`$ unramified at every finite prime is trivial. Hence $`H^2_f(T_m)=0`$ by duality. The first triangle of (12) gives
```math
H^1_f(B_m)\xrightarrow{\ \sim\ } H^1_f(A_m)
                           =\operatorname{Sel}_m(E_0/\mathbb Q).
```
The second triangle now gives
```math
Y/mY\longrightarrow
          \operatorname{Sel}_m(E_0/\mathbb Q)
               \longrightarrow H^1_f(V_m)\longrightarrow0 .
```
The first arrow sends the basis to the Kummer classes of $`bP_j`$. It is injective with image exactly $`E_0(\mathbb Q)/mE_0(\mathbb Q)`$, since $`p\nmid b t_0`$. Also $`H^0_f(B_m)=0`$ by the point torsion hypothesis and odd $`p`$, so $`H^0_f(V_m)=0`$. The ordinary Kummer sequence and duality give all of (14).

In particular the finite complexes are acyclic at every such prime with zero primary Sha, including 11 in the original example under the input of [`tame-transfer.md`](tame-transfer.md). This uses no claim that an arbitrary reduction of a compact Selmer complex has the finite conditions of (13). These conditions and the local lifts were specified directly at each $`p^k`$. Even an acyclic finite complex alone does not fix the normalization of a real comparison.
