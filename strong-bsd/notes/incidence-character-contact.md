# Large Fourier coefficients of the contact test

Fix a degree $`m\ge5`$ embedding of a genus-one curve $`C`$ by a complete linear system $`|L|`$ over $`\mathbb F_p`$. Use $`a=m-2`$ and the weights $`\lambda,\tau`$ of [`incidence-character-covers.md`](incidence-character-covers.md), extended by zero at the zero section. Let
```math
\sigma=\lambda-\tau,\qquad \eta=\lambda^2,\qquad
            \widehat h(v)=\sum_{s\in V}h(s)e^{2\pi i v(s)/p},
            \quad V=H^0(C,L).
```
Write $`n=\#C(\mathbb F_p)=p+1-a_p`$, which equals the number on its Jacobian. We use an origin to identify the curve with the elliptic curve and write $`T`$ for the sum class of $`L`$. Such an origin exists over a finite field by the Hasse–Weil bound.

For a **nonzero** functional $`v\in V^*`$ the unnormalized transform satisfies
```math
\boxed{\begin{aligned}
         \widehat\sigma(v)&=p^2\mathbf1_{[v]\in C(\mathbb F_p)}
                                       +O_m(p^{3/2}),\\
         \widehat\tau(v)&=O_m(p),\\
         \widehat\lambda(v)&=p^2\mathbf1_{[v]\in C(\mathbb F_p)}
                                       +O_m(p^{3/2}).
 \end{aligned}}                                                    \tag{1}
```
Here $`C\subset\mathbb P(V^*)`$ is the given embedding. Thus the exceptional directions form exactly the embedded curve for sufficiently large $`p`$, even though sections passing the contact test are supported on a surface in the dual projective space. The constants are uniform in the curve and bundle. The main point of the proof is to exclude extra components for **every** $`v`$ off the curve.

## 1. Counting the transform

Use the subspaces
```math
S_P=H^0(L(-a[P])),\qquad
      \ell_{P,Y}=H^0(L(-a[P]-[Y])).
```
Their dimensions are two and one by Riemann–Roch. For a given $`v`$, put
```math
\begin{aligned}
   B(v)&=\#\{P:v|_{S_P}=0\},\\
   N(v)&=\#\{(P,Y):v|_{\ell_{P,Y}}=0\},\\
   I(v)&=\#\{(P,Y):aP+2Y=T,\ v|_{\ell_{P,Y}}=0\},\qquad J=I(0).
 \end{aligned}
```
The variables in these counts range over rational points of the finite field. Then
```math
\begin{aligned}
       \widehat\sigma(v)&=p N(v)-p^2 B(v)-n(n-1),\\
       \widehat\eta(v)&=p^2 B(v)-n,\\
       \widehat\tau(v)&=p I(v)-J.
 \end{aligned}                                                      \tag{2}
```
Indeed on nonzero $`s`$ the difference of the two sums of subspace indicators for $`\ell_{P,Y}`$ and $`S_P`$ counts distinct rational residual points minus one on contact sections, and is zero elsewhere. Subtract its value $`n(n-1)`$ at zero times the point mass there. The other two functions use the $`S_P`$'s alone and the lines with $`aP+2Y=T`$, respectively, again removing the zero vector. Orthogonality gives (2) in all characteristics.

In particular
```math
\widehat\sigma(0)=-(p-1)n a_p,\qquad
   \widehat\eta(0)=(p^2-1)n,\qquad \widehat\tau(0)=(p-1)J.          \tag{3}
```
For odd $`m`$, $`J=n`$ by a unimodular change of variables. For even $`m`$, $`J=n\#\{U:2U=T\}`$.

For $`v`$ representing evaluation at $`R`$ the three possible points of support are $`P,Y,T-aP-Y`$. By inclusion-exclusion,
```math
B(v)=1,\qquad
        N(v)=3n-2-\#\{P:aP=T-2R\}+\mathbf1_{mR=T}.                \tag{4}
```
Indeed $`|L(-a[P])|`$ is base-point free, so only $`P=R`$ gives a vertical fiber. For $`I(v)`$ require $`P=R`$ or $`Y=R`$ in $`aP+2Y=T`$. This gives $`I(v)\le4+a^2`$, proving (1) on the curve.

## 2. A divisor on the product

We now work over an algebraically closed field of characteristic zero or $`p>16m^4`$. Write $`E`$ for the curve with origin. A functional $`v\ne0`$ pulls back its hyperplane by the morphism
```math
(P,Y)\longmapsto \ell_{P,Y}
            \quad\text{with divisor}\quad a[P]+[Y]+[T-aP-Y].
```
Write $`D_v`$ for this pullback on $`E^2`$. It is a proper divisor. In fact the sections $`a[P]+[R]+[T-R-aP]`$, as $`P`$ varies for a fixed $`R`$, span $`H^0(L(-[R]))`$. To see this, remove $`[R]`$ and choose a point $`P_0`$ with $`T-R-aP_0\ne P_0`$. In a local parameter for $`P`$ at $`P_0`$, the first $`a+1`$ Taylor coefficients of a local lift of the section vanish to orders $`a,a-1,\ldots,0`$ at $`P_0`$. In a common parameter $`X`$ on the curve and $`t`$ at the moving point, the factor $`(X-t)^a`$ times a unit gives these orders. They give a basis. Allowing all $`R`$ proves properness. It also proves that a constant graph $`Y=R`$ in $`D_v`$ forces $`[v]`$ to be evaluation at $`R`$.

Taking evaluation at the origin to calculate the divisor class gives
```math
D_v\sim a\{P=O\}+\{Y=O\}+\{aP+Y=T\}.
```
Consequently the intersections with $`\{P=O\},\{Y=O\}`$ and the self-intersection are
```math
2,\qquad a(a+1),\qquad 2am .                    \tag{5}
```
The last two use $`\deg[a]=a^2`$. Remove the vertical fibers with their full multiplicities, of total multiplicity $`z`$. The remaining divisor $`H_v`$ is finite of degree two over the first factor. It has arithmetic genus $`1+am-2z`$ by adjunction.

**Geometric claim.** For $`[v]\notin E`$, the horizontal divisor $`H_v`$ is integral. We prove the claim in the next two sections.

## 3. Fixed points of a putative splitting

Suppose the claim fails. Then $`H_v`$ consists of two graphs $`Y=f(P),g(P)`$, possibly the same graph twice. Indeed a component of degree one over the smooth base is isomorphic to it since it is finite and birational. On a nonvertical fiber the divisor of degree two is exactly the residual divisor of the section selected by $`v`$ in the pencil. This follows by pulling back a point of the degree-two pencil along its morphism from the curve. Thus
```math
f(P)=uP+R,\quad g(P)=wP+S,\quad
  f(P)+g(P)=T-aP,\quad u+w=[-a],
```
where $`u,w`$ are endomorphisms. Neither map is constant by §2. In the notation of (5),
```math
z+\deg u+\deg w=a(a+1).                    \tag{6}
```
Write $`\alpha,\beta`$ for their tangent scalars on the common tangent space at the origin, using translations. In particular $`\alpha+\beta=-a`$. Each is nonzero. In positive characteristic the degrees in (6) are below $`p`$, so both maps are separable.

We first prove that the two fixed point sets coincide. Suppose $`f(P_0)=P_0`$ and $`g(P_0)\ne P_0`$. Take the family of sections
```math
a[P]+[f(P)]+[g(P)]
```
annihilated by $`v`$, with a local lift having nonzero value as a vector at $`P_0`$. The constant term in $`t`$ has order $`a+1`$ in $`X`$ at $`P_0`$. The coefficient of $`t`$ has order exactly $`a`$, since $`a+\alpha=-\beta\ne0`$. They span $`S_{P_0}`$, so $`v`$ kills it. The jets of orders $`0,\ldots,a-1`$ at $`P_0`$ realize $`V/S_{P_0}`$, by Riemann–Roch. In a local frame write $`v`$ as a combination of coefficient functionals up to order $`s\le a-1`$, with the coefficient at $`s`$ nonzero.

The term of least possible degree $`a+1-s`$ in $`t`$ after applying $`v`$ comes only from that last functional applied to
$`(X-t)^a(X-\alpha t)`$ times a nonzero constant. Its vanishing gives
```math
\binom{a}{s}\alpha+\binom{a}{s-1}=0,\qquad
                   (a+1-s)\alpha+s=0 .                           \tag{7}
```
A binomial coefficient with negative lower index is zero. The endomorphism $`[a+1-s]u+[s]`$ therefore has zero differential. Its degree is at most
```math
((a+1-s)\sqrt{\deg u}+s)^2<16m^4
```
by the degree norm, so it is zero also in positive characteristic. Hence $`u=[-k]`$ for $`k=s/(a+1-s)`$, a positive integer. Integrality follows for instance from $`\deg u=k^2\in\mathbb Z`$. Thus $`k\le(a-1)/2`$, whereas $`w=[-(a-k)]`$. The latter affine map has $`(a-k+1)^2`$ fixed points, more than the $`(k+1)^2`$ for the first map. These counts are geometric, with the multiplications separable by the characteristic bound. Applying (7) with the roles exchanged at an extra fixed point would give $`a-k\le(a-1)/2`$, a contradiction. The argument proves the asserted equality of fixed point sets.

## 4. Simultaneous collisions

Put $`U=1-u,\ W=1-w`$ in the endomorphism ring, so $`U+W=[m]`$. Both are nonzero. Otherwise one fixed point set is empty or the whole curve, and the other is a nonempty finite set. They have degree below $`p`$ in positive characteristic by (6) and the norm bound. Their fixed point equations $`UP=R,\ WP=S`$ thus have the same positive number $`h`$ of solutions, and
```math
\deg U=\deg W=h.
```
The kernels coincide, by translating by a common solution. They agree as group schemes by separability. Factoring through the quotient by the common kernel gives $`W=A U`$ with $`A`$ an automorphism of the elliptic curve fixing the origin. Consequently
```math
\frac{m^2}{h}=\deg(1+A)\in\{1,2,3,4\}.
```
Here the upper bound follows from the norm inequality. Also $`W=U^\vee`$ under the principal polarization. Indeed taking degrees in $`W=[m]-U`$ gives $`\operatorname{Tr}(U)=m`$. Therefore
```math
(1-\alpha)(1-\beta)=h\ \text{in the field},\quad
          \deg u=\deg w=1-m+h,\quad
          z=m(m-1)-2h.                                            \tag{8}
```
Nonnegativity leaves only degrees three and four for $`1+A`$.

At a common fixed point all $`m`$ points collide. The local family of sections now has initial homogeneous form, up to a unit,
```math
(X-t)^a(X-\alpha t)(X-\beta t).
```
If a fiber here is not vertical in $`D_v`$, the coefficient of $`t^2 X^{m-2}`$ in this form must vanish. Indeed the coefficient of $`t^2`$ has order at least $`m-2`$ at the point. If it has exactly that order, it and the constant section in $`t`$ span $`S_{P_0}`$, contradicting nonverticality. Thus
```math
\alpha\beta=\frac{a(a+1)}2,\qquad
                 h=\frac{m(m-1)}2\ \text{in the field}.             \tag{9}
```
If $`\deg(1+A)=3`$, (8) gives $`z<h=m^2/3`$, so at least one of the $`h`$ fibers is not vertical. But (9) disagrees with $`h=m^2/3`$ since $`m>3`$ and the characteristic is zero or larger than $`16m^4`$.

Finally $`\deg(1+A)=4`$ gives $`\deg(1-A)=0`$ by the parallelogram identity. Thus $`U=W`$, the affine maps coincide, and $`\alpha=\beta=-a/2`$. Formula (9) is impossible, so take a vertical fiber at a common fixed point. With the jet index $`0\le s\le a-1`$ of §3, use the coefficient of $`t^{m-s}X^s`$ in the homogeneous form. Its vanishing gives
```math
\binom{a}{s-2}-a\binom{a}{s-1}
                      +\alpha\beta\binom{a}{s}=0,\qquad
              \frac{a^2}4=\frac{(a+1)s}{a+2-s}.
```
Hence $`(a+2)s=a^2`$ in the field and therefore as integers by the bounds. This would force $`a+2\mid4`$, impossible. This proves the geometric claim, including the possibility of a nonreduced horizontal divisor.

## 5. Estimating both traces

Return to the finite field, initially with $`p>16m^4`$ and $`[v]`$ off the embedded curve. By the claim and (5) the normalization of $`H_v`$ is geometrically integral of genus at most $`1+am`$. The point count changes by $`O_m(1)`$ on normalization. For example the quotient of the normalized structure sheaf by the original one has length the drop in genus, bounding the number of singular points and the total excess number of branches. Hasse–Weil gives
```math
\#H_v(\mathbb F_p)=p+1+O_m(\sqrt p).
```
The $`B(v)`$ rational vertical fibers each contribute $`n`$, with at most two overlaps with the horizontal divisor per fiber. By (5) there are at most $`a(a+1)`$ of them. Thus
```math
N(v)=B(v)n+p+1+O_m(\sqrt p).
```
Substituting in (2) proves the first estimate of (1). The vertical terms of size $`p^2 B(v)`$ cancel. In contrast the transform of $`\eta`$ retains these terms.

For $`I(v)`$ intersect $`D_v`$ with $`aP+2Y=T`$. No component is shared. This second divisor has no vertical component, and on a general fiber the degree-two divisor from $`H_v`$ has distinct points by separability and integrality. A point on the second divisor would be a double point of that residual pair. The intersection number, using (5) or the three summands of the class of $`D_v`$, is $`4a+a^2+a^2=2am`$. Thus $`I(v)\le 2am`$ and (2) proves the other estimates. The finitely many smaller characteristics may be absorbed in the constants by the elementary counts in (2). This completes (1).

The finite checks in [`incidence-character-contact.py`](../checks/incidence-character-contact.py) compare the subspace calculation with Taylor expansions of sections in explicit models, including at ramification, and compute complete Fourier sums. They check (2)–(4). The uniform estimates use the geometric argument above.
