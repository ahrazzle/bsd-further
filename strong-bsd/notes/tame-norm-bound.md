# Sharp tame character bounds and growth of the elementary divisors

Use the proposed integral Kato estimate (1) of [`prime-selmer-local.md`](prime-selmer-local.md) and its hypotheses. Here is a strengthening of the field argument of [`prime-selmer-fields.md`](prime-selmer-fields.md). The local point counts at the ramified primes can be arbitrary. The comparison can also detect how a **nonzero** base Tate–Shafarevich group grows, including when that group already has elements of order higher than the coefficient prime.

## 1. The cyclic bound

Let $`p`$ be odd and $`A/\mathbb Q`$ an elliptic curve of rank $`r`$ with full image on $`T_p A`$, good or multiplicative reduction at $`p`$, and geometric component order at $`p`$ prime to $`p`$. Assume that $`X_0=\mathrm{Ш}(A/\mathbb Q)[p^\infty]`$ is finite. Put
```math
X_0\simeq\bigoplus_{i=1}^{k}\mathbb Z/p^{e_i},
         \qquad e_i\ge1,\qquad d=r+k=\dim_{\mathbb F_p}\operatorname{Sel}_p(A/\mathbb Q).
```
Take a cyclic extension $`F/\mathbb Q`$ of degree $`p^a`$ with conductor prime to $`pN_A`$, allowing composite conductor. For $`0\le j\le a`$ let $`F_j`$ have degree $`p^j`$, $`S_j=\operatorname{Sel}_{p^\infty}(A/F_j)`$, $`X_j=\mathrm{Ш}(A/F_j)[p^\infty]`$. For $`1\le j\le a`$ let $`\chi_j`$ have order $`p^j`$ in the character group, and use its primitive conductor. Define
```math
\Theta_j=\tau(\bar\chi_j)L(A,\chi_j,1)/\omega_A,\qquad
          b_j=v_{\zeta_{p^j}-1}(\Theta_j),
```
where $`\omega_A`$ is the connected real period. Write $`\ell_p`$ for length over $`\mathbb Z_p`$. Suppose every $`\Theta_j\ne0`$. Then the proposed conclusions are
```math
\begin{aligned}
     \operatorname{rank}A(F_j)&=r,\qquad X_j\text{ is finite},\\
    \dim_{\mathbb F_p}X_{j-1}[p]
       &\le \ell_p X_j-\ell_p X_{j-1}\le b_j-r.                    \tag{1}
 \end{aligned}
```

If $`b_j=d`$ for every $`j`$, one has the exact structure
```math
\boxed{\displaystyle X_j\simeq\bigoplus_{i=1}^{k}
                                   \mathbb Z/p^{e_i+j}.}            \tag{2}
```
Restriction identifies $`X_{j-1}`$ with $`pX_j`$. Corestriction induces an isomorphism $`X_j/X_j[p]\simeq X_{j-1}`$. The relative norm on $`X_j`$ is multiplication by $`p`$. This does not assert that the Galois action on $`X_j`$ is trivial.

When all geometric component orders are prime to $`p`$, assume also analytic rank $`r`$ on the base. With the normalization $`\mathcal B`$ of [`tame-plane.md`](tame-plane.md) §3, one gets
```math
v_p(\mathcal B_{F_j}/\mathcal B_{\mathbb Q})
                       =\sum_{i=1}^j(b_i-r).
```
Indeed the product of the nontrivial Gauss-normalized values over each primitive orbit is its rational norm, of valuation $`b_i`$ by total ramification and residue degree one. Pairing inverses removes Gauss sums up to conductors. The discriminant, finite component and torsion factors are $`p`$-units and the differential stays minimal. The free regulator gains valuation $`jr`$ by the point index below. In particular (2) gives the relative leading-term comparison at $`p`$.

## 2. No loss at a ramified prime

The kernel estimate is
```math
\ell_p\ker(S_j\longrightarrow S_{j-1})\le b_j       \tag{3}
```
for corestriction, including when $`p\mid\#A(\mathbb F_q)`$ at a ramified prime $`q`$. Use $`W=A[p^\infty]`$, $`G_i=\operatorname{Gal}(F_i/\mathbb Q)`$, $`W_i=W\otimes_{\mathbb Z_p}\mathbb Z_p[G_i]`$, with diagonal action. The integral kernel sequence is
```math
0\to W\otimes\mathbb Z_p[\zeta_{p^j}](\bar\chi_j)
                              \longrightarrow W_j\longrightarrow W_{j-1}\to0 .
```
Choose the embedding for the character to identify the lattice kernel. See [`prime-selmer-fields.md`](prime-selmer-fields.md) §1 for the factorization by the cyclotomic polynomial and the Shapiro identification with corestriction. Global invariants of all $`W_i`$ vanish by the commutator subgroup on $`A[p]`$ and abelianity. A class in the kernel thus has a unique global lift to degree one of the left term.

Kato's group $`\mathcal S`$ in §14.8 of [the original paper](https://www.numdam.org/article/AST_2004__295__117_0.pdf) uses the **unramified** condition away from $`p`$ on the discrete coefficients. The lift need only have trivial restriction to inertia. At $`q\ne p`$ the middle class is locally zero since local points tensored with $`\mathbb Q_p/\mathbb Z_p`$ give zero there. The map
```math
W_j^{I_q}\longrightarrow W_{j-1}^{I_q}
                                                                         \tag{4}
```
is surjective. When the field is unramified at $`q`$, lift a group-ring basis to split the map on inertia. When the field is ramified, $`A`$ has good reduction there, so inertia acts trivially on $`W`$. Its invariant vectors are exactly lists in $`W`$ constant on each inertia orbit. An orbit sum at level $`j`$ maps to the corresponding orbit sum at level $`j-1`$ multiplied by the ratio of the orbit sizes, either $`1`$ or $`p`$. Every lower orbit occurs and $`W`$ is divisible. This proves (4) and injectivity on inertia cohomology from the left term to the middle term in degree one. Hence the lift is unramified. Requiring it to vanish on the full decomposition group would introduce an unnecessary local index. In particular this removes the factor three charged as an upper bound in [`tame-ramified.md`](tame-ramified.md) §3.

At $`p`$ the extension is unramified. Use the integral argument in [`prime-selmer-fields.md`](prime-selmer-fields.md) §1. In brief, the trace on completed point groups between the induced terms is onto, by the connected norm and the prime-to-$`p`$ component hypothesis. Lift the local middle class by a rational finite class. Subtract an integral finite class lifting its integral projection to arrange zero projection. Rational splitting then supplies a finite lift in the kernel. The discrepancy with the prescribed lift is a connecting class of a local invariant of $`W_{j-1}`$. Lift that invariant rationally. Its coboundary is integral and finite, so comes from a completed point class. Lift this integral finite class by the same trace surjectivity and adjust by an integral coboundary to have the prescribed projection on cochains. Subtract it from the coboundary of a rational lift in the middle term. This produces a rational finite cocycle in the left vector space representing the connecting class after reduction. Thus the prescribed lift satisfies the finite condition too.

The global lift lies in $`\mathcal S`$. The integral estimate applies and the residue field of $`\mathbb Z_p[\zeta_{p^j}]`$ has size $`p`$, proving (3).

## 3. Passing through the point subgroup

By (3), the Selmer corank cannot increase. At the base it is $`r`$. The $`r`$ independent points remain independent, so the rank is constant and the Tate–Shafarevich groups in the $`p`$-primary sequences are finite, by induction. In particular the free point lattice over the top field has trivial Galois action. Restriction from the ground field has index prime to $`p`$ there. Indeed if $`pP`$ is rational then every difference $`\sigma P-P`$ is a $`p`$-torsion point and is zero. Torsion of order prime to $`p`$ makes no difference after $`p`$-completion. Thus the map by corestriction between successive divisible point subgroups is multiplication by $`p`$ in common coordinates. It is onto with kernel of order $`p^r`$.

Write $`Y=X_j`$, $`X=X_{j-1}`$, $`H=\operatorname{Gal}(F_j/F_{j-1})`$, $`R=\operatorname{res}`$ and $`C=\operatorname{cor}`$ at this step. The map $`R:X\to Y`$ is injective. Its kernel lies in $`H^1(H,A(F_j))`$, zero since the free quotient has trivial action and the finite torsion has order prime to $`p`$. The perfect Cassels–Tate pairings on the finite primary groups make $`C`$ adjoint to $`R`$. Thus $`C`$ is onto. Now the kernel sequence for corestriction on points, Selmer groups and Sha gives
```math
\ell_p Y-\ell_p X=\ell_p\ker(C:Y\to X)
                    =\ell_p\ker(S_j\to S_{j-1})-r.
```
Since $`CR=p`$, the kernel contains $`R(X[p])`$. This proves (1).

## 4. Equality fixes every elementary divisor

Suppose $`b_j=d`$ throughout. Inductively suppose $`X`$ has $`k`$ elementary divisors, as it does at the first step. The two bounds in (1) force
```math
\ker C=R(X[p]),\qquad
               \ker N_H=R(X[p]),\qquad N_H=RC=\sum_{h\in H} h.
```
In particular the kernel of the norm is fixed by $`H`$. For a generator $`\sigma`$ put $`T=\sigma-1`$. On $`Y[p]`$ one has $`T^p=0`$ and $`N_H=T^{p-1}`$. A Jordan block of size at least two would put a vector of height two in $`\ker N_H`$ moved by $`\sigma`$, since $`p`$ is odd. Hence $`T=0`$ on $`Y[p]`$. We have proved
```math
Y[p]=R(X[p]),\qquad  Y/Y[p]\xrightarrow[\ C\ ]{\sim}X .
```
There are $`k`$ elementary divisors upstairs. Taking the quotient by $`Y[p]`$ lowers each exponent by one and leaves $`k`$ nonzero factors. Thus every exponent increases by one on passage from $`X`$ to $`Y`$, proving (2).

The pairing identifies $`Y/pY`$ with the dual of $`Y[p]`$. Thus $`TY\subseteq pY`$ and $`N_HY\subseteq pY`$. The two latter groups have the same size $`\#X`$, so
```math
R(X)=N_HY=pY .
```
The action of $`H`$ fixes the restriction image pointwise. Consequently $`pT=T^2=0`$ and $`N_H=p+\binom p2 T=p`$. This also gives compatible paired coordinates on the whole tower. Choose a symplectic decomposition of the finite alternating group at the top into hyperbolic pairs with entries $`1/p^{e_i+a}`$ in $`\mathbb Q_p/\mathbb Z_p`$, one entry per pair of equal exponents. Apply $`C`$ down the tower. At every step
```math
\langle Cy,Cz\rangle_{j-1}
             =\langle y,RCz\rangle_j=p\langle y,z\rangle_j .
```
The resulting generators give the required decompositions since $`C`$ is the quotient by the subgroup killed by $`p`$. Thus corestriction reduces coordinates and restriction multiplies lifted coordinates by $`p`$.

## 5. Detecting all the sharp valuations at once

Suppose the primitive conductors all coincide with $`m`$. Assume the group of characters is generated by $`\chi_a`$ and use powers of it for the lower characters. Assume there is $`P(Z)\in\mathbb Z_p[Z]`$ with
```math
\Theta_j=P(\zeta_{p^j}-1) \quad (1\le j\le a).
```
For example sum the real modular symbols in connected period units over the unit residues, replacing each weight $`\bar\chi_a(x)=\zeta_{p^a}^{t(x)}`$ by $`(1+Z)^{t(x)}`$ with $`0\le t(x)<p^a`$. This works when the symbols in the sum are $`p`$-integral. A separate unit factor at each evaluation will give the same test.

If $`b_1=d<p-1`$, all coefficients below degree $`d`$ vanish modulo $`p`$ and the coefficient in degree $`d`$ is a unit. Indeed all terms below degree $`p-1`$ with unit coefficient have distinct valuations at $`\zeta_p-1`$, and the remaining terms have valuation at least $`p-1`$. At every higher level $`v_{\zeta_{p^j}-1}(p)=p^{j-1}(p-1)>d`$. Thus $`b_j=d`$ for every $`j`$. For $`d=p-1`$ the same proof works provided $`P(0)\in p^2\mathbb Z_p`$. This constant term matters already for a cubic character.

## 6. An independent constraint on the action in rank zero

Suppose $`r=0`$. Then for each $`j`$, with $`G_j=\operatorname{Gal}(F_j/\mathbb Q)`$,
```math
\frac{\#X_j^{G_j}}{\#X_0}
      =\prod_{v}\#\left(A(\mathbb Q_v)/
                     N_{(F_j)_w/\mathbb Q_v} A((F_j)_w)\right)[p^\infty],
                                                        \tag{5}
```
where $`w`$ is any place over $`v`$ and the cardinality is taken after passing to the primary subgroup. Indeed restriction identifies the $`p`$-primary Weil–Châtelet group over the base with the invariants upstairs by inflation–restriction, since $`A(F_j)`$ is finite of order prime to $`p`$. Global localization on the base is onto the direct sum of local Weil–Châtelet groups on $`p`$-primary parts. By Poitou–Tate its obstruction is dual to the compact Selmer group of the dual curve, zero by base rank zero and finiteness of $`X_0`$. This also follows by passing to the direct limit in the finite Selmer localization sequences. Thus $`X_j^{G_j}/R(X_0)`$ is the direct sum of the local kernels of restriction. Local Tate duality identifies their duals with the norm quotients in (5).

If the geometric component orders are prime to $`p`$, every unramified norm is onto on $`p`$-primary completions by the connected norm, including at $`p`$. The real places split. At a ramified prime $`q`$, the curve has good reduction and $`q\ne p`$. The formal group contributes nothing. On the finite residue group the norm is the residue norm followed by multiplication by the ramification index $`e_q`$. The residue norm is onto by Lang's theorem and the cyclic finite-group norm sequence. Thus the local order in (5) is
```math
\#A(\mathbb F_q)[e_q].
```
In particular when these orders are all one and $`k>0`$, (2) forces nontrivial action in every positive layer. If they multiply to $`p^{jk}`$, (2) forces trivial action in that layer.
