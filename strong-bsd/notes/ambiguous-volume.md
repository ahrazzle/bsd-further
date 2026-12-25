# Recovering the real coefficient from rational lines at pairs of inert primes

**Research draft, 20 December 2026.** The proposed mean takes one specified rational line for each pair of inert primes. How to obtain those lines from data over the rationals remains open. The argument needs mathematical review and has no Lean verification.

Let $`N=389`$, $`E:y^2+y=x^3+x^2-2x`$, and $`K=\mathbb Q(\delta)`$ with $`\delta=\sqrt{-N}`$ in the upper half-plane. Write $`H_m`$ for the ring class field of $`\mathcal O_m=\mathbb Z+m\delta\mathbb Z`$. The symbol $`H(P)`$ without a subscript means the full canonical logarithmic $`x`$-height, extended to algebraic points. Use the optimal map $`\phi:X_0(N)\to E`$ taking infinity to $`O`$, and put
```math
\beta=\frac{12\deg\phi}{N+1}.
```
The ranks, the optimal quotient and the Manin constant inputs are as in §§1–2 of [`flag-volume.md`](flag-volume.md). We use standard CM reciprocity for proper invertible ideals with the cyclic level subgroup specified below.

The data in this note are **rational lines in groups of algebraic points**, one per pair of primes. Neither a generator nor an index in the saturated line is required. A height selection gives two integral points differing only by sign. Their absolute principal real logarithm recovers the leading coefficient by a positive mean. We do not identify these lines from the base rational Mordell–Weil lattice or evaluate the mean as a regulator.

## 1. The lines and the result

Take $`\mathcal P`$ to be the odd primes inert in $`K`$ with $`a_p=p+1-\#E(\mathbb F_p)`$ odd. These have density $`1/6`$, as checked in §2. For $`p,q\in\mathcal P`$ with
```math
p>q\ge\sqrt p
```
use the groups $`G_p=\operatorname{Gal}(H_{pq}/H_q)`$, $`G_q=\operatorname{Gal}(H_{pq}/H_p)`$, of orders $`p+1,q+1`$. Write $`c_p,c_q`$ for their respective unique involutions and $`\operatorname{Tr}_r=\sum_{\sigma\in G_r}\sigma`$. Put
```math
Y_m=\phi(i m/\sqrt N),\qquad
 Z_{p,q}=(1+c_q)Y_{pq},\qquad
 W_{p,q}=\left(1-\frac{\operatorname{Tr}_q}{q+1}\right)Z_{p,q}.
                                                               \tag{1}
```
The last expression lies in $`E(H_{pq})\otimes\mathbb Q`$. For sufficiently large $`p`$, these $`W_{p,q}`$ are nonzero, have trace zero in both prime variables and are pairwise orthogonal in the canonical height pairing for distinct pairs. Our input for each such pair is just
```math
\mathcal L_{p,q}=\mathbb Q W_{p,q}.
```

Given the line, form the set of $`Z\in E(H_{pq})`$ for which
```math
\begin{split}
 h_x(Z)&\le(\log p)^2,\qquad
        \left(1-\operatorname{Tr}_q/(q+1)\right)Z
                        \in\mathcal L_{p,q}\setminus\{0\},\\
 \operatorname{Tr}_q Z&=2a_q Y\quad\text{for some }Y\in E(H_p),\\
             |h_x(Y)-\beta\log p|&\le(\log p)^{1/4}.               \tag{2}
 \end{split}
```
Here $`h_x`$ is the absolute logarithmic Weil height of $`x`$, with $`h_x(O)=0`$. The set is finite by bounded degree and height. We will prove that for sufficiently large $`p`$ it consists **exactly of $`\pm Z_{p,q}`$**. In particular the points selected are in $`E(\mathbb R)^0`$ for our fixed complex embedding. Let $`b_{p,q}`$ be the absolute value of their principal logarithm in
$`(-\Omega_0/2,\Omega_0/2]`$ for the real Néron differential, where $`\Omega_0`$ is the period of $`E(\mathbb R)^0`$. Set $`b_{p,q}=0`$ if the input is zero or the indicated pair in the identity component is not uniquely selected. Then
```math
\boxed{\displaystyle
 C_E=\frac{L''(E,1)}2
   =\lim_{X\to\infty}\frac{144}{X}
       \sum_{\substack{p,q\in\mathcal P,\ p>q\ge\sqrt p\\ pq\le X}}
           (\log p)(\log q)\log(p/q)\ b_{p,q}.}                   \tag{3}
```
No real logarithm of a point tensored with $`\mathbb Q`$ is used. The absolute value removes the last sign. A line after extension to $`\mathbb Q_\ell`$ gives the same test on rational vectors if it is the indicated line after extension of scalars.

## 2. Torsion and a uniform minimum

There is no rational prime degree isogeny on $`E`$, by the finite Frobenius checks and Mazur's theorem in [`finite-tests.md`](finite-tests.md). Thus the action on $`E[\ell]`$ is irreducible for every prime $`\ell`$. We claim
```math
E(K^{\rm ab})_{\rm tors}=0.           \tag{4}
```
At $`N`$ the reduction is split multiplicative of discriminant valuation one. For odd $`\ell`$ the image of the absolute Galois group of $`K`$ on $`E[\ell]`$ contains a nontrivial transvection by Tate uniformization. Indeed adjoining the $`\ell`$-th roots of unity to $`K_N`$ gives ramification index over $`\mathbb Q_N`$ dividing $`2(\ell-1)`$, so the valuation of the Tate parameter is still prime to $`\ell`$. Adjoining its $`\ell`$-th root gives the asserted action. For $`\ell=2`$ first take the same transvection over $`\mathbb Q_N`$. The splitting field of $`4x^3+4x^2-8x+1`$ is real and disjoint from the imaginary quadratic field $`K`$, so restriction to $`K`$ preserves the entire image.

The Galois group over $`K`$ is normal in the group over $`\mathbb Q`$, so by irreducibility it contains two transvections with different fixed lines. In the basis of those lines the off-diagonal entries are $`a,b\ne0`$ in opposite triangular positions. The commutator has determinant one and trace $`2+(ab)^2`$, hence no eigenvalue one. This proves (4). At two the image is $`S_3`$ since it is irreducible and contains a transvection. For odd primes away from $`N`$, odd $`a_p`$ is equivalent to having no nonzero rational point of order two after reduction. Thus the Frobenius at two-torsion is a three-cycle. Disjointness with $`K`$ and Chebotarev give prime density $`(2/6)(1/2)=1/6`$, also in the prime number theorem with weight $`\log p`$.

We also need a positive constant $`\epsilon_E`$ such that
```math
H(P)\ge\epsilon_E\qquad
        (P\in E(H_m)\setminus\{O\},\ m\text{ prime to a fixed }l_0).
                                                               \tag{5}
```
Choose a sufficiently large good rational prime $`l_0\nmid 2N`$, and a prime $`v`$ of $`K`$ over it, with residue cardinality $`Q`$. In $`H_m/K`$, unramified at $`v`$, arithmetic Frobenius $`\sigma`$ is the same at every prime above $`v`$ by abelianity. Hence the point
```math
P'=(\sigma^2-a_v\sigma+Q)P,\qquad
              a_v=Q+1-\#E(\mathbb F_Q),
```
reduces to the identity at every such prime, by the finite-field Frobenius equation. It is nonzero by (4), since the polynomial has roots of modulus $`\sqrt Q>1`$ whereas $`\sigma`$ has finite order. The square denominator condition at these places gives $`h_x(P')\ge 2\log Q/[K:\mathbb Q]`$. The bounded difference $`h_x-H=O_E(1)`$ is uniform over algebraic points. Choose $`l_0`$ large enough to give $`H(P')\ge1`$. The triangle inequality for the canonical norm gives (5) with $`\epsilon_E=(1+|a_v|+Q)^{-2}`$. Pairs with one prime equal to $`l_0`$ form a finite set under $`p>q\ge\sqrt p`$.

## 3. The CM level and the trace

For odd $`m=ab`$ prime to $`N`$ with $`(a,b)=1`$, write
```math
\tau_{a,b}=\frac{ia}{b\sqrt N}.
```
Scale the lattice $`\mathbb Z+\tau_{a,b}\mathbb Z`$ by $`b\delta`$. It becomes
$`I_{a,b}=a\mathbb Z+b\delta\mathbb Z`$, since $`b\delta\tau_{a,b}=-a`$. Locally this is $`\mathcal O_{m,r}`$ away from $`r\mid a`$ and $`\delta\mathcal O_{m,r}`$ at $`r\mid a`$. Indeed at the latter primes $`b`$ and $`N`$ are units. Thus it is a proper invertible $`\mathcal O_m`$-ideal. The subgroup generated by $`1/N`$ in the original lattice becomes
```math
\mathfrak n_m^{-1} I_{a,b}/I_{a,b},\qquad
           \mathfrak n_m=(N,m\delta)\subset\mathcal O_m .
```
This follows locally at $`N`$ from $`b\delta/N=-b/\delta`$, a generator modulo the integral lattice there. At other primes the quotient is zero. This is the ramified ideal of norm $`N`$, prime to the conductor.

CM reciprocity for this cyclic subgroup puts the point of $`X_0(N)`$ over $`H_m`$ and acts by the ideal class on the lattice, carrying the subgroup along by the same ideal. For $`m=pq`$ the class kernel over $`\mathcal O_K`$ is
```math
\operatorname{Gal}(H_{pq}/H_1)
     \simeq \prod_{r=p,q}
          (\mathcal O_K/r\mathcal O_K)^\times/(\mathbb Z/r)^\times.
```
There is no further unit quotient since $`\mathcal O_K^\times=\{\pm1\}`$. Each factor is cyclic of order $`r+1`$ by inertness. The local class of $`\delta`$ has order two, since it is nonscalar with scalar square. Relative to $`I_{1,pq}`$, the lattice $`I_{a,b}`$ therefore toggles exactly the involutions $`c_r`$ for $`r\mid a`$. Either Artin convention gives these same involutions. In particular
```math
c_qY_{pq}=\phi(\tau_{p,q}),\qquad
 c_pc_qY_{pq}=\phi(\tau_{1,pq})=-Y_{pq}.
```
The last equality uses Fricke, which interchanges $`a,b`$. Its action on $`\phi`$ is negation because the sign of the functional equation is positive and $`\phi(0)=O`$ by the rational cuspidal torsion theorem and trivial torsion. Thus $`c_p Z_{p,q}=-Z_{p,q}`$ and $`c_q Z_{p,q}=Z_{p,q}`$.

Write $`P_m`$ for the modular point represented by $`im/\sqrt N`$. The $`q+1`$ relative conjugates of $`P_{pq}`$ over $`H_p`$ are exactly the $`q`$-Hecke neighbors of $`P_p`$, each once. Indeed the lattice at $`q\tau_{p,1}`$ gives one such neighbor with the indicated level. The inclusion of its lattice into that at $`\tau_{p,1}`$ has index $`q`$, and the dual isogeny carries the cyclic level subgroup onto the corresponding subgroup since $`(N,q)=1`$. This correspondence is defined over $`\mathbb Q`$. All $`q+1`$ relative ideal classes give distinct conjugates by proper ideal equivalence, exhausting its degree. Therefore
```math
\operatorname{Tr}_qY_{pq}=a_q Y_p,\qquad
 W_{p,q}=Z_{p,q}-\frac{2a_q}{q+1}Y_p .                           \tag{6}
```
This uses the eigenvalue on the optimal quotient, with the cusp at infinity mapping to $`O`$. In the same way the $`p+1`$ relative conjugates of $`P_p`$ over $`H_1`$ are precisely the $`p`$-Hecke neighbors of $`P_1`$.

## 4. The height of a CM value

We prove the needed absolute precision
```math
H(Y_p)=\beta\log p+O_E(1),\qquad
          H(Y_{pq})=O_E(\log(pq)).                              \tag{7}
```

**The modular invariant.** For fixed $`z`$ in the upper half-plane and large prime $`p`$, write $`M(w)=\max_{\gamma\in{\rm SL}_2(\mathbb Z)}\Im(\gamma w)`$. The $`p+1`$ neighbors have parameters $`pz`$ and $`(z+j)/p`$, $`0\le j<p`$. For $`U\ge1`$, a transformed height $`>U`$ for the latter parameters is equivalent to
```math
|c z+m|^2 < p\,\Im z/U,\qquad m=cj+dp,
```
with $`(c,d)=1`$. There is at most one primitive bottom row up to sign for a given $`j`$ with height $`>1`$, since a modular transformation with nonzero lower left entry takes a point of imaginary part $`>1`$ below height one. The bound gives $`|c|\ll_z\sqrt p<p`$, and $`c=0`$ cannot contribute here for large $`p`$. Hence a primitive pair $`(c,m)`$ with $`c\ne0`$ in this ellipse determines $`j`$ uniquely, and primitivity of $`(c,m)`$ agrees with that of $`(c,d)`$.

The ellipse has area $`\pi p/U`$. Counting primitive points by Möbius inversion of the ordinary area estimate with boundary error and dividing by two for sign, we obtain
```math
\#\{w\text{ in these }p+1\text{ neighbors}:M(w)>U\}
     =\frac{\pi p}{2\zeta(2)U}
        +O_z\!\left(1+\sqrt{p/U}\log(2+p/U)\right)               \tag{8}
```
for $`1\le U\le C_zp`$. The single neighbor $`pz`$ is absorbed by the error. In the inversion the possible divisors of a nonzero pair are $`O_z(\sqrt{p/U})`$, so the boundary terms sum to the displayed logarithmic bound, with the tail of the area series bounded by $`O_z(\sqrt{p/U}+1)`$. No neighbor exceeds $`C_zp`$ for a suitable constant, by the lattice minimum and the formula for imaginary parts.

On the fundamental domain $`\log^+|j(w)|=2\pi M(w)+O(1)`$, here using $`j(w)`$ for the modular invariant. Integrating (8) gives its average over these neighbors as $`6\log p+O_z(1)`$, since the integrated error is $`O_z(p)`$. The invariant at a CM point is an algebraic integer. The relative conjugates above each conjugate of $`P_1`$ are these neighbors at a fixed parameter, with only finitely many fixed parameters. It follows that
```math
h(j(P_p))=6\log p+O_E(1).
```

For $`m=pq`$ use all index-$`m`$ sublattices $`L'`$ of $`L=\mathbb Z+z\mathbb Z`$. These give the full cyclic Hecke correspondence since $`m`$ is squarefree. The two successive relative orbits in §3 give it with multiplicities. The transformed height for $`L'`$ is $`m\Im z/\lambda_1(L')^2`$. For a fixed nonzero $`v\in L`$, the number of such sublattices containing $`v`$ is $`\prod_{r\mid m,\ r\ {\rm prime}}(1+r\mathbf1_{v\in rL})`$, by counting lines modulo the two primes. For $`U\ge1`$ the number with transformed height $`>U`$ is therefore at most
```math
\sum_{d\mid m}d\,
          \#\{0\ne v\in dL:|v|^2<m\Im z/U\}
               \ll_z \frac mU\sum_{d\mid m}\frac1d\ll_z m/U.
```
The lattice count excludes zero, so the disk estimate holds even below the lattice minimum. The transformed heights are at most $`C_zm`$. Integration gives $`h(j(P_{pq}))\ll_E\log(pq)`$.

**Comparing the two maps.** On $`X_0(N)`$ the rational divisor
```math
D=(N+1)(x\circ\phi)^*(\infty)
                        -2\deg\phi\, j^*(\infty)
```
has degree zero, since $`\deg j=N+1`$. Let $`\iota(P)=[P-\infty]`$ on the Jacobian. By the identification of its dual with $`\operatorname{Pic}^0(X_0(N))`$ through pullback by $`\iota`$, the height of $`D`$ is a fixed linear Néron pairing in $`\iota(P)`$, up to $`O_E(1)`$ uniformly on algebraic points. Indeed a rigidified degree-zero line bundle on the Jacobian has additive canonical height differing from its Weil height by a bounded function, and the principal polarization identifies this additive height with a pairing against a fixed point. We may average over $`\operatorname{Gal}(H_p/H_1)`$. The heights of $`j(P_p)`$ and $`x(\phi(P_p))`$ are invariant, and the average of $`\iota(P_p)`$ is
```math
\frac{1}{p+1}T_p\iota(P_1).
```
This follows from §3 and the fact that all $`p+1`$ Hecke images of the cusp at infinity are that cusp. The norm of $`T_p`$ on the canonical height space is at most $`p+1`$. Indeed it is a pullback followed by a pushforward under the two degeneracy maps of degree $`p+1`$. Pushforward is adjoint to pullback for the principal polarizations, and each pullback scales norms by $`\sqrt{p+1}`$ since pushforward composed with it is multiplication by $`p+1`$. Thus the averaged linear pairing is bounded. This step removes a possible error of order $`\sqrt{\log p}`$.

We obtain
```math
(N+1)h_x(Y_p)=2\deg\phi\, h(j(P_p))+O_E(1).
```
For $`pq`$ the same argument works with the composition of the two Hecke operators divided by $`(p+1)(q+1)`$, again a contraction. The bounded height difference gives (7).

## 5. Recovering the integral lift

Take the real logarithm conventions and the function $`F`$ of §2 of [`flag-volume.md`](flag-volume.md). Choose the sign of $`\phi`$ so $`F`$ is its lifted logarithm on $`u\ge0`$. Since $`0<F(u)<1/2`$ for $`u>0`$, $`\Omega_0>1`$, and $`F(\log(pq))\to0`$ uniformly as $`p\to\infty`$, we have
```math
\log_0 Z_{p,q}=F(\log(pq))+F(\log(p/q))\in(0,\Omega_0/2)          \tag{9}
```
for large $`p`$. Here $`\log_0`$ is the principal real logarithm. The strict bound on the maximum of $`F`$ and the fixed period leave a uniform margin. In particular $`Z_{p,q}\ne O`$. From (6)–(7) and $`|a_q|\le2\sqrt q`$,
```math
H\left(\frac{2a_q}{q+1}Y_p\right)\ll_E (\log p)/q=o(1).
```
If $`W_{p,q}=0`$, (6) would contradict (5). Moreover $`c_p Z_{p,q}=-Z_{p,q}`$ gives $`\operatorname{Tr}_p W_{p,q}=0`$ since the group actions commute. The other trace vanishes by definition. In a common ring class field of squarefree conductor, the local class factor of a prime present in one pair and absent from another acts trivially on the latter point and has zero sum on the former. The height pairing is Galois invariant, proving the stated orthogonality.

By (6), (7) and Galois invariance of heights, $`H(Z_{p,q})\le4H(Y_{pq})\ll_E\log p`$, so $`Z_{p,q}`$ passes (2) with $`Y=Y_p`$. Any two candidates lie in the free lattice $`E(H_{pq})`$ and have norm $`O_E(\log p)`$. Both are within distance $`O_E(\sqrt{\log p/q})`$ of the same real line, by their trace equations and (2). Hence the area of their parallelogram is
```math
O_E((\log p)^{3/2}/\sqrt q)=o(1).
```
Two independent lattice vectors would generate a planar lattice with minimum squared length at least $`\epsilon_E`$ by (5), and area bounded below by a fixed positive constant by the disk packing bound. All candidates are consequently rational multiples of $`Z_{p,q}`$.

For $`Z=rZ_{p,q}`$, $`r\in\mathbb Q^\times`$, the trace equation gives $`Y=rY_p`$ in the rational vector space since $`a_q\ne0`$. By (2) and (7),
```math
|r|=1+O_E((\log p)^{-3/4}).
```
The denominator of $`r`$ divides the content of $`Y_p`$ in the free lattice $`E(H_p)`$, which is $`O_E(\sqrt{\log p})`$ by (5) and (7). Thus $`|r|=1`$ for large $`p`$. The torsion exclusion (4) gives equality of points up to sign, proving the claim about (2).

## 6. The positive mean

By (9) we may replace $`b_{p,q}`$ in (3) by $`F(\log(p/q))`$. Indeed the finitely many small exceptional pairs cost $`O_E(1/X)`$, and $`F(\log(pq))\ll_E e^{-\alpha pq}`$ with $`\alpha=2\pi/\sqrt N`$. All such corrections are absolutely summable even with the logarithmic weights.

Scale the two prime variables by $`\sqrt X`$. By §2 the measures
```math
\frac1{\sqrt X}\sum_{p\in\mathcal P}
                   (\log p)\,\delta_{p/\sqrt X}
```
tend on bounded intervals to Lebesgue measure divided by six. With $`0<u=\log(p/q)\le A`$, the support lies in a bounded square. The cutoff $`q\ge\sqrt p`$ then removes at most $`p\le e^{2A}`$. The function $`uF(u)`$ is bounded there and the remaining boundaries have measure zero. For $`j\le u<j+1`$, $`j\ge A`$, the conditions give
$`p\le\sqrt X e^{(j+1)/2}`$ and $`q\le\sqrt X e^{-j/2}`$. The product of the two weighted prime counts is $`O(X)`$ by Chebyshev's estimate. The remaining weight is $`O_E((j+1)e^{-\alpha e^j})`$, summable uniformly after division by $`X`$.

Writing $`x=p/\sqrt X`$, $`y=q/\sqrt X`$ for the scaled variables, the limiting integral before the factor 144 is
```math
\frac1{36}\int_{\substack{x>y>0\\xy\le1}}
          \log(x/y) F(\log(x/y))\,dx\,dy
          =\frac1{72}\int_0^\infty uF(u)\,du
          =\frac{C_E}{144}.
```
The change of variables $`xy,\log(x/y)`$ has inverse Jacobian $`1/2`$. The last identity is (2) of the modular lift count. This proves (3).

The construction uses lines with the actual CM and trace labels in (1). Producing merely one line in a larger trace-zero space leaves an identification problem. The proof does not show that the base Selmer data determine these particular lines, nor does it compare the positive mean to $`\Omega R\#\mathrm{Ш}`$. In particular recovery of a scalar inside each line by (2) is separate from any arithmetic evaluation of the global mean.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
