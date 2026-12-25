# Selmer bounds on the character components detected by the two-prime points

**Research draft, 20 December 2026.** The proposed bounds apply only to character components on which the specified point is nonzero, under the hypotheses in §1. Equality requires a further nonvanishing condition. The argument needs mathematical review and has no Lean verification.

Use $`E:y^2+y=x^3+x^2-2x`$, $`N=389`$, $`K=\mathbb Q(\sqrt{-N})`$, the ring class fields $`H_f`$ and the normalized modular parametrization $`\phi`$ as in [`ambiguous-descent.md`](ambiguous-descent.md). The descent at an extra prime gives two different bounds. One application of reciprocity controls the exponent. To control the order we use successive changes of local conditions, adapting §§4–5 of [`mixed-35.md`](mixed-35.md). The initial class here has positive conjugation sign and the base field is the full ring class field. The relevant real character pairs need not be faithful.

## 1. The bound and its scope

Let $`p,q`$ be distinct odd inert primes, $`p,q\equiv1\bmod4`$, prime to $`N`$, and set
```math
n=pq,\qquad H=H_n,\qquad G=\operatorname{Gal}(H/K),
             \qquad |G|=22(p+1)(q+1).
```
Use $`c`$ for complex conjugation, $`c_q`$ for the local involution and $`\operatorname{Tr}_q`$ for the sum of the $`q+1`$ elements of the local factor over $`H_p`$. Define
```math
Y_f=\phi(i f/\sqrt N),\qquad
 A_q=\frac{q+1}2(1+c_q)-\operatorname{Tr}_q,\qquad
 X=A_qY_n\in E(H).
```
This is $`(q+1)W_{p,q}/2`$ from the line construction. For the primes and size range of the descent note the line is nonzero for sufficiently large $`p`$.

Fix any odd prime $`\ell\nmid |G|`$ and a character $`\chi:G\to\overline{\mathbb Q}_\ell^\times`$. Let $`O_\chi=\mathbb Z_\ell[\chi(G)]`$, an unramified discrete valuation ring, and write $`e_\chi=|G|^{-1}\sum_g\chi(g)^{-1}g`$. Our hypothesis on the character is
```math
X_\chi=e_\chi X\ne0
                  \quad\text{in } B_\chi=e_\chi(E(H)\otimes O_\chi).
```
Put $`t=\max\{j:X_\chi\in\ell^j B_\chi\}`$. Then $`B_\chi`$ is free of rank one, and
```math
\begin{split}
 \mathcal A_\chi
   &:= e_\chi(\mathrm{Ш}(E/H)[\ell^\infty]\otimes_{\mathbb Z_\ell}O_\chi)
         \simeq \bigoplus_{i=1}^s (O_\chi/\ell^{d_i})^2,
       \qquad d_1\ge\cdots\ge d_s>0,\\
                 &\hspace{24mm}\sum_i d_i\le t .
 \end{split}                                                       \tag{1}
```
The empty list is allowed. Thus
```math
|\mathcal A_\chi|
            \mid \#(B_\chi/O_\chi X_\chi)^2
                          = |O_\chi/\ell|^{2t}.                   \tag{2}
```
This is an individual character statement after scalar extension. For comparison, the first annihilator argument gives only $`d_1\le t`$ when the list is nonempty. Two pairs of length one, for instance, have exponent $`\ell`$ and length four. Such an exponent bound alone would not prove (2) for $`t=1`$.

The hypothesis on $`X_\chi`$ implies $`\chi\ne\chi^{-1}`$. Indeed $`c_qX=X`$ and $`\operatorname{Tr}_q X=0`$, whereas the unique quadratic character on the cyclic factor of order $`q+1`$ takes value $`-1`$ at $`c_q`$ since $`v_2(q+1)=1`$. In particular there is no assertion for the trivial character. No analytic rank or finiteness over $`H`$ is assumed in (1).

## 2. Evaluation of arbitrary Selmer classes

Fix $`a\ge1`$, $`m=\ell^a`$, $`R_0=\mathbb Z/m`$, $`V=E[m]`$. For any finite $`\operatorname{Gal}(H/\mathbb Q)`$-stable $`R_0`$-submodule $`\mathcal T\subset H^1(H,V)`$, each $`c`$-equivariant linear map $`u:\mathcal T\to V`$ is realized by evaluation on arithmetic Frobenius at a place of $`H`$ over an auxiliary prime $`r`$, with Frobenius over $`\mathbb Q`$ acting by $`c`$ on $`H`$ and $`V`$. One may exclude any fixed finite list of primes. In particular $`r`$ is inert in $`K`$, $`r+1\equiv a_r\equiv0\bmod m`$, and the local residue field is $`\mathbb F_{r^2}`$.

We justify the two extensions of §3 of the descent note, to odd $`\ell`$ and to a possibly nonfree module of cohomology classes. The residual image over $`H`$ contains $`{\rm SL}_2(\mathbb F_\ell)`$. At $`N`$ the ramification index of $`H/\mathbb Q`$ is two, because $`H/K`$ is unramified there. Even after adjoining $`\mu_\ell`$ that index divides $`2(\ell-1)`$, prime to $`\ell`$. The Tate parameter has rational valuation one, so its $`\ell`$-th root gives a nontrivial transvection. Normality over $`\mathbb Q`$ and the absence of rational prime isogenies, checked in [`finite-tests.md`](finite-tests.md), supply another transvection with a distinct line. These generate the required subgroup. An image element lifting $`-I`$ raised to $`\ell^{a-1}`$ gives $`-I`$ on $`V`$. Also the $`R_0`$-linear span of the image is the full matrix algebra, by reduction and Nakayama.

For $`F=H(V)`$, restriction to $`F`$ is therefore injective on $`\mathcal T`$ by inflation–restriction and the central scalar $`-I`$. The restrictions are homomorphisms from the absolute Galois group of $`F`$ to $`V`$. The joint evaluation image in $`\operatorname{Hom}_{R_0}(\mathcal T,V)`$ is stable under the matrix units, hence is two copies of one subgroup of $`\operatorname{Hom}_{R_0}(\mathcal T,R_0)`$. The latter subgroup has zero annihilator by injectivity, so is the full dual by finite character duality, with no freeness assumption. The extension cut out by the restricted classes is finite Galois over $`\mathbb Q`$ by stability. Take an element $`h`$ over $`F`$ with evaluation $`u/2`$, and use Chebotarev at $`ch`$. Its square has evaluation $`u`$ by equivariance. This proves the assertion.

## 3. Multiple derivatives and local comparison

Let $`D`$ be any squarefree product of admissible auxiliary primes outside $`2Nn\ell`$. On $`H_{nD}`$ the relative group over $`H`$ is the direct product of the cyclic factors $`G_r`$ of orders $`r+1`$, $`r\mid D`$. Choose compatible generators $`\sigma_r`$ and put
```math
\mathcal D_r=\sum_{j=1}^r j\sigma_r^j,\qquad
        B_D=\left(\prod_{r\mid D}\mathcal D_r\right) A_qY_{nD}.
```
Use the same local $`q`$-factor at all these conductors. The Kummer class of $`B_D\bmod m`$ descends uniquely to $`z_D\in H^1(H,V)`$, with $`z_1=\kappa_m(X)`$. Indeed
```math
(\sigma_r-1)B_D
 =(r+1)\left(\prod_{s\mid D/r}\mathcal D_s\right)A_qY_{nD}
                         -a_r B_{D/r}                              \tag{3}
```
by the full descending Hecke orbit at $`r`$. Products here are over prime divisors. Both coefficients are divisible by $`m`$. The torsion exclusion over $`K^{\rm ab}`$ of §2 of [`ambiguous-volume.md`](ambiguous-volume.md) gives unique descent by inflation–restriction. Since $`A_qY_{nD}`$ is fixed by conjugation and $`c\mathcal D_r c\equiv-\mathcal D_r\bmod m`$ by inversion on the local group,
```math
cz_D=(-1)^{\omega(D)}z_D.           \tag{4}
```

Away from $`D`$, $`z_D`$ is locally Kummer. At a finite place the image in local Weil–Châtelet cohomology dies over an unramified extension. For good reduction the corresponding unramified kernel is zero. Indeed the connected special fiber has vanishing first cohomology by Lang, and on the formal group one successively removes a cocycle on the additive residue quotients by additive Hilbert 90 and completeness. The same proof applies to the identity component at $`N`$, with component order two over $`H`$ by split multiplicative reduction and ramification index two. Thus its unramified kernel has zero odd-primary part. There are no real places in $`H`$.

At a prime $`r\mid D`$ the local extension adding conductor $`r`$ is totally ramified of degree $`r+1`$. The other auxiliary conductors split locally over $`H`$ because an inert prime away from them has degree two already over $`\mathbb Q`$ in every such ring class field. Use the transverse local condition given by the kernel of restriction to this totally ramified extension. The reduction of $`B_D=\mathcal D_r B'`$ is $`r(r+1)\overline{B'}/2`$, divisible by $`m`$. The good formal group is uniquely $`m`$-divisible as $`r\nmid m`$, so the class belongs to the transverse condition.

At an admissible place $`V`$ is locally trivial. The ordinary Kummer condition is unramified, and the transverse condition is a complementary copy of $`V`$, measured by evaluation on inertia mapping to $`\sigma_r`$. Indeed the local cohomology has these unramified and tame coordinates, and the character of the totally ramified cyclic extension is primitive on inertia. Both subgroups are isotropic for the symmetric local Tate pairing from cup product with the Weil pairing. Each consists of a single scalar character multiplied by vectors of $`V`$, and the cup square of the scalar character is zero since two is invertible. Thus they pair perfectly with one another.

If $`r\nmid D`$, at the place chosen in §2 we have
```math
\partial_r z_{Dr}=c_V\, z_D(\operatorname{Frob}_{r^2}).
                                                                    \tag{5}
```
The formula holds for every common translate by $`G`$, transporting to the same chosen place. This is (7) of the descent note applied to (3), since the other auxiliary conductors split at $`r`$. In detail, each conductor-$`r`$ neighbor reduces to the relative Frobenius image at the inert supersingular prime of the CM source. This also holds after the other operators are applied. The inertia cocycle reduces to $`-((r+1)\pi_r-a_r)\overline{B_D}/m`$, with the fractions taken on the coefficients. Writing $`(r+1)\pi_r-a_r=V_r(\pi_r^2-1)`$ for Frobenius $`\pi_r`$ and Verschiebung $`V_r=a_r-\pi_r`$ on the reduced target gives $`-V_r`$ times the finite Kummer evaluation, and $`-V_r=c_V`$ on $`V`$ at this place.

## 4. The annihilator bound

Take $`S_a=\operatorname{Sel}_{m}(E/H)`$. For any $`s\in S_a`$, pair $`s`$ with $`z_r`$ by global reciprocity. Only the places at $`r`$ can contribute. Transport these local summands to the chosen one, where (5) holds. They are indexed by $`g\in G`$ since $`r`$ splits over $`K`$ in $`H`$ at the prime of $`K`$ above $`r`$. With brackets denoting a fixed additive identification of the Weil pairing, we obtain
```math
\sum_{g\in G}[c_V u(gX),u(gs)]=0                 \tag{6}
```
for every $`c`$-equivariant $`u:S_a\to V`$. Here $`X`$ also denotes its Kummer class. The common scalar converting the local transverse–finite pairing into the bracket is a unit, because the scalar characters providing the two local coordinates are primitive and the pairing is perfect. Transporting both classes at once avoids any separate choice of signs at the other places.

In a sign basis of $`V`$ the expression in (6) is, up to a unit,
```math
\sum_g \big(f(gX)b(gs)+b(gX)f(gs)\big),
```
where $`f`$ and $`b`$ are arbitrary $`R_0`$-linear functionals even and odd under $`c`$, respectively. This identity is linear in $`s`$ and bilinear in the two independent functionals. It therefore extends to $`R_\chi=O_\chi/\ell^a`$ by scalar extension. Taking duals commutes with this finite free extension, as can be checked on each cyclic summand.

Let $`S_{a,\chi}=e_\chi(S_a\otimes R_\chi)`$. Choose $`s=cy`$ with $`y\in S_{a,\chi}`$, so $`s`$ is in the inverse character component. Orthogonality of characters in (6) retains just $`X_\chi`$ in the first argument. The restrictions of the even and odd functionals to $`S_{a,\chi}`$ are arbitrary because $`\chi\ne\chi^{-1}`$. Extend to the inverse component by $`c`$ with the specified sign and set zero elsewhere. Thus
```math
f(X_\chi)b(y)=b(X_\chi)f(y)
       \quad(f,b\in\operatorname{Hom}_{R_\chi}(S_{a,\chi},R_\chi)).
                                                                    \tag{7}
```
This is a scalar identity, valid also in the presence of nonfree elementary divisors.

Write $`X_\chi=\ell^t x`$ in $`B_\chi`$, $`x`$ primitive. The Kummer sequence embeds $`B_\chi/\ell^a B_\chi`$ in $`S_{a,\chi}`$. There is a functional $`f`$ with $`f(x)=1`$, since $`R_\chi`$ is self-injective as a module over itself. Equivalently a map from a submodule into $`R_\chi`$ extends by finite character duality and the perfect unramified trace pairing. Equation (7) gives
```math
\ell^t(y-f(y)x)=0
```
by separation by the full dual. At $`a>t`$ this excludes a second independent point direction. Passing to the quotient by point classes for every $`a`$ shows that $`\ell^t\mathcal A_\chi=0`$. This implies finiteness by finite-level Selmer finiteness. The argument so far has controlled the exponent only.

## 5. The real factor and its integral pairing

Let $`O=\mathbb Z_\ell[\chi(g)+\chi(g)^{-1}:g\in G]`$ and let $`e`$ be the idempotent of $`\mathbb Z_\ell[G]`$ for the Frobenius orbit of the unordered pair $`\{\chi,\chi^{-1}\}`$. Choose $`g_0`$ with $`\chi(g_0)^2\ne1`$ and put $`\delta=e(g_0-g_0^{-1})`$. We have
```math
e\mathbb Z_\ell[G]=O\oplus\delta O,\qquad
                \delta^2\in O^\times,\qquad c\delta c=-\delta .
```
Indeed the algebra is étale as $`\ell\nmid|G|`$, the fixed ring of inversion is $`O`$ on this factor, and division by the anti-invariant unit $`\delta`$ identifies its two signs. The difference of the distinct roots of unity stays a unit modulo $`\ell`$. This covers both a split pair and an unramified quadratic algebra over $`O`$.

For a module $`T`$ with these $`G,c`$ actions, $`(eT)^+`$ means its $`c`$-fixed part. Projection to $`\chi`$ identifies
```math
(eT)^+\otimes_O O_\chi
                   \simeq e_\chi(T\otimes_{\mathbb Z_\ell}O_\chi) .
                                                                    \tag{8}
```
Here the embedding of $`O`$ is the one given by $`\chi`$. After extending that factor, the two character directions are exchanged by $`c`$ and the inverse map is $`y\mapsto y+cy`$. Thus the elementary-divisor **lengths** on this plus space are exactly the lengths for $`\chi`$. This is why using the plus space does not introduce an extra square on the right side of (2). In particular one should not multiply two orbit contributions when inversion preserves a single Frobenius orbit.

The plus point lattice has rank one over $`O`$, and $`eX`$ has valuation $`t`$ there by (8). The plus part of $`e\mathrm{Ш}(E/H)[\ell^\infty]`$ is finite by §4 and (8). It carries a perfect alternating pairing induced by Cassels–Tate. Indeed $`e(1+c)/2`$ is self-adjoint for the Galois-invariant pairing, and the divisible radical has zero projection on this finite summand. Elements of $`O`$ are self-adjoint. Perfect trace duality over the unramified ring gives a perfect alternating $`O`$-bilinear pairing with values in $`\operatorname{Frac}(O)/O`$. Explicitly lift the functional of $`a\in O`$ obtained by pairing $`ax`$ with $`y`$ under the trace pairing. Alternation follows from self-adjointness and odd $`\ell`$. Splitting off paired generators of maximal order repeatedly gives elementary divisors in pairs $`d_i,d_i`$ as in (1). In particular $`d_1\le t`$ when there is a pair.

## 6. Removing one elementary-divisor pair at a time

Choose $`a>2\max(t,1)`$ and put $`R=O/\ell^a`$. Use admissible auxiliary primes at this precision. For squarefree $`D`$ as in §3, write $`S(D)`$ for the $`e`$-plus Selmer module over $`R`$ with the transverse condition at primes of $`D`$ and the ordinary conditions elsewhere. Then
```math
\begin{split}
       S(1)&\simeq R\oplus\bigoplus_i(O/\ell^{d_i})^2,\\
       \kappa_D &= b_D e z_D\in S(D),\qquad
       b_D=\begin{cases}
              1 &\omega(D)\ \text{even},\\
              \delta &\omega(D)\ \text{odd}.
             \end{cases}
 \end{split}                                                       \tag{9}
```
The point summand splits by self-injectivity of $`R`$, $`\kappa_1`$ has free coefficient of valuation $`t`$, and (4) justifies the signs. This is the opposite initial sign from the degree-35 argument.

**Local coordinates.** For a further admissible prime $`r`$, the sums over all places above $`r`$ of the finite and transverse local spaces have $`e`$-plus parts $`F_r,T_r`$, each free of rank two over $`R`$. Indeed the places form a regular $`G`$-set. Transporting to the chosen place describes a finite localization by the function
```math
x\longmapsto u(xs),\qquad x\in e R_0[G]=R\oplus\delta R.
```
For plus $`s`$ the restrictions to $`R,\delta R`$ take values in $`V^+,V^-`$, respectively. Each restriction is one $`R`$-coordinate by trace duality over $`R_0`$. For the transverse space the signs reverse since conjugation inverts the inertia generator. The two spaces are isotropic and pair perfectly by applying the self-adjoint plus projector to the sum of local pairings and using trace duality. For any prescribed $`R`$-linear map $`S(D)\to R^2`$ one can realize precisely this finite localization at a new prime. Prescribe the corresponding two trace functionals on $`S(D)`$ and $`\delta S(D)`$, respectively, to obtain a $`c`$-equivariant $`R_0`$-linear map on their sum, which is stable under $`G,c`$. Apply §2. In the same coordinates (5) gives
```math
\operatorname{loc}_r\kappa_{Dr}
                    = J_{D,r}\operatorname{loc}_r\kappa_D,\qquad
              J_{D,r}:F_r\xrightarrow{\sim}T_r.                   \tag{10}
```
Indeed one precomposes the function by the anti-invariant unit $`b_{Dr}/b_D`$ and acts by $`c_V`$ on the values. This is an $`R`$-linear isomorphism.

**Changing the local condition.** Allow both coordinates at $`r`$, keeping all other conditions, and let $`L\subset F_r\oplus T_r`$ be the image of the resulting relaxed Selmer group. It is its own annihilator. To see this use the Poitou–Tate exact sequence for relaxing the strict zero condition at the places over $`r`$. The annihilator of the image is the localization image for the dual relaxed structure, which is the same here by the Weil pairing and self-duality away from $`r`$. Apply the self-adjoint projector and trace pairing as above. Thus for $`B=L\cap F_r=\operatorname{loc}_r S(D)`$, the projection of $`L`$ to $`T_r`$ is $`B^\perp`$. Modulo $`B`$ it is a graph
```math
B^\perp\longrightarrow F_r/B
                                      \simeq (B^\perp)^* .
```
This map defines an alternating bilinear form since the pairing on the local direct sum is symmetric and $`\ell`$ is odd. If $`B^\perp`$ is cyclic, the form vanishes, so
```math
\operatorname{loc}_r S(Dr)=B^\perp.    \tag{11}
```
The two global groups have the same kernel at $`r`$.

The argument holds also at every smaller precision $`j\le a`$ on taking the $`\ell^j`$-torsion subgroups. Indeed global cohomology at $`E[\ell^j]`$ identifies with the $`\ell^j`$-torsion at precision $`a`$ by absence of global $`\ell`$-torsion over $`H`$. The ordinary local condition pulls back since it is the kernel of passage to local Weil–Châtelet cohomology. At the admissible primes the representation is trivial locally at precision $`a`$, and the finite and transverse conditions pull back in the two character coordinates. This allows the separate use of self-duality at each precision.

**The length drop.** Suppose $`S(D)`$ has one free summand, the remaining pairs of lengths $`d\ge d'\ge\cdots`$, and $`\kappa_D`$ has free coefficient of valuation $`b\le t`$. Choose $`r`$ so that the free generator maps to $`(1,0)`$, one of the two length-$`d`$ generators maps to $`(0,\ell^{a-d})`$, and the others map to zero. Then $`B`$ has length $`a+d`$, and $`B^\perp`$ in dual coordinates is a primitive line multiplied by $`\ell^d`$, cyclic of length $`a-d`$. At precision $`j\le a`$ the lengths are $`j+\min(j,d)`$ and $`j-\min(j,d)`$, since the prescribed map restricts to those images on the torsion subgroups. Hence by (11)
```math
\operatorname{length} S(Dr)[\ell^j]
            =\operatorname{length} S(D)[\ell^j]-2\min(j,d).
```
These lengths determine the elementary divisors. Exactly one pair of length $`d`$ is removed, with the free summand unchanged.

The finite localization of $`\kappa_D`$ has valuation $`b`$, since every torsion contribution has valuation at least $`a-d>t`$. Its transverse successor has the same valuation by (10). A free generator of $`S(Dr)`$ maps to a generator of $`B^\perp`$, since the remaining torsion lengths are smaller than $`a-d`$. All torsion images again have valuation greater than $`t`$. Therefore $`b\ge d`$ and the new free coefficient has valuation $`b-d`$.

Starting at $`D=1`$ and repeating, we finish with a free rank-one module and a coefficient of valuation
```math
t-\sum_i d_i\ge0.              \tag{12}
```
This proves the order bound in (1)–(2). Equality holds precisely when that last class is nonzero modulo $`\ell`$ in the resulting free module. We have not proved this nonvanishing in general.

## 7. Consequence and limits

The two-prime real mean uses only nonzero lines from the trace-zero components, and (1) applies on every individual character reached by the indicated point. The bound is independent of any BSD formula on these fields. The method neither detects the trivial character nor determines which of the remaining lines are nonzero using only Selmer groups. Even for a nonzero component, the order bound does not fix the relative units of different character projections. In particular this argument does not determine the absolute real mean from the base rational regulator and Sha.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
