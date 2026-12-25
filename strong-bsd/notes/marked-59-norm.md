# Rational torsion norms, period areas and the integral tame determinant

Use the elliptic curve $`E:y^2=x(x-10)(x-17)`$, $`P_1=(1,12),P_2=(8,12)`$, the full abscissa height matrix $`H=(H(P_i,P_j))`$ and $`R_E=\det H`$. We relate the period-area calculation of [`marked-59-theta.md`](marked-59-theta.md) to the finite lifts of [`tame-height.md`](tame-height.md) and the strict lattice in [`tame-border.md`](tame-border.md). The common object will be a determinant with entries in the multiplicative group of rational numbers, formed by products over complete nonzero torsion fibers. Its real evaluation uses the actual height matrix. Its reduction gives the strict finite determinant without dividing by a local point order.

The arithmetic construction below uses the curve data and the Néron and Poincaré conventions of [`marked-period.md`](marked-period.md) and [`tame-height.md`](tame-height.md). It is independent of a comparison between the finite determinant and modular symbols. We state the implications of those proposed comparisons separately in §6. In particular, the real evaluation here does not use any value of the unknown common 11-adic scalar.

## 1. The rational functions

For a row $`P=P_i`$, a nonzero column $`Q=\sum_k v_kP_k`$ with $`v\in\mathbb Z^2`$, and a nonzero $`T\in E[2](\mathbb Q)`$, put
```math
B=Q+T,\qquad U_-=P-B,\qquad U_+=P+B,\qquad
             r=\frac{d_{U_+}}{d_{U_-}},
```
where $`d_X`$ is the positive square root of the reduced denominator of $`x(X)`$. For the choice $`Q=P_j,\ T=(10,0)`$ these are exactly the $`r_{ij}`$ of [`marked-period.md`](marked-period.md). Let $`\ell_{A,B}`$ be the chord, with tangent multiplicities if needed, normalized to coefficient one on the ordinate. Define
```math
F(X)=\frac{\ell_{U_-,B}(X)}{\ell_{U_+,-B}(X)} .
```
The two lines have their third point at $`-P`$. In particular neither is vertical and
```math
F(O)=1,\qquad
           \operatorname{div} F=[U_-]+[B]-[U_+]-[-B].              \tag{1}
```
All support points are nontorsion or nonzero two-torsion, by independence modulo torsion of $`P_1,P_2`$. For odd $`n>1`$ write $`k_n=n^2-1`$ and take the rational norm
```math
\boxed{\displaystyle
          V_T(P,Q;n)=\prod_{\substack{D\in E[n]\\D\ne O}}\frac{F(D)}r
           =r^{-k_n}\frac{\psi_n(U_-)}{\psi_n(U_+)}
           =\frac{d_{U_-}^{k_n}\psi_n(U_-)}
                  {d_{U_+}^{k_n}\psi_n(U_+)}.}                      \tag{2}
```
Indeed the divisor of the standard division polynomial is $`[n]^*[O]-n^2[O]`$. The product for $`F`$ alone follows from Weil reciprocity applied to the disjoint divisors in (1) and this division divisor, using $`F(O)=1`$ and $`\psi_n(-B)=\psi_n(B)`$ for odd $`n`$. The product is Galois invariant. In particular no ordering or basis of the torsion points is needed.

## 2. Exact real evaluation, including the finite corrections

Use the mean-zero Archimedean Green function $`G`$ of [`marked-59-green.md`](marked-59-green.md) and set
```math
g=G(U_-)-G(U_+),\qquad
    g_n=G(nU_-)-G(nU_+).
```
The notation $`nX`$ means multiplication on the elliptic curve. At every finite place $`U_-,U_+`$ belong to the same component because the component groups have exponent dividing two. Thus the global Néron function formula and the polarization identity give
```math
g-\log r=\tfrac12\big(H(U_-)-H(U_+)\big)=-2H(P,Q).
```
The same identity at infinity can be written as a logarithmic average. Indeed the function
```math
\log|F(X)|+\sum_Z \operatorname{ord}_Z(F)G(X-Z)
```
is constant by its Laplacian and singularities, and equals $`g`$ by evaluation at $`O`$. The normalized Haar average of $`\log|F/r|`$ is therefore $`-2H(P,Q)`$. For the exact finite product, $`\log|\psi_n(X)|=n^2G(X)-G(nX)+\text{constant}`$ by the same argument. It follows that
```math
\boxed{\displaystyle
            \log|V_T(P,Q;n)|=-2k_n H(P,Q)+g-g_n.}                  \tag{3}
```

There is also a period-area realization of this logarithm **for fixed $`n`$**. In the notation of [`marked-59-theta.md`](marked-59-theta.md) use the corrected translated chains $`\Gamma_{ik}`$ for the given basis. With $`\gamma_i`$ a path from $`O`$ to $`P_i`$, define
```math
\Gamma^\circ=(\gamma_i-B)-(\gamma_i+B),\qquad
    \mathcal C_{i,v,T,n}=k_n\sum_k v_k\Gamma_{ik}
                                  +\Gamma^\circ-[n]_*\Gamma^\circ .
```
Translations apply to the entire path. The last term uses pushforward by $`[n]`$, with no sum over inverse branches there. For fixed $`n,v,T`$ one can choose the paths so the displayed chains avoid $`O`$, since the endpoints are nonzero and the excluded inverse images are finite. Their harmonic integrals on the elliptic curve vanish by translation invariance and the degree-zero sums. If $`\mathcal W(1)`$ is the differential (3) of [`marked-59-theta.md`](marked-59-theta.md) continued to one, then
```math
\boxed{\displaystyle
         -\frac2A\int_{\phi^![m]^!\mathcal C_{i,v,T,n}}\mathcal W(1)
              =\log|V_T(P,Q;n)|+O_{v,n}(m^{-\alpha}),
                 \quad A=\frac{5184\pi}{35105}.}                    \tag{4}
```
Take even $`m\to\infty`$ and $`\alpha`$ as in that note. To see (4), its signed Green sums on the three terms of the chain are respectively $`-2k_nH(P,Q),g,-g_n`$, using evenness of $`G`$. Each integral is $`-A/2`$ times that signed sum up to the division error, by (4)–(6) of the theta note. This gives (3) exactly in the limit. The error from the Green approximation is bounded by a fixed constant times $`(1+k_n\sum_k|v_k|)m^{-\alpha}`$ by the uniform endpoint estimate there. The theta interpretation of the integral in (4) uses finite algebraic multiples of elliptic period areas already at each $`m`$. If using its ordinary angular series expansion, retain also the spectral assumptions of [`marked-59-theta.md`](marked-59-theta.md) §§5–6.

### Uniform real error for varying columns

Here is a choice of translates giving a uniform error in (3). Fix a flat metric on $`E(\mathbb C)`$ and take $`\delta>0`$ small compared with the mutual distances of the four two-torsion points and the distances of each $`2P_i`$ from the two-torsion. Choose odd $`n`$ such that also every $`2nP_i`$ has distance $`>2\delta`$ from $`E[2]`$. This can be done on a set of positive relative density in any specified odd arithmetic progression. Indeed the two real coordinates of $`2P_i`$ on the connected real circle, in units of its period, are linearly independent together with 1 over $`\mathbb Q`$, by independence modulo torsion. The elementary equidistribution criterion on the product of two circles applies on every progression. One may take $`2nP_i`$ near $`2P_i`$ for both $`i`$.

For a fixed entry at most one of the three possible $`T`$ makes either $`U_-`$ or $`U_+`$ closer than $`\delta`$ to $`O`$. Each sign excludes at most one such $`T`$, and if both signs excluded a translate the sum $`2P_i`$ would be within $`2\delta`$ of two-torsion. The same argument holds for $`nU_\pm`$, since $`nT=T`$. Thus there is at least one common choice keeping all four arguments away from $`O`$. It may be made separately in each entry. For these choices
```math
-\frac{\log|V_T(P_i,Q;n)|}{2k_n}
                           =H(P_i,Q)+O_E(n^{-2})                    \tag{5}
```
uniformly in the integral nonzero column $`v`$.

## 3. The strict lattice, with arbitrary local point orders

Take $`M`$ squarefree supported on good primes $`q>3`$, and write
```math
h_q=\#E(\mathbb F_q),\qquad h_M=\prod_{q\mid M}h_q .
```
Let $`U`$ be an integral matrix with positive determinant whose columns form a basis of
```math
\ker\left(\mathbb Z^2\longrightarrow\prod_{q\mid M}E(\mathbb F_q),
                      \quad v\longmapsto \sum_k v_k P_k\right).
```
Write $`Q_j=\sum_k U_{kj}P_k,\ I_M=h_M/\det U`$, the latter an integer. For a prime $`q\mid M`$ the $`Q_j`$ reduce to $`O`$. Let $`W_{ik}`$ be the normalized Poincaré lift in the extension with parameter $`P_i`$, over $`2P_k`$, and write $`(WU)_{ij}`$ for the corresponding normalized lift over $`2Q_j`$. We use the principal-polarization convention of [`tame-height.md`](tame-height.md) §5. The scalar of a normalized rational lift is unique up to sign because its finite local orders are all zero.

For every odd $`n>1`$ prime to $`M h_M`$ put $`V_{ij}=V_{T_{ij}}(P_i,Q_j;n)`$. **For any of the three translates in each entry** the rational numbers $`V_{ij}`$ are units at $`M`$ and
```math
\boxed{\displaystyle
              V_{ij}\equiv
               \operatorname{red}_q((WU)_{ij})^{\,k_n}\pmod q
                              \qquad(q\mid M).}                     \tag{6}
```
Here the right side is the value in the residual torus, with the sign ambiguity eliminated by even $`k_n`$.

First $`B=Q_j+T`$ reduces to $`T`$. Both $`U_\pm`$ therefore reduce to the same nonzero point $`P_i+T`$, since the ordinates of both $`P_i`$ are 12 and $`q>3`$. Their denominators are units, and $`\psi_n`$ is nonzero there by the condition on $`n`$. Thus (2) reduces to $`r^{-k_n}`$.

To identify this with the lift, work over $`B`$ with parameter $`2P_i`$. The extension $`G_{2P_i}`$ is the pullback of $`G_{P_i}`$ by $`[2]`$ on the base by the Poincaré laws. The map covers $`B\mapsto2B=2Q_j`$ and is the identity on the torus. In the model of [`tame-height.md`](tame-height.md) use the rational section $`s`$ of divisor $`(-P_i)-(P_i)`$ rigidified at $`O`$. Its finite order over $`B`$ at a prime $`l`$ is
```math
v_l(d_{B+P_i})-v_l(d_{B-P_i})=v_l(r).
```
Indeed the section order subtracts the order at the origin, where the two point denominators coincide. The vertical Néron corrections cancel for the two differences at $`B`$ as they do at $`O`$, since $`2P_i`$ is on the identity components. This last observation permits the formula even if $`B`$ itself is on a nonidentity component. The corrected lift is therefore $`r^{-1}s(B)`$ up to sign, and maps to $`(WU)_{ij}`$ up to sign. Local orders are preserved by this pullback, by the two biextension laws or by uniqueness of the order extending valuation on the torus.

On good reduction the section specializes at $`T`$, away from its support. It satisfies $`s(-X)=s(X)^{-1}`$ in the group extension, by the divisor and rigidification: the section obtained by negating both the base argument and the group value has the same divisor and value at the origin. Thus its value at $`T`$ has order dividing two. Its image in the torus is a sign. This proves (6), including primes with arbitrary odd-primary part of $`h_q`$.

## 4. A single tensor and its two evaluations

Let $`\mathcal U_M`$ be the multiplicative group of rational units at the primes of $`M`$, modulo sign. Form the integral symmetric tensor
```math
\mathfrak D_n(U)=V_{11}\odot V_{22}-V_{12}\odot V_{21}
                                  \in\operatorname{Sym}^2_{\mathbb Z}\mathcal U_M .
```
Here $`a\odot b`$ is the image of $`a\otimes b`$, with no factor of two. Let $`\ell(a)=\log|a|`$, and write $`\ell^{(2)}(a\odot b)=\ell(a)\ell(b)`$. For any odd coefficient prime $`p\nmid M`$, let $`G_M`$ be the $`p`$-primary quotient of the full unit group modulo $`M`$, and $`J_M`$ the augmentation ideal in $`\mathbb Z_p[G_M]`$. Define
```math
\delta_M(a)=[a\bmod M]-1\bmod J_M^2,\qquad
         \delta_M^{(2)}(a\odot b)=\delta_M(a)\delta_M(b)
                                                  \bmod J_M^3 .
```
Signs disappear in this quotient. Write $`\delta_q`$ for the corresponding inclusion of the $`q`$-component.

Take $`U`$ reduced for the Euclidean norm, so the product of the column lengths is at most $`2\det U/\sqrt3`$, by two-dimensional lattice reduction. For the $`n,T_{ij}`$ of (5) satisfying also the local restrictions in §3, we obtain
```math
\boxed{\begin{aligned}
        \frac{I_M}{4 h_M k_n^2}\ell^{(2)}(\mathfrak D_n(U))
                                      &=R_E+O_E(n^{-2}),\\
            I_M\delta_M^{(2)}(\mathfrak D_n(U))
                                      &= k_n^2 R_M \quad\text{in }J_M^2/J_M^3,
  \end{aligned}}                                                       \tag{7}
```
where
```math
R_M=I_M\det\left(\sum_{q\mid M}
                  \delta_q(\operatorname{red}_q((WU)_{ij}))\right)_{i,j}
```
is exactly (1) of [`tame-border.md`](tame-border.md). In the first line the real matrix with entries $`-\ell(V_{ij})/(2k_n)`$ is $`HU`$ plus an entrywise $`O_E(n^{-2})`$. After dividing its determinant by $`\det U`$ the error is still $`O_E(n^{-2})`$, since both column lengths are at least one and their product has the stated bound. The second line follows entrywise from (6), using the homomorphism into $`J_M/J_M^2`$ before multiplying. It requires neither reduction of the lattice basis nor a choice of large $`n`$. No cancellation of a nonunit $`\det U`$ in the group ring is used.

In particular for $`p=11`$, choose $`n\equiv2\bmod11`$ and $`n\equiv1`$ modulo the prime-to-11 part of $`2M h_M`$. These are compatible progressions with odd $`n`$ and $`k_n`$ a unit at 11, including when $`11\mid h_M`$. The positive-density selection of §2 is valid on this progression. The second evaluation then gives the whole $`R_M`$ simultaneously at all character depths in this group ring. The first evaluation has a uniform constant for all $`M`$, though no bound on the first admissible $`n`$ in the progression is required here.

## 5. Directly on the original point basis

For the tame tests with $`p\nmid h_q`$ one can also work without the strict basis change. This gives a different formula for $`Q=P_j`$ and $`U`$ replaced by the identity in the norm entries. Let $`q>3`$ be good and take $`n\equiv1\bmod qh_q`$, odd and greater than one. Then for all three choices of $`T`$
```math
\boxed{\displaystyle
         V_T(P_i,P_j;n)\in\mathbb Z_q^\times,\qquad
             V_T(P_i,P_j;n)^{h_q}\equiv
                    \operatorname{red}_q([h_q]W_{ij})^{k_n}\pmod q.} \tag{8}
```
We include collisions, for example those at 11 with the translate $`(10,0)`$.

First suppose $`P=P_i,\ B=P_j+T`$ have reductions with $`P\ne\pm B`$. Neither reduces to $`O`$ or to two-torsion. Put $`h=h_q`$ and on the reduced curve take a Miller function $`f_{h,B}`$ of divisor $`h[B]-h[O]`$. The function
```math
J_B(X)=f_{h,B}(X)/f_{h,B}(-X)
```
has divisor $`h[B]-h[-B]`$ and value one at $`O`$, since $`h`$ is even. The section argument of §3 and the Miller multiplier of [`tame-height.md`](tame-height.md) (10) give
```math
\operatorname{red}_q([h]W_{ij})
                        =\pm r^{-h}J_B(P)^{-1}.
```
Indeed the two evaluations are at $`-P,P`$ in this order. As rational functions on the reduced curve,
```math
\left(\frac{\psi_n(X-B)}{\psi_n(X+B)}\right)^h
                          =\frac{J_B(nX)}{J_B(X)^{n^2}}.             \tag{9}
```
The divisors agree because $`nB=B`$, and the value at $`O`$ is one on both sides by odd $`n`$. The two tests at $`P`$ are regular since $`nP=P`$ on reduction and $`P\ne\pm B`$. Evaluating (9) gives (8).

For a collision choose another nonzero two-torsion translate $`T'`$ avoiding both $`P`$ and $`-P`$ on reduction. At most two of the three choices are forbidden. To compare the rational norms put $`D=T'-T`$, $`F_D(X)=x(X)-x(D)`$, with divisor $`2[D]-2[O]`$. Write $`U_\pm'=U_\pm+D`$ and $`r'=d_{U_+'}/d_{U_-'}`$. We have
```math
\frac{F_D(U_-)}{F_D(U_+)}=\pm(r/r')^2 .
```
Indeed the valuations follow from the divisor formula, since all component terms at the two arguments cancel and the same is true after adding $`D`$. This determines the rational number up to sign. Comparing divisors also shows that
```math
\frac{\psi_n(X+D)^2}{\psi_n(X)^2}
                  \quad\text{is a constant times}\quad
                      \frac{F_D(nX)}{F_D(X)^{n^2}}
```
because $`nD=D`$. Taking the ratio at $`U_-,U_+`$ and including the normalizations of (2) gives the exact identity
```math
\frac{V_{T'}(P_i,P_j;n)^2}{V_T(P_i,P_j;n)^2}
                =\frac{F_D(nU_-)/F_D(U_-)}
                       {F_D(nU_+)/F_D(U_+)} .                       \tag{10}
```
The sign above disappears since $`k_n`$ is even. If the reduction of $`X=U_-`$ or $`U_+`$ avoids $`D,O`$, then $`F_D(nX)/F_D(X)`$ reduces to one by $`nX\equiv X`$. For reduction at $`D`$ or $`O`$, respectively, it is a unit reducing to $`n^2`$ or $`n^{-2}`$, by the formal parameter, translation by $`D`$ and the two orders in the divisor. Both are again one by $`n\equiv1\bmod q`$. None of the exact rational arguments is a zero or pole of $`F_D`$, since the points with the translated arguments $`U_\pm'`$ are nonzero as well. This proves the unit assertion and equality up to sign on reduction, enough for (8) because $`h_q`$ is even.

For a finite set of such $`q`$ with $`p\nmid h_q`$ and $`q\ne p`$, let $`w_q:\mathbb F_q^\times\to\mathbb Z/p^a`$ be additive characters. With the congruences on $`n`$ for all these primes, (8) gives
```math
\sum_q w_q(V_T(P_i,P_j;n))
            = k_n\sum_q h_q^{-1}
                         w_q(\operatorname{red}_q([h_q]W_{ij})).      \tag{11}
```
For $`a=1`$, under the hypotheses of [`tame-height.md`](tame-height.md) (2), this is $`2k_n B_w(\kappa(P_j),\kappa(P_i))`$ in its convention, with $`w=\sum_q w_q`$. Here one may impose $`n\equiv0\bmod p^a`$, as $`p\nmid q h_q`$. In particular $`k_n`$ is a $`p`$-unit. This method uses a single $`n`$ for all the character components and for their sums.

## 6. Implications for the proposed tame comparisons

The integral [`tame-border.md`](tame-border.md) comparison at $`p=11`$, with its stated inputs, would give for the **strict** basis of §4
```math
4 k_n^2 A_M\equiv
                (-1)^{\omega(M)}c_{11}\, I_M
                           \delta_M^{(2)}(\mathfrak D_n(U))
                                                 \pmod{J_M^3}.      \tag{12}
```
Here $`A_M`$ uses the connected real period and the imprimitive symbol convention of that note. This is a substitution in its (2) with $`b=2`$. There is no hypothesis $`11\nmid h_M`$. For the **original** basis of §5, under the hypotheses of the mod-$`p`$ scalar theorem of [`tame-bockstein.md`](tame-bockstein.md), the homogeneous quadratic form there satisfies
```math
P_2(w)=\frac{\lambda_p}{4k_n^2}
                \det\left(\sum_q w_q(V_{T_{ij}}(P_i,P_j;n))\right)_{i,j}
```
if $`k_n`$ is a $`p`$-unit, in the point basis and the same symbol convention. The latter formula concerns the case $`\dim\operatorname{Sel}_p(E)=2`$ with the point classes a basis. The finite scalar tests of [`tame-height.md`](tame-height.md) give $`\lambda_p=2`$ in their examples.

The facts proved here do not require (12) or the mod-$`p`$ scalar theorem. They provide one family of rational norms whose **multiplicative** determinant has the simultaneous reductions (7), real limit (7), and exact period-area interpretation (4). In particular (12), if assumed, compares its reduction with modular symbols. The assertions at infinity use the logarithm of the norm. Neither passage to real logarithms from a congruence nor an evaluation of the absolute second derivative in [`marked-59-theta.md`](marked-59-theta.md) is supplied by these facts. The remaining real problem is to identify that derivative with the real limit, and $`c_{11}`$ in (12) is still the scalar of the imported comparison.

## 7. Finite replay

Run the companion program with cypari2.

```sh
python3 -B marked-59-norm.py
```

The replay tests each stated character value by equality after raising the two units to the power $`(q-1)/p`$, using the supplied generator with nontrivial image. The recurrence evaluates $`d_X^{n^2-1}\psi_n(X)`$ on the correspondingly scaled equation. Stripping the formal factor $`\psi_2`$ from each even polynomial in the recurrence avoids division by an ordinate, including on two-torsion.

* On the original basis it recovers the five test matrices of [`tame-height.md`](tame-height.md) §5 for $`(p,q)=(3,19),(5,11),(7,29),(11,23),(13,53)`$, respectively at $`n=609,705,6265,737,3393`$, using all three translates.
* At $`q=331,\ h_q=308,\ p=11`$, use the strict columns $`(10,-2)^t,(4,30)^t`$ and $`n=13`$. Both columns reduce to zero and the determinant is 308. The reduced generators have order 154 with distinct nonzero two-primary projections, so they generate a subgroup of order at least 308. This confirms that the indicated columns are a basis. The denominator section formula (9) of [`tame-height.md`](tame-height.md), applied to the point in each column, independently gives the predicted right side of (6). The residues in column order are $`189,279,293,214`$, checked with each translate. This is an example with $`11\mid h_q`$.
* The small real diagnostics use ordinary floating-point logarithms. They do not certify a limiting identity. The proof of the estimate is (3)–(5).

The companion calculation is in [`marked-59-norm.py`](../checks/marked-59-norm.py).
