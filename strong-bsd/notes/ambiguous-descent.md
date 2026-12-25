# Recovering the real mean by counting vanishing localizations of descended classes

**Research draft, 20 December 2026.** The proposed recovery uses calibrated counts at auxiliary primes. The finite calculation in §4 checks the inversion in small groups. It leaves the realizability and arithmetic interpretation of the counts to the argument below. The argument needs mathematical review and has no Lean verification.

This note uses the Heegner cycle and the real lift comparison of [`ambiguous-kummer.md`](ambiguous-kummer.md), with its notation. The input will be a count of vanishing inertia restrictions at an additional inert prime $`r`$. The classes descend from the conductor $`pqr`$ ring class field to the conductor $`pq`$ field. The count does not specify which conjugates vanish. Ordinary point reduction at the same primes calibrates the counts. We prove that these data suffice for both positive means, by a finite Fourier inversion over groups of exponent $`5^k`$.

The descent here is through $`r`$. The actual classes have zero corestriction to $`\mathbb Q`$. They should not be identified with base rational Selmer classes.

## 1. Fields and the input

Use $`N=389`$, $`E:y^2+y=x^3+x^2-2x`$, $`K=\mathbb Q(\sqrt{-N})`$ and the ring class fields $`H_f`$ of $`K`$. Let
```math
\mathcal S_5=\{p:p\nmid 10N,\ p\ {\rm inert\ in}\ K,\ p\equiv1\bmod4,\
                           p\not\equiv-1\bmod5,\ a_p\ne0\}.
```
This has prime density $`3/16`$, also with logarithmic weight, by the prime number theorem in progressions and Sato–Tate as in the previous note. Fix $`p,q\in\mathcal S_5`$, $`p>q\ge\sqrt p`$, and put
```math
n=pq,\quad H=H_n,\quad G=\operatorname{Gal}(H/K),\quad
 M=E(H),\quad m=5^{\lceil2\log_5\log p\rceil},\qquad A=M/mM .
```
The lattice $`M`$ is free by (4) of [`ambiguous-volume.md`](ambiguous-volume.md). Use
```math
Y_f=\phi(i f/\sqrt N),\quad
   A_q=\frac{q+1}2(1+c_q)-\operatorname{Tr}_q,\quad X=A_qY_n.
```
Here $`c_q`$ is the involution in the local factor of order $`q+1`$, and $`\operatorname{Tr}_q`$ is the sum over that factor. The sign of the optimal quotient will be irrelevant.

Vary rational primes $`r\nmid 10Nn`$ inert in $`K`$ whose arithmetic Frobenius on $`E[m]`$ is conjugate to complex conjugation. In particular $`m\mid r+1`$, $`m\mid a_r`$, and the square of this Frobenius acts trivially on $`E[m]`$. Each $`w\mid r`$ in $`H`$ has residue field $`\mathbb F_{r^2}`$. Indeed an element outside $`G`$ in the generalized dihedral group over $`\mathbb Q`$ has order two. Write $`H'=H_{nr}`$. The cyclic group $`G_r=\operatorname{Gal}(H'/H)`$ has order $`r+1`$ and is the inertia group at every such $`w`$, since the local unit quotient at $`r`$ is
$`\mathbb F_{r^2}^{\times}/\mathbb F_r^\times`$ by the ring class description.

Choose a generator $`\sigma_r`$ of $`G_r`$ and set
```math
D_r=\sum_{j=1}^r j\sigma_r^j,\qquad
 X_r=A_qY_{nr}.
```
The $`q`$-operator at conductor $`nr`$ uses the local $`q`$-factor over $`H_{pr}`$, restricting isomorphically to the one over $`H_p`$. For $`g\in G`$ choose a lift $`\widetilde g\in\operatorname{Gal}(H'/K)`$. We will construct
```math
\eta_{r,g}\in H^1(H,E[m]),\qquad
  \operatorname{res}_{H'/H}\eta_{r,g}
                   =\kappa_m(D_r\widetilde g X_r).                \tag{1}
```
Here $`\kappa_m`$ is the Kummer map. The right side is also the image under the optimal quotient of the finite Abel–Jacobi class of $`D_r\widetilde g A_q[P_{nr}]`$, where $`P_{nr}`$ is the indicated CM point. Only the image after taking the quotient is asserted to descend.

For each $`r`$ the input consists of the integer
```math
b(r)=\#\{g\in G:\eta_{r,g}|_{I_w}=0\},                 \tag{2}
```
and the elementary calibration
```math
K_{r,w}=\ker(A\longrightarrow
                             E(\mathbb F_{r^2})/mE(\mathbb F_{r^2})).
                                                                    \tag{3}
```
The map is ordinary reduction at $`w`$. One may use all $`w`$ over $`r`$. We prove that the integer is the same at all those places, and that this labeled family determines the unordered real branches in (5) of the previous note. Only finitely many calibrated kernels are needed for any fixed $`p,q`$. The proof gives no small bound for the necessary auxiliary primes.

## 2. Descent and the local formula

The complete descending-neighbor argument in §3 of the CM line note gives
```math
\operatorname{Tr}_r X_r=a_r X .
```
Indeed the $`r+1`$ relative conjugates of $`P_{nr}`$ over $`H_n`$ exhaust the $`r`$-Hecke neighbors, and the local $`q`$-operator commutes with this norm. Since $`(\sigma_r-1)D_r=r+1-\operatorname{Tr}_r`$, the point $`B=D_r\widetilde gX_r`$ satisfies
```math
(\sigma_r-1)B=(r+1)\widetilde g X_r-a_r gX
                                \in m E(H').                     \tag{4}
```
Hence its Kummer class is invariant under $`G_r`$. The torsion exclusion for $`E(K^{\rm ab})`$ gives $`E[m](H')=0`$, so inflation–restriction gives (1) with a unique descent. The lift $`\widetilde g`$ is immaterial. Replacing $`\sigma_r`$ by a different generator changes $`D_r\bmod m`$ by a unit multiple, by permuting the indices modulo $`r+1`$. This does not change (2).

For $`\pi_r`$ the $`r`$-power Frobenius endomorphism on the reduction of $`E`$ and $`V_r=a_r-\pi_r`$ its Verschiebung, we claim the equality of vanishing tests
```math
\eta_{r,g}|_{I_w}=0
                   \quad\Longleftrightarrow\quad gX\bmod m\in K_{r,w}.
                                                                    \tag{5}
```
Here is the local calculation. In a fixed algebraic closure over $`w`$,
```math
\overline{\widetilde g X_r}=\pi_r\overline{gX}.
                                                                    \tag{6}
```
Indeed the source CM elliptic curve of conductor $`n`$ has potentially good, supersingular reduction at $`r`$ by the CM reduction theorem for inert primes. The lifted $`r`$-Hecke pair reduces, after passage to good models, to a degree $`r`$ isogeny with supersingular source. Its kernel is the unique subgroup of order $`r`$ of that geometric elliptic curve, the relative Frobenius kernel. Thus the target with level $`N`$ structure is the relative Frobenius image, as the level is prime to $`r`$. Reduction commutes with the modular map at $`r`$, by its extension to the good model. This gives the congruence for the points $`Y`$ at every place, for every lift of every conjugate, and hence (6) for the indicated group-ring operator.

Choose $`T`$ with $`mT=B`$. For $`\gamma`$ over $`H`$, $`(\gamma-1)B/m`$ denotes the unique quotient in $`E(H')`$, which exists by (4) and the cyclic action. A cocycle for (1) is
```math
(\gamma-1)T-\frac{(\gamma-1)B}{m}.
```
The second summand is a cocycle by uniqueness of the division in $`E(H')`$, and the difference takes values in $`E[m]`$. At inertia mapping to $`\sigma_r`$ the reduction of the first summand vanishes, while the second is given by (4) and (6). Thus the value after reduction is
```math
-\left(\frac{r+1}{m}\pi_r-\frac{a_r}{m}\right)\overline{gX}
       =-V_r(\pi_r^2-1)T_0,\qquad mT_0=\overline{gX}.             \tag{7}
```
The equality follows from $`V_r\pi_r=r`$ and
$`V_r(\pi_r^2-1)=(r+1)\pi_r-a_r`$. The expression
$`(\pi_r^2-1)T_0`$ is the finite-field Kummer value on arithmetic Frobenius over $`\mathbb F_{r^2}`$. It is independent of the choice of $`T_0`$ because $`\pi_r^2=1`$ on $`E[m]`$. It vanishes precisely when $`\overline{gX}`$ is divisible by $`m`$ in that finite group. Also $`V_r`$ is invertible on $`E[m]`$. Reduction is injective there and inertia acts trivially. On inertia with trivial image in $`G_r`$ the cocycle vanishes by the same computation. This proves (5). The count (2) is independent of the place since $`G`$ is transitive on the places above the inert prime and we count all $`g`$, with multiplicities.

## 3. Which calibrations occur

Write $`c`$ for complex conjugation in our chosen embedding. Decompose $`A=A^+\oplus A^-`$ under $`c`$, possible since $`m`$ is odd. We claim that for every pair of homomorphisms
```math
\lambda_\pm:A^\pm\longrightarrow\mathbb Z/m
```
there are primes and places as above with
```math
K_{r,w}=\ker\lambda_+\oplus\ker\lambda_- .   \tag{8}
```
There is no primitivity requirement on either homomorphism.

First $`\operatorname{Gal}(H(E[m])/H)`$ acts as the full $`{\rm GL}_2(\mathbb Z/m)`$. Here are details for this curve. The mod-five action over $`\mathbb Q`$ is irreducible by the absence of rational prime isogenies. At $`N`$ split multiplicative reduction with Tate parameter of valuation one gives a full unipotent group on the $`5`$-power torsion. In fact the roots of unity are unramified there and the parameter has a totally ramified $`m`$-th root extension of degree $`m`$ over the field containing them. A conjugate gives a second unipotent group with distinct line modulo five. The two invariant primitive lines supply a basis over $`\mathbb Z/m`$ and the two groups give all elementary matrices in that basis. These generate $`{\rm SL}_2(\mathbb Z/m)`$ by elimination over the local ring. The determinant is the full cyclotomic character. Also $`{\rm SL}_2(\mathbb Z/m)`$ is perfect since each elementary group consists of commutators with $`\operatorname{diag}(2,2^{-1})`$, using that $`4-1`$ and $`4^{-1}-1`$ are units. Consequently any solvable quotient of the full image factors through the determinant. The solvable extension $`H/\mathbb Q`$ is unramified at five, whereas the cyclotomic field of conductor $`m`$ is totally ramified there. It follows that $`H\cap\mathbb Q(E[m])=\mathbb Q`$.

Put $`F=H(E[m])`$ and $`L=F(m^{-1}M)`$. This latter extension is finite and Galois over $`\mathbb Q`$ because $`M`$ is finitely generated and Galois stable. The evaluation map
```math
\operatorname{Gal}(L/F)\longrightarrow
                \operatorname{Hom}(A,E[m]),\qquad
       h\longmapsto (P\mapsto h(P/m)-P/m)
                                                                    \tag{9}
```
is an isomorphism. It is injective by definition. Its image is stable under the full matrix group on the target, since the group over $`H`$ fixes $`M`$. In particular it is stable under matrix units by subtracting the identity from transvections and composing. The annihilator in $`A`$ is zero. Indeed Kummer over $`H`$ is injective on $`A`$ and restriction to $`F`$ is still injective by inflation–restriction, since
```math
H^1({\rm GL}_2(\mathbb Z/m),E[m])=0
```
by the central scalar $`-1`$, whose difference from the identity is a unit. Explicitly, for a cocycle $`z`$ comparing $`z((-1)g)`$ and $`z(g(-1))`$ gives
$`-2 z(g)=(g-1)z(-1)`$. By stability under the matrix units the image in (9) is two copies of the same subgroup of $`\operatorname{Hom}(A,\mathbb Z/m)`$. A proper subgroup has nonzero annihilator by finite character duality, proving surjectivity.

Choose a basis $`e_+,e_-`$ of $`E[m]`$ of $`c`$-eigenvectors. The two summands have rank one by the determinant at $`c`$ and $`c^2=1`$. In (9) realize
```math
h(x_++x_-)=\lambda_+(x_+)e_+
                                   +\lambda_-(x_-)e_- .
```
The map is $`c`$-equivariant, so $`chc=h`$ as elements of $`\operatorname{Gal}(L/F)`$. Apply Chebotarev in $`L/\mathbb Q`$ and choose a prime above $`r`$ with arithmetic Frobenius $`ch`$. Its restriction to $`K`$ is nontrivial and its action on $`E[m]`$ is $`c`$, so $`r`$ is allowed. At the underlying $`w`$ of $`H`$ the Frobenius over $`H`$ is $`(ch)^2=h^2`$, which evaluates as $`2h`$ in (9). By good reduction and $`r\nmid m`$, evaluation on a division point coincides after reduction with the finite-field Kummer value. Thus its kernel on $`A`$ is precisely (8), since two is invertible. This proves the calibration statement.

There is no need to choose a prime of $`L`$ in order to read the data. The existence proof shows that the elementary kernels (3), as $`r,w`$ vary, include every required kernel. If the same kernel occurs more than once, (5) gives the same integer. This is a conditional description of the arithmetic data required for recovery. It presupposes access to the groups of points and their reduction maps and gives no fast algorithm for finding them.

## 4. Fourier inversion for the unmarked orbit

For $`g\in G`$, denote by $`x_g^\pm`$ the components of $`gX\bmod m`$ in $`A^\pm`$. Let $`b(C,D)`$ be the number of $`g`$ for which these components generate precisely the cyclic subgroups $`C\subseteq A^+`$, $`D\subseteq A^-`$, allowing zero subgroups. For every pair of linear functionals as in §3, the calibrated count is
```math
F(\lambda_+,\lambda_-)
     =\sum_{C,D} b(C,D)\,
              \mathbf 1_{\lambda_+(C)=0}\mathbf 1_{\lambda_-(D)=0}
                                                                    \tag{10}
```
by (5) and (8). This $`F`$ denotes a finite table in this section only.

For any cyclic $`U\subseteq A^+`$, $`V\subseteq A^-`$, choose generators $`u,v`$, including zero if needed. Set
```math
T(U,V)=\frac1{|A|}\sum_{\lambda_+,\lambda_-}
          F(\lambda_+,\lambda_-)
           \exp\left(-\frac{2\pi i}{m}
                         (\lambda_+(u)+\lambda_-(v))\right).
```
The characters modulo $`m`$ are the full character groups even at elements of smaller order. Summing over the annihilators of $`C,D`$ gives
```math
T(U,V)=\sum_{\substack{C\supseteq U\\D\supseteq V}}
                                  \frac{b(C,D)}{|C||D|}.
```
This also proves independence of the chosen generators. Each interval of the poset of cyclic subgroups sits inside its cyclic upper endpoint, so its Möbius function is the ordinary number-theoretic Möbius function of the index. Therefore
```math
b(U,V)=|U||V|\!
        \sum_{\substack{C\supseteq U\\D\supseteq V}}
          \mu(|C|/|U|)\,\mu(|D|/|V|)\,T(C,D).                    \tag{11}
```
In particular only indices one and five survive in each sum. Inverting only a table of primitive functionals would not justify this calculation.

The [finite check](../checks/ambiguous-descent.py) tests one coordinate of (10) and (11). It runs through each cyclic subgroup, including the zero subgroup, of the products of cyclic groups of orders 25 and 5, 5 and 5, and 25 and 25. It evaluates the character sums by reduction modulo the 25th cyclotomic polynomial. In these examples it recovers all 56 input tables. The two factors in (10) and (11) separate, so each pair of basis tables gives a product of two one-coordinate calculations.

## 5. Selecting the real branches

The point $`X`$ is fixed by $`c`$. Since $`cgc=g^{-1}`$, the terms in (11) with $`V=0`$ come from exactly the $`g`$ for which $`g^2X=X\bmod m`$. The 2-Sylow of $`G`$ is generated by the three involutions $`c_p,c_q,c_2`$ by §3 of the preceding note, using $`p,q\equiv1\bmod4`$. Thus the odd part of such $`g`$ fixes $`X\bmod m`$, since squaring is invertible on the odd group. We have $`c_p X=-X`$ and $`c_q X=X`$. It follows that the collection of $`U`$ with $`b(U,0)>0`$ is exactly
```math
\{\langle X\bmod m\rangle,\ \langle c_2X\bmod m\rangle\}.
                                                                    \tag{12}
```
Both occur since the involutions themselves are allowed as $`g`$. This selection uses actual vanishing of the minus component, a stronger condition than invariance of a cyclic subgroup.

Apply the projected-lattice argument of §2 of the preceding note to (12). It works with the present modulus since $`m\ge(\log p)^2`$ and $`d_q=(q+1)/2`$ is prime to five. The height selection of the CM line note recovers the two pairs of integral lifts up to sign. For large $`p`$, §4 of the preceding note separates their absolute principal real logarithms as $`b^-_{p,q}<b^+_{p,q}`$ with the smaller coming from the principal imaginary axis. Thus the integer table (2) with the ordinary calibrations (3) determines these two numbers without any distinguished conjugate in a ring class orbit.

With zero for the finitely many exceptional pairs, put
```math
M^\pm(T)=\frac{1024}{9T}
       \sum_{\substack{p,q\in\mathcal S_5,\ p>q\ge\sqrt p\\pq\le T}}
              (\log p)(\log q)\log(p/q)\,b^\pm_{p,q}.
```
The argument of §5 of the preceding note gives
```math
M^-(T)\longrightarrow C_E,\qquad
                 M^+(T)\longrightarrow4 C_E,                    \tag{13}
```
since $`4/(3/16)^2=1024/9`$. No prime distribution result uniform in $`p,q`$ or $`m`$ is needed for (8). The additional primes are used for the exact finite table at each fixed pair, before taking this limit.

## 6. What descends further

At conductor $`pqr`$ the product of the three local involutions acts by Fricke on $`Y_{nr}`$, hence by $`-1`$. The point $`X_r`$ is fixed by $`c_q`$, so $`c_p X_r=-c_r X_r`$. The local operators commute and the class of $`D_r\widetilde g X_r`$ modulo $`m`$ is fixed by $`G_r`$. Consequently
```math
c_p\eta_{r,g}=-\eta_{r,g},\qquad
                        c_q\eta_{r,g}=\eta_{r,g}.
```
This follows first upon restriction to $`H'`$ and then by injectivity of restriction in (1). Corestriction from $`H`$ to $`H_q`$ is unchanged by the action of $`c_p`$. It therefore kills these classes, since their exponent is odd. Their corestriction to $`\mathbb Q`$ vanishes as well.

Thus the calibration and inversion retain information lost by direct corestriction to the base. They do not supply a count of these vanishing tests by the base rational Selmer groups. Nor do they give an independent arithmetic evaluation of either limit in (13).

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
