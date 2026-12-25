# A common positive test on rank-three and rank-two quadratic fields

Use the two curves
```math
E:y^2=x(x-10)(x-17),\qquad D=15121,\qquad B=E^{(-3D)}.
```
Write $`A=E`$ or $`B`$, $`c=1`$ or $`-3D`$ respectively, so that $`A`$ has roots $`0,10c,17c`$. Use $`A_q=A^{(q)}`$ and $`K_n=\mathbb Q(\sqrt n)`$. For a curve $`J`$ over a number field $`F`$ let
```math
R(J/F)=\operatorname{Reg}(J/F),\qquad
  h(J/F)=\#\operatorname{Sha}(J/F),\qquad
  W(J/F)=\frac{R(J/F)h(J/F)}{\sqrt{|\Delta_F|}} .
```
Use the full logarithmic $`x`$-height, summed over $`F`$, so a rational point has twice its rational height over a quadratic field. Over $`\mathbb Q`$ abbreviate to $`R_A,h_A`$. Put $`V_A=\Omega_A\prod_p c_p(A)`$ for the full real period and finite Tamagawa product and $`C_A=L''(A,1)/2`$.

The arithmetic inputs on $`A`$ are the rank-two calculations in [`cassels-full-two.md`](cassels-full-two.md) §5 and [`cassels-companion.md`](cassels-companion.md) §1. We use the Cassels–Tate cochain formula and the quadratic descent count of [`cassels-tower.md`](cassels-tower.md). For the analytic comparisons we assume the prime first-moment inputs of [`prime-spectrum.md`](prime-spectrum.md) §2, including Dedekind ERH, and elliptic RH, rank equality, finiteness and the low-rank BSD formula as specified in [`incidence-character-law.md`](incidence-character-law.md). These include claims of the pinned papers, treated as hypotheses. The higher-rank leading-term comparison is left open.

## 1. A finite arithmetic ratio

Take
```math
\begin{array}{c|c|c|c}
 A&S&\delta&\eta\\ \hline
 E&\{2,3,5,7,17\}&1/512&9/8\\
 B&\{2,3,5,7,17,19,D,16673,21727\}&1/8192&8/9
 \end{array}
```
and two distinct nonzero labels $`i,j`$ from §2. For $`E`$ these can be any two of $`1,\ldots,7`$, and for $`B`$ any two of $`1,2,3`$. Each label defines a prime set $`\mathcal P_i`$ of density $`\delta`$ by explicit residue symbols. For large $`X`$ put
```math
Y=\log\log X,\qquad \theta=(\log Y)^{-1/2},\qquad
 T_X(n)=\prod_{\substack{p\le Y\\p\notin S}}
    \left(1-p^{-\theta}\frac{1+(p+1)(n/p)}{p+2}\right).               \tag{1}
```
Here $`(n/p)`$ is the Legendre symbol, and $`T_X>0`$. Fix a nonnegative smooth function $`\phi`$ supported in $`(1,2)`$ with integral one. Use the linear sum
```math
[f]_{i,X}=\frac1{2\delta X\log X}
        \sum_{q\in\mathcal P_i}(\log q)\phi(q/X) f(q).
```
For two independent sums use $`[f(q,r)]_{i,j,X}`$ with $`q\in\mathcal P_i,\ r\in\mathcal P_j`$. The primes are distinct. We obtain
```math
\boxed{\displaystyle
 \lim_{X\to\infty}\frac{\eta}{4\log Y}
 \frac{[T_X(q)\, W(A/K_q)]_{i,X}}
      {[T_X(qr)\, W(A_q/K_{qr})]_{i,j,X}}
     =\frac{V_A R_A h_A}{16\, C_A}.}                                \tag{2}
```
The fields in the numerator have rank three on the indicated curve. In the denominator the rank is two, with rational factors of rank one. The same positive function of the field discriminant is used in both terms. The expression on the left contains no rational leading coefficient, real period, rational regulator, or order of rational Sha as a separate input. In particular its comparison with **one** would give strong BSD on $`A`$, since $`\#A(\mathbb Q)_{\rm tors}=4`$. Section 4 shows exactly how the field quantities still carry the original unknowns.

The construction arose from an exact sign transfer. Section 5 proves that the shifted positive law in [`incidence-character-law.md`](incidence-character-law.md) can be generated from any one of these fixed prime families by a randomization of local signs. At the boundary the randomization conditional on being unramified is a deterministic sign reversal. Formula (1) uses that boundary law with an additional positive smoothing. No interchange of a conductor limit and a central specialization is needed for (2).

## 2. Prime labels and common Selmer classes

Require $`q\equiv1\bmod8`$, $`q\notin S`$, and
```math
(q/p)=1\quad(p\in S,\ p>2,\ p\ne17),\qquad(q/17)=-1.
```
For $`A=B`$ require in addition that $`q`$ be a fourth power modulo $`D`$. Write $`[z/q]`$ for the bit zero or one according as a unit $`z`$ is square or nonsquare mod $`q`$. Define bits $`(u,v,w)`$ by
```math
\begin{array}{c|ccc}
 A&u&v&w\\ \hline
 E&[(3+\sqrt{10})/q]& u+[(1+\sqrt{-7})/q]&[(1+\sqrt{-1})/q]\\
 B&0&[(71+\sqrt D)/q]&[(121+\sqrt D)/q].
 \end{array}                                                        \tag{3}
```
The notation inside the brackets means the residue of the indicated numerator at $`q`$. All square roots exist by quadratic reciprocity, and either choice gives the same bit since the conjugate products are squares mod $`q`$. Use addition of bits modulo two. Put $`q\in\mathcal P_i`$ if $`i=w+2v+4u`$, now an integer. We discard label zero.

Use the common module $`A[2]\simeq\mathbb F_2^2`$, with two Kummer coordinates $`x,x-10c`$ on $`A`$. On $`A_q`$ replace $`c`$ by $`cq`$. We use multiplicative square classes and additive vector notation. With
$`V=\operatorname{Sel}_2(A/\mathbb Q)`$, the two-descent calculations cited above give the following bases of $`V`$, consisting of point classes,
```math
\begin{array}{c|cccc}
E&(170,-10)&(10,-70)&(1,-1)&(2,-2)\\
B&(170,30D)&(-30D,-70)&(-30,-70)&(170,30).
\end{array}
```
In particular the two-primary Sha group is zero. Denote by $`U`$ the subspace of pairs with both valuations even at 17. Use these ordered bases,
```math
\begin{array}{c|ccc}
       &X_1&X_2&X_3\\ \hline
 E&(10,-70)&(1,-1)&(2,-2)\\
 B&(D,1)&(1,D)&(-30,-70).
 \end{array}                                                        \tag{4}
```
We claim
```math
\operatorname{Sel}_2(A_q/\mathbb Q)=
          U\oplus\langle(170,-10cq),(10cq,-70)\rangle,\qquad
 \operatorname{Sel}_2(A_q/\mathbb Q)\cap V=U .                        \tag{5}
```
At $`q`$ the last two classes are twisted rational two-torsion. Their valuation pairs are independent, so they span the entire local Kummer space of dimension two. Its unramified part is zero. Subtract their combination to make any new global class unramified at $`q`$. Then the class has square-class support on $`-1,2`$ and the bad primes of $`A`$. Its value at $`q`$ is zero precisely when both valuations at 17 are even, by the imposed symbols and quadratic reciprocity.

At 17 both local Kummer spaces have the same unramified line of unit pairs $`(\text{unit},1)`$. Indeed write the local equation with roots $`0,10c',17c'`$, with $`c'=c`$ or $`cq`$. Modulo 17 take a nonsquare $`x`$ with $`x-10c'`$ a nonzero square. Such $`x`$ exists since $`\sum_s ( (s^2+10c')/17 )=-1`$, and the smooth point lifts. This gives the nontrivial unramified class. The two-torsion pair $`(170,-10c')`$ is ramified, and its second coordinate changes by a nonsquare under twisting. Hence the two local planes intersect exactly in that line. All other finite conditions coincide by local splitting or good unramifiedness, and $`q>0`$ gives the same real condition. These facts prove both directions of (5). The evaluation at $`q`$ is zero for every class in (4).

The rational torsion of $`A`$ has order four. For $`E`$ use reduction of order four at three for prime-to-three torsion and reduction of order sixteen at 11 to exclude the three-part. For $`B`$ use inertia at $`D`$, acting by negation on prime-to-$`D`$ torsion, and reduction at 11 to exclude $`D`$-torsion. All the moving twists and quadratic extensions below have no extra torsion for sufficiently large primes. Indeed a good ramified prime of the extension for the base curve forces the prime-to-that-prime torsion defined over the quadratic extension to be rational by unramifiedness of torsion fields. For the rational twists use the same negation argument at $`q`$ or $`r`$, and to exclude torsion at the large prime use reduction over a residue extension of degree at most two at 11. This applies to $`A_q/K_{qr}`$ using the good ramified prime $`r`$ for $`A_q`$.

## 3. The three pairing bits

On $`U`$, the pullback of the Cassels–Tate form of $`A_q`$ in the basis (4) is
```math
J_q=\begin{pmatrix}0&u&v\\u&0&w\\v&w&0\end{pmatrix}.  \tag{6}
```
Here are details of the governing fields and the local corrections. We use the cohomological pairing formula as in [`cassels-signs.md`](cassels-signs.md) §4, with the trivial module in the present computation. The form on $`V`$ for $`A`$ is zero because its classes are rational Kummer classes. For two basis elements $`x,y`$ choose an additive bit cochain $`\epsilon`$ with $`d\epsilon=x\cup y`$ under the Weil pairing. For the additive twist character $`\chi`$ of $`q`$, comparing the same geometric $`A[4]`$ lift $`\widetilde x`$ on both curves changes its coboundary by $`\chi\cup x`$. Thus a global trivializing cochain for the pairing changes by $`\chi\cup\epsilon`$. At a place with local primitives $`Q_i`$ for $`x`$ on the two curves and geometric halves $`\widetilde Q_i`$, the change of local invariant is that of
```math
(\lambda_1-\lambda_0)\cup y-\chi\cup\epsilon,\qquad
            \lambda_i=\widetilde x-d_i\widetilde Q_i,
```
where $`d_i`$ uses the corresponding Galois action. The difference vanishes at split places by identical choices. At good odd primes outside $`q`$ it vanishes when $`\epsilon`$ is unramified, using unramified halves by good reduction and triviality of unramified degree-two classes. At 17 the **second** entry $`y`$ of every upper pair in (4) is locally zero. In the first row $`-1,2`$ are squares there, and in the second $`D,-30,-70`$ are squares there. Thus $`\epsilon`$ restricts to a character at 17. Our choices below are unramified there and $`\chi`$ is unramified, so this correction also vanishes. At $`q`$ both entries are locally zero and the cup of $`\chi`$ with the unramified $`\epsilon`$ gives the bit $`\epsilon(\operatorname{Frob}_q)`$, since the valuation of $`q`$ is odd.

Here is an explicit primitive for the scalar cup of the quadratic bits of $`a,b`$ when $`\alpha=m+\sqrt a`$ has norm $`b l^2`$. With a chosen square root $`\beta=\sqrt\alpha`$, define $`e(g)`$ by
```math
g\beta=(-1)^{e(g)}
   \begin{cases}
     \beta,&\chi_a(g)=0,\\
     l\sqrt b/\beta,&\chi_a(g)=1 .
   \end{cases}
```
Direct composition gives $`de=\chi_b\cup\chi_a`$. Add $`\chi_a(g)\chi_b(g)`$ to $`e(g)`$ for the reverse order, with no change at primes split in both quadratic fields. The Frobenius bit at such a prime is $`[\alpha/q]`$. The fields are unramified outside primes dividing $`2ab l`$, since $`\alpha`$ is integral and its norm is supported there.

For the first row of (4), the scalar cups for $`12,13,23`$ are respectively
```math
(10,-1),\qquad (10,-1)+(-7,2),\qquad (-1,2),
```
where $`(a,b)`$ denotes $`\chi_a\cup\chi_b`$ in this display. This follows by expanding the two-coordinate symplectic form. Use $`3+\sqrt{10},1+\sqrt{-7},1+\sqrt{-1}`$, of norms $`-1,8,2`$. For the second row the cups are
```math
(D,D),\qquad (D,-70),\qquad (D,-30).
```
For the last two take $`71+\sqrt D,\ 121+\sqrt D`$, of norms $`-70\cdot12^2,-30\cdot4^2`$. For the first take the high bit of a quartic character of conductor $`D`$, written in $`\mathbb Z/4`$. Its low bit is $`\chi_D`$ and the carry identity gives the cup. The condition on fourth powers kills its Frobenius bit at $`q`$. This proves (3) and (6).

To check the densities, first fix the abelian congruences in §2. Frobenius then vanishes on the basis characters in (4). On this set each of the governing bits is invariant under conjugation. Indeed the value of its primitive on a commutator is the alternating sum of the two evaluation products, by the coboundary identity. For $`E`$ the three commutator functionals are
```math
10\wedge(-1),\qquad 10\wedge(-1)+(-7)\wedge2,\qquad
                                 (-1)\wedge2 ,
```
using square classes as linear characters. They are independent, as seen from the coefficients involving $`5,7`$ and then $`-1,2`$. For $`B`$, the two functionals $`D\wedge(-70),D\wedge(-30)`$ are independent. The common quadratic characters have all evaluations allowed by square-class linear algebra, by Kummer theory. Hence commutators generate all translations on the three or two variable bits, respectively, while preserving every abelian congruence. Counting elements in the finite Galois compositum and applying Chebotarev gives uniform labels. The initial congruences have density $`1/2^{|S|+1}`$, with a further factor $`1/2`$ for the quartic condition on $`B`$. The label probabilities are $`1/8`$ and $`1/4`$ respectively. This gives exactly the densities in §1. The fixed Galois fields used here are unramified outside $`S`$.

For each nonzero label, $`J_q`$ has rank two and radical
```math
L_i=\langle wX_1+vX_2+uX_3\rangle.                \tag{7}
```
By (5) the binary Selmer dimension is five, including two torsion dimensions. The nonzero pairing forces at least two dimensions of Sha at two, so the rank is at most one. Finiteness and alternation force odd rank, hence rank one, and the full two-primary Sha is $`(\mathbb Z/2)^2`$. Indeed a larger exponent would give a nonzero double in the radical on its two-torsion. The rational Kummer intersection with $`U`$ is therefore exactly $`L_i`$, and the entire $`U/L_i`$ is the two-torsion of Sha of $`A_q`$. This distinguishes the number of original point classes from the number left as twist point classes. Of the eight classes of $`U`$, two are twist point classes and each of the three nonzero twist Sha classes has two preimages.

More concretely, for $`E`$ the torsion line of $`A`$ in $`U`$ is $`\langle X_1\rangle`$. Among the seven labels one has trivial free parity and each nonzero free parity occurs twice. For $`B`$ the torsion line is $`\langle X_1+X_3\rangle`$. Its three labels are the nonzero vectors of $`\langle X_1,X_2\rangle`$, and give the three different nonzero free parities. Here free parity means the class in $`A(\mathbb Q)/(2A(\mathbb Q)+A(\mathbb Q)_{\rm tors})`$.

## 4. Arithmetic in the two fields

Set $`h_q^{\rm odd}`$ equal to the odd part of $`h(A_q/\mathbb Q)`$ and put
```math
U(q)=R(A_q/\mathbb Q)\,h_q^{\rm odd}/\sqrt q .
```
For $`q,r`$ from the prescribed distinct labels, we have exact identities
```math
\boxed{\begin{split}
 W(A/K_q)&=2R_A h_A\, U(q),\\
 W(A_q/K_{qr})&=16\,U(q)U(r).
 \end{split}}                                                       \tag{8}
```
Here $`q,r\equiv1\bmod4`$, so the two field discriminants are $`q,qr`$.

For the first quadratic extension the images of the rational groups of $`A,A_q`$ in the field point group have sum of index two. In fact the Kummer image of the quotient by their sum is the intersection of the two rational point images in the common $`H^1(\mathbb Q,A[2])`$, which is $`L_i`$. One proof uses the two dual isogenies between the product and the restriction of scalars. A field point $`P`$ maps under the dual to $`(P+\overline P,P-\overline P)`$, whose Kummer classes agree. Conversely for two points with equal classes, choose halves giving the same cocycle. The sum of the halves is defined over the quadratic field and gives this prescribed pair under the dual. This proves the index assertion, or equivalently one can use the Kummer sequence for the sum map with diagonal kernel $`A[2]`$. In particular (7) is an actual trace line. For a fixed twist generator adjusted by twisted torsion to have the nonzero class in $`L_i`$, each prescribed rational trace of that class admits exactly four field points with this trace and this anti-invariant difference. The kernel consists of the four rational two-torsion points.

For $`A_q/K_{qr}`$ the rational partners are $`A_q,A_r`$, since the twist by $`qr`$ changes $`q`$ to $`r`$ in square classes. Their two-Selmer intersection is $`U`$ by (5) and the independent valuations at $`q,r`$. Their rational Kummer intersection is $`L_i\cap L_j=0`$, so the analogous index is one. The rational summands are orthogonal for the height by Galois invariance, and all torsion is already rational. The height doubles on passing to the field. The two regulators are therefore
```math
2 R_A R(A_q/\mathbb Q),\qquad
       4 R(A_q/\mathbb Q) R(A_r/\mathbb Q)
```
respectively, using $`2^3/2^2`$ and $`2^2/1^2`$.

For clarity we give the inputs to the two-primary count (1) of [`cassels-tower.md`](cassels-tower.md). In its notation $`t=2`$, $`u_1=3`$ for both extensions. For $`A/K_q`$, the sum of local norm codimensions is $`\Delta=3`$, two at $`q`$ and one at 17 by §2. The radical dimension $`c_1`$ on the intersection is one by (6). Its normalized two-Selmer order is thus $`2^{3-4+3+1}=8`$, exhausted by rank three. For $`A_q/K_{qr}`$ the two transverse local planes at $`q,r`$ give $`\Delta=4`$. The local conditions at 17 agree because $`qr`$ is a local square. The two distinct nonzero matrices in (6) have nonzero sum, so $`c_1=1`$. The normalized two-Selmer order is $`2^{4-4+3+1}=16`$, of which rank two accounts for four. At the next layer the two rational spaces are the point Kummer images by elementary two-primary Sha, with zero intersection. Thus $`u_2=c_2=0`$, and the normalized four-Selmer order is the product of the two normalized rational two-Selmer orders, $`8\cdot8=64`$. Rank two accounts for sixteen. This proves that the field Sha at two has order four and exponent two. At odd primes the rational partners give a direct sum since the two isogeny compositions are multiplication by two. This proves (8).

There is an exact height check with two distinct **nonzero free** parities. Choose in each prescribed nonzero trace class a rational trace of minimum height. Their free parts form a basis of the original rank-two lattice. To see this, write the two minimal vectors as $`v_1,v_2`$. Their index is odd by the parities. If larger than one, choose a nonzero vector $`z=a v_1+b v_2`$ of the original lattice with $`|a|,|b|<1/2`$ by reduction in the odd-index quotient. Minimality against $`v_i\pm2z`$ gives $`|\langle v_i,z\rangle|\le\|z\|^2`$. This contradicts
$`\|z\|^2\le(|a|+|b|)\|z\|^2`$.
Thus their height determinant is $`R_A`$, with no saturation factor. This check is optional in (2).

## 5. Transfer of local signs from arithmetic weights

Write $`H`$ for any fixed multiple of $`24N_A`$ supported exactly on $`S`$, and
```math
\begin{split}
 L_H&=\prod_{p\in S}L_p(A,1),\\
 K_p(s)&=\frac{1+p^{-1-2s}}
             {(1+p^{-1-2s})^2-a_p^2p^{-2-2s}},\qquad
 K(s)=\prod_{p\notin S} K_p(s),\qquad
 a_p=p+1-\#A(\mathbb F_p).
 \end{split}
```
At zero $`K(0)>0`$ uses the symmetric-square interpretation of [`prime-spectrum.md`](prime-spectrum.md). At 17 the local coefficient $`a_{17}`$ of $`E`$ is $`-1`$, and that of $`B`$ is $`1`$, since $`-3D`$ is nonsquare there. Thus
```math
\prod_{p\in S}L_p(A_q,1)=\eta L_H,\qquad
             \eta=\frac{1-a_{17}/17}{1+a_{17}/17}.
```
The change at 17 is between split and nonsplit multiplicative type $`I_2`$, both with two components over the residue field. At $`q`$ the twisted Tamagawa number is four, and the full real period scales by $`1/\sqrt q`$. The scaling follows as for (10) of [`incidence-twisted-volume.md`](incidence-twisted-volume.md), since the minimal differential also stays minimal under the unramified unit twist at 17. In particular the rational rank-one formula is exactly
```math
L'(A_q,1)= V_A U(q).
```
Indeed the rank-one regulator is multiplied by $`4 h_q^{\rm odd}`$ and the component product increases by four, while the torsion denominator is sixteen. The sign flips since the conductor has exponent one at 17 and $`q`$ is positive, split at the other conductor primes and nonsquare at 17.

For each fixed nonzero label the prime mean now gives, uniformly for squarefree $`m\le\sqrt X`$ supported outside $`S`$,
```math
[U(q)\chi_q(m)]_{i,X}=
       U_0\prod_{p\mid m}\mu_p+O((\log X)^{-\beta}),\qquad
 U_0=\frac{\eta L_H K(0)}{V_A},\qquad
 \mu_p=\frac{a_p}{p+1},                                             \tag{9}
```
where $`\chi_q(m)=(q/m)`$ for odd $`m`$, and $`0<\beta<1-8/(3\pi)`$. We explain the local change from (2) of [`prime-spectrum.md`](prime-spectrum.md). Decompose the prescribed prime set into the finitely many cyclotomic classes modulo $`H`$. In the approximate functional equation for the odd sign the character at a factor supported on $`H`$ is fixed, with value $`-1`$ at 17 and $`1`$ elsewhere. The conductor is $`N_A q^2`$. In the sum on $`n`$ with insertion $`\chi_q(m)`$, when the squarefree part of $`nm`$ away from $`H`$ is nontrivial, the extra quadratic field ramifies outside the fixed field. Hence the same disjointness, Dedekind ERH estimate and absolute coefficient bound of §2 there apply with the same error. On the diagonal the fixed Euler factor is that of $`A_q`$, giving $`\eta L_H`$. At a prime dividing $`m`$ the ratio of the odd and even coefficient sums is unchanged, giving $`\mu_p`$. Summing over the fixed classes yields (9).

For fixed good primes, under normalized weights proportional to $`U(q)(\log q)\phi(q/X)`$, the signs $`\xi_p=(q/p)`$ consequently tend to independent signs with means $`\mu_p`$. Their laws are the same for **every** prescribed nonzero label. In the union of these labels the limiting relative weights are $`1/7`$ on $`E`$ and $`1/3`$ on $`B`$. This follows by applying (9) to all products of the tested signs, including the empty product, and using the equal prime densities.

To generate the reflected law of [`incidence-character-law.md`](incidence-character-law.md) §5, take $`0<\sigma<1/2`$ and write
```math
\begin{split}
     \lambda&=p^{-1},\quad z=p^{-\sigma},\quad t=\lambda/z,\\
     \alpha&=(t-\lambda z)/(1-\lambda^2),\qquad
     \beta_p=(z-\lambda t)/(1-\lambda^2),\\
     \rho&=\frac{\lambda/(1+\lambda)^2}
                  {(1-\lambda)/(1-t^2)+\lambda/(1+\lambda)^2}.
 \end{split}
```
First output zero with probability $`\rho`$. Otherwise output $`+1`$ with probability $`\alpha`$, the sign $`-\xi_p`$ with probability $`\beta_p`$, and a fair sign with the remaining probability. Use independent coins at every prime. These are valid probabilities, since $`\alpha,\beta_p\ge0`$ and $`\alpha+\beta_p=(t+z)/(1+\lambda)\le1`$, using $`zt=\lambda`$. The conditional mean before averaging the input is
```math
\alpha-\beta_p\xi_p
                         =\frac{t-z\xi_p}{1-\lambda\xi_p}.
```
After averaging it becomes $`\alpha-\beta_p\mu_p`$. By substituting
$`\omega_p=\lambda(p+1-a_p)/(1+\lambda)^2`$ and
$`B_p(z)=1-\lambda\omega_p-(1-\omega_p)z`$, one finds
```math
\frac{(1-\rho)(1\pm(\alpha-\beta_p\mu_p))}{2}
 =\frac{B_p(\pm z)}
 {2(1\mp t)((1-\lambda)/(1-t^2)+\lambda/(1+\lambda)^2)}.
```
These are exactly the reflected probabilities. The zero output simulates the ramified sign of that law. It does not claim that $`p`$ divides the prime conductor $`q`$.

At $`\sigma=0`$ one has $`\rho=1/(p+2)`$ and, conditional on a nonzero output, the sign is always reversed. If the output is $`s_p`$, the conditional expectation of
$`1+p^{-\theta}(2{\bf1}_{s_p=1}-1)`$ given $`\xi_p`$ is precisely the factor in (1). The transfer keeps the prime label unchanged. Thus for any fixed finite set of tests the limiting masses in the seven or three labels are still equal, and the counts and trace lines of §§3–4 do not change. For the growing set of primes in (1) the error estimate below gives the same conclusion for this particular test. There is no assertion that all the transferred signs come from another rational twist.

## 6. Removing the symmetric-square product

For a good prime let $`x=p^{-\theta}`$. The expectations of its factor in (1) for a single prime and for two independent primes are
```math
f_p=1-x\frac{1+a_p}{p+2},\qquad
       g_p=1-x\frac{1+(p+1)\mu_p^2}{p+2}.
```
Write $`F_Y=\prod_{p\le Y,\ p\notin S} f_p`$, $`G_Y=\prod_{p\le Y,\ p\notin S}g_p`$. Expanding $`T_X`$ uses only squarefree indices $`m\le\prod_{p\le Y}p\le \exp(O(Y))<\sqrt X`$. The sum of the absolute values of all coefficients is at most $`2^{\pi(Y)}=(\log X)^{o(1)}`$. Thus (9) gives
```math
\begin{split}
     [U(q)T_X(q)]_{i,X}&=U_0 F_Y+O((\log X)^{-\beta/2}),\\
 [U(q)U(r)T_X(qr)]_{i,j,X}&=U_0^2 G_Y+O((\log X)^{-\beta/2}).
 \end{split}                                                        \tag{10}
```
For the second line, apply (9) separately to the same index $`m`$ in the two prime sums. The products of the two bounded main terms and errors give the claimed bound. These uses of (9) concern the positive arithmetic weights themselves. They require no approximation of an inverse central value.

Set $`Z(s)=\zeta^S(s)`$ and $`F_p(x)=1-\lambda a_p x+\lambda x^2`$. Consider the products of the local ratios
```math
R_{1,p}(x)=\frac{f_p}{(1-\lambda x)(1-\lambda x^2)F_p(x)},
       \qquad
       R_{2,p}(x)=\frac{g_p}{(1-\lambda x)^2 K_p(\theta/2)^{-1}}.
```
Here $`K_p(\theta/2)^{-1}=1+\lambda x-\lambda^2 a_p^2 x/(1+\lambda x)`$. Uniformly for $`0\le x\le1`$, the two ratios are $`1+O(p^{-3/2})`$ and $`1+O(p^{-2})`$ respectively. Indeed in the first denominator the two terms in $`\lambda x^2`$ cancel, leaving $`1-\lambda(1+a_p)x+O(p^{-3/2})`$. In the second, the expansion is $`1-\lambda x-\lambda^2 a_p^2 x+O(p^{-2})`$. The denominators are uniformly bounded below by Hasse, and all factors are positive. At $`x=1`$ the two ratios agree exactly,
```math
R_{1,p}(1)=R_{2,p}(1)=
                              \frac1{(1-\lambda)^2(1+2\lambda)} .
```
Their product ratio tends to one.

We justify replacing the products of the extracted factors by the infinite products while $`\theta`$ tends to zero. Terms bounded by $`O(p^{-1-\theta})`$ beyond $`Y`$ cost $`O(Y^{-\theta}/\theta)=o(1)`$ by comparison with the integers. This handles the ordinary factors, $`K_p(\theta/2)`$, and all terms of $`\log F_p(x)`$ except $`-a_p p^{-1-\theta}`$. Under elliptic RH,
```math
\sum_{p\le t,\ p\notin S} a_p\log p
                           \ll t(\log(2t))^4 .                     \tag{11}
```
For instance repeat the Perron argument of [`incidence-character-law.md`](incidence-character-law.md) §6 with $`\eta=1/\log t`$ as the distance from the central line, unrelated to the fixed local ratio in this note. The logarithm in a disk reaching distance $`\eta/2`$ from that line is bounded by $`O(\eta^{-1}\log(2+|\Im s|))`$ by Borel–Carathéodory from distance $`\eta/4`$, using the polynomial bound on the full function. Cauchy's estimate bounds the logarithmic derivative at distance $`\eta`$ by $`O(\eta^{-2}\log(2+|\Im s|))`$. The contour at height $`t^3`$ therefore costs $`O(t\log^4(2t))`$, and the higher powers are smaller. This proves (11) at half-integers and hence the general bound. By partial summation the remaining tail is $`O(e^{-\sqrt{\log Y}}(\log Y)^5)=o(1)`$.

It follows that $`G_Y\asymp\theta^2`$ since $`K(\theta/2)\to K(0)>0`$, and
```math
\frac{F_Y}{G_Y}
   \sim \frac{Z(1+\theta)}{Z(1+2\theta)}
                  \frac{K(\theta/2)}{L^S(A,1+\theta)}
   \sim \frac{2K(0)L_H}{C_A\theta^2}.                                 \tag{12}
```
Thus both errors in (10) are negligible even relative to the smaller product. The estimate also verifies the limiting equal label weights asserted for (1) in §5. By (8) the ratio of the two field means in (2) is equivalent to
```math
\frac{R_A h_A}{8 U_0}\frac{F_Y}{G_Y}
               \sim\frac{V_A R_A h_A}{4\eta C_A\theta^2}.
```
This proves (2) using $`\theta^2=1/\log Y`$.

## 7. Checks and scope

The companion script [`incidence-character-transfer-check.py`](../checks/incidence-character-transfer-check.py) enumerates primes through $`500000`$. Including the zero label, the counts in increasing label order are
```math
(75,84,77,87,86,80,85,84)\quad\text{and}\quad(6,3,4,4).
```
These finite counts are checks of the labeling and do not prove the densities. For $`E`$ the script checks a rational point with the prescribed nonzero class (7) on each of the twists
```math
q=9241,\ 31249,\ 139729,\ 330409,\ 456241,\ 1129,\ 231510889
```
in label order. For $`B`$ it independently checks the three upper pairing entries on each of $`q=33289,185161,130489,303409`$ using rational conic tangents and local Hilbert symbols. To specify that check, write a class as a triple $`\alpha=(a,b,ab)`$ with square factors removed, and let $`(e_1,e_2,e_3)=(0,-30Dq,-51Dq)`$. For cyclic indices $`i,j,k`$ take a tangent of
```math
(e_j-e_k)t^2+\alpha_j y_j^2-\alpha_k y_k^2=0
```
at the exact point stored in the script. Evaluate the three primitive integral tangent lines on a common local solution and sum the Hilbert bits against the three coordinates of the second class. This is the conic convention of [`cassels-odd.md`](cassels-odd.md). At the real place and all the tested finite primes except $`D`$, take $`t=0`$ with $`\alpha_i y_i^2=1`$. At $`D`$ take $`t=1`$ and $`\alpha_i y_i^2=x-e_i`$ with $`x=D^2-30Dq`$ for the first row and $`x=D^2`$ for the second. The script checks precisions against all nonzero line values it uses. It also checks 75 local transfer identities by rational arithmetic.

The arithmetic count of the individual groups and the analytic calculation of the limit in (2) are different steps. At every finite prime pair the factorization (8) already exhibits the unknown $`R_A h_A`$ in the first field mass. The conditional prime moment transfers the **relative** local sign law and supplies the normalized products (12). An independent comparison of the field means giving limit one is still needed.
