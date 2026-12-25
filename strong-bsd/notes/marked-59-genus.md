# A genus-character trace at the primes of its class number

Keep $`E:y^2=x(x-10)(x-17)`$ of conductor $`N=19040`$, with real period $`\Omega_E=2\omega^+`$, imaginary period $`i\omega^-`$, and positive integral modular multiplier $`c_\phi\in\{1,2\}`$ as in [`marked-59-calibration.md`](marked-59-calibration.md), called the calibration. Use the minimal models
```math
X_d:\quad Y^2=X^3-73d^2X+72d^3,
                  \qquad d=-111,\ 569 .
```
Heights are full logarithmic canonical abscissa heights. This note gives the remaining nontrivial character of $`\mathbb Q(\sqrt{10},\sqrt{-7},\sqrt{-111})/\mathbb Q`$ after [`marked-59-descent.md`](marked-59-descent.md), called the descent, and an auxiliary rank-zero curve with a nontrivial two-primary group.

Under the classical inputs described below the results are
```math
\begin{array}{c|cc}
          &X_{-111}&X_{569}\\ \hline
       \text{analytic and algebraic ranks}&1&0\\
       \mathrm{Ш}(\,\cdot\,/\mathbb Q)&0&(\mathbb Z/2)^4\\
       L^*(\,\cdot\,,1)/(\Omega\operatorname{Reg})&16&64
 \end{array}                                                         \tag{1}
```
where $`L^*`$ is the first nonzero Taylor coefficient, the period is the full integral over the real curve, and $`\operatorname{Reg}`$ is the full point regulator, one in rank zero. These give the exact BSD equality for the two curves. We use modularity and coprime twisting, the split ring-class Gross–Zagier formula, classical CM theory, the analytic rank-zero and rank-one theorems, the residual and two-descent ingredients of the descent, Cassels's explicit conic pairing and the finite checks specified below. No general small-rank BSD formula is used. The argument and calculations require independent proof review.

## 1. The genus field

The two coprime fundamental discriminants $`-111`$ and $`569`$ and their product $`-63159`$ are all split at $`2,5,7,17`$, meaning the corresponding characters have value $`+1`$ there. Put
```math
K=\mathbb Q(\sqrt{-63159}),\qquad
       M=\mathbb Q(\sqrt{-111},\sqrt{569}).
```
The quadratic extension $`M/K`$ is unramified at every finite place. Indeed the discriminant of the biquadratic field by the conductor-discriminant formula is $`63159^2`$, the square of the absolute discriminant of $`K`$. Thus $`M`$ lies in the Hilbert class field $`\mathcal H_1`$ of $`K`$. Let $`\chi`$ be the nontrivial character of $`\operatorname{Gal}(M/K)`$, inflated to the ideal class group. This is an unramified character of ring conductor one. Its induction to the rationals is the sum of the quadratic characters of discriminants $`-111`$ and $`569`$. Hence, with all finite factors,
```math
L(E/K,\chi,s)=L(X_{-111},s)L(X_{569},s).                \tag{2}
```
The class number of $`K`$ is 252. We will in particular use primes $`3,7`$ as coefficient primes without division by this class number.

## 2. The analytic scale and the integral generator

For these equations the conductors are $`N d^2`$, the Tamagawa products in order $`-111,569`$ are 256 and 64, and both torsion orders are 4. These follow by the Tate reductions in the companion calculation and orders 8 and 28 at good primes 11 and 31 for **each** model. The full two-torsion is rational. The periods are
```math
\Omega_{-111}=\frac{2\omega^-}{\sqrt{111}},
                \qquad \Omega_{569}=\frac{2\omega^+}{\sqrt{569}} .
```
The signs of the twists are respectively negative and positive by the coprime twist rule. At $`d=569`$ one has
```math
\sqrt{569}\,L(X_{569},1)/\omega^+=128.              \tag{3}
```
Indeed the even Gauss sum of the modular primitive over cusps of denominator 569 is a real period after multiplication by $`c_\phi`$, since the denominator is prime to $`N`$ and the weights sum to zero. Thus the ratio belongs to $`\frac12\mathbb Z`$. The interval check below gives (3), also proving the rank-zero part of (1) by the classical rank-zero theorem.

On $`X_{-111}`$ take
```math
R=(1639,53200),\qquad H_R=H_{X_{-111}}(R).
```
The program gives $`14.51<L'(X_{-111},1)<14.55`$. Thus the rank is one by the analytic rank-one theorem. For primitivity, the gcd bounds on the duplication polynomials at $`2,3,5,7,17,37`$ are respectively
```math
4,\quad81,\quad25,\quad49,\quad289,\quad37^4 .
```
The product has cube root below 60000. The estimate (4) of the calibration gives height error below $`0.0141`$ after five duplications, using the verified bound $`2^{62}`$ for the two constants there. The five-step evaluation lies in $`(5.51,5.54)`$. Therefore if $`R`$ had index at least two, some nontorsion point would have primitive abscissa size at most $`60000\exp(5.56/4)<300000`$. Enumeration to this bound gives eight points with nonzero ordinate, and each has height greater than 4 by the same test. Thus $`R`$ is a generator.

For the interval checks use the rounded integer routines and the bounds of §5 of the calibration and §1 of the descent. In (3) the scaled frequency $`2\pi/(569\sqrt N)`$ is between $`1/13000`$ and $`1/12000`$. The program sums through scaled argument 21. The tail is less than $`4\cdot13000 e^{-20.99}`$, which even after multiplication by $`\sqrt{569}/\omega^+<26`$ is less than $`0.002`$. The rounded comparison gives distance less than $`0.01`$ from 128 before allowing the tail. For the derivative the frequency exceeds $`1/8000`$ and the same $`0.004`$ error bound of the descent applies to the truncation at 16. The rounded ratio of the folded sum to $`32(\omega^-/\sqrt{111})\,4^{-5}h_x(32R)`$ differs from one by less than $`0.001`$. Combining these errors gives
```math
\left|\frac{\sqrt{111}\,L'(X_{-111},1)}{32\omega^- H_R}
                                      -1\right|<0.005.               \tag{4}
```

## 3. The actual trace and its index

Let $`y_1\in E(\mathcal H_1)`$ be the image of a maximal-order Heegner point of the chosen split orientation, with the cusp at infinity sent to the origin. Form the full character sum
```math
Y_\chi=\sum_{\sigma\in\operatorname{Gal}(\mathcal H_1/K)}
                                    \chi(\sigma)y_1^\sigma .
```
Let $`\iota:E\to X_{-111}`$ be the usual twist isomorphism over $`\mathbb Q(\sqrt{-111})`$, with the abscissa translation understood. For $`\sigma\in G_K`$, $`\iota^\sigma=\chi(\sigma)\iota`$. Hence
```math
Z=\iota(Y_\chi)
                    =\operatorname{Tr}_{\mathcal H_1/K}\iota(y_1)
                                                     \in X_{-111}(K). \tag{5}
```
This uses no character idempotent with a denominator. Its height is the absolute height of $`Y_\chi`$. The anti-invariant twist of $`X_{-111}`$ by $`K/\mathbb Q`$ is isomorphic to $`X_{569}`$ over $`\mathbb Q`$. Thus $`Z-\bar Z`$ is torsion by (3), so $`2Z`$ agrees with $`kR`$ up to torsion for an integer $`k`$.

Use the split formula of Cai–Shu–Tian, Theorem 1.1 and Theorem 1.5, Special case 1, in the conventions given in [`tame-quintic.md`](tame-quintic.md) §1, https://arxiv.org/pdf/1408.1733v2 . All level primes split, discriminant and conductor are prime to the level, the conductor is one, the unit factor is one and $`\chi=\chi^{-1}`$. The full finite $`L`$-function occurs and the relative Poincaré diagonal over $`K`$ is twice the absolute full height. The modular degree conversion gives the Petersson factor $`2\omega^+\omega^-/c_\phi^2`$. Consequently (2) gives
```math
\frac{\sqrt{63159}\,L'(X_{-111},1)L(X_{569},1)}
                 {4\omega^+\omega^-H_R}
         =\frac{H_{\rm abs}(Y_\chi)}{c_\phi^2 H_R}
         =\left(\frac{k}{2c_\phi}\right)^2 .                       \tag{6}
```
By (3)–(4) the left side is within $`0.005`$ in relative value of $`1024`$. The square root lies in $`(1/4)\mathbb Z`$ up to sign. The only possible square is $`32^2`$. Hence
```math
|k|=64c_\phi,\qquad L'(X_{-111},1)=16\Omega_{-111}H_R .       \tag{7}
```
In particular the trace (5) has nonzero Kummer image at every odd prime. One may apply $`1+\bar{\ }`$ to test divisibility using the primitive rational point and the power of two just determined.

## 4. Corestriction when the coefficient prime divides 252

Fix an odd prime $`p`$, $`A=X_{-111}`$, $`V=A[p]`$. The residual image over $`K`$ is the full general linear group by §2 of the descent. In that argument the only intersection to exclude is equality of $`K`$ with the quadratic subfield in the cyclotomic field of conductor $`p`$, impossible here. We need no linear disjointness from the Hilbert class field. Over every abelian extension of $`K`$ the image contains $`\operatorname{SL}_2(\mathbb F_p)`$, so there is no $`p`$-torsion. The auxiliary primes $`\ell`$ are inert in $`K`$, prime to $`pN\cdot63159`$, greater than 3, with Frobenius on $`V`$ conjugate to complex conjugation. Then $`p\mid \ell+1`$, $`p\mid a_\ell(A)`$ and $`p\mid a_\ell(E)`$.

Take $`m=1,\ell`$ or a product of two distinct such primes, and the associated ring class fields $`\mathcal H_m`$ of $`K`$. Use the same compatible CM points $`y_m\in E(\mathcal H_m)`$ as in the descent, on the original modular curve at level $`N`$. Here we work over the **whole Hilbert class field**. For $`m'=m/\ell`$,
```math
\begin{gathered}
    \operatorname{Gal}(\mathcal H_m/\mathcal H_1)
                        =\prod_{\ell\mid m}\langle\sigma_\ell\rangle ,
                        \qquad |\sigma_\ell|=\ell+1,\\
    \operatorname{Tr}_{\mathcal H_m/\mathcal H_{m'}}\iota(y_m)
                           =a_\ell(E)\iota(y_{m'}),\\
    \overline{\iota(y_m)}
                 =\chi_{-111}(\ell)\,\varphi_\ell^A
                                         \overline{\iota(y_{m'})}.    \tag{8}
 \end{gathered}
```
The last line denotes reduction at any compatible primes above $`\ell`$. Indeed $`\iota`$ is defined over $`\mathcal H_1`$, so it commutes with the relative traces. In reduction $`\varphi_\ell^A\iota=\chi_{-111}(\ell)\iota\varphi_\ell^E`$. The CM reduction formula on $`E`$ in (6) of the descent gives (8). The same scalar occurs at every conjugate place, even if the local choice of the square root defining $`\iota`$ changes.

Set
```math
D(m)=\prod_{\ell\mid m}\sum_{j=0}^{\ell}j\sigma_\ell^j,\qquad
                        Z_m=D(m)\iota(y_m).
```
By (8) the class of $`Z_m`$ modulo $`p`$ is invariant over $`\mathcal H_1`$. For $`g\in G_{\mathcal H_1}`$ the point $`t_g\in A(\mathcal H_m)`$ satisfying $`pt_g=(g-1)Z_m`$ exists and is unique. Thus $`gU-U-t_g`$, where $`pU=Z_m`$, gives a class $`v_m\in H^1(\mathcal H_1,V)`$. Define
```math
z_m=\operatorname{Cor}_{\mathcal H_1/K}v_m .
```
At $`m=1`$ this gives the Kummer class of (5) itself. At primes away from $`m`$, $`v_m`$ satisfies the local Kummer condition by the unramified descent in §3 of the descent. To check its component hypothesis here, **over $`\mathcal H_1`$** the curve $`A`$ is isomorphic to $`E`$, and hence has good reduction at the primes of the twisting discriminant away from $`N`$. At primes of $`N`$ the extension $`\mathcal H_1/\mathbb Q`$ is locally unramified, and $`E`$ has geometric component order two at the odd bad primes. At 2 it has additive reduction of type $`III`$ with geometric order two. This last type also follows from the $`X_{-7}`$ entry in the calibration because $`-7`$ is a square at 2. Thus all geometric component groups needed here have order prime to $`p`$. Corestriction preserves the Kummer condition by compatibility with the point norm.

For $`\ell\mid m`$ let $`\lambda`$ be the prime of $`K`$ over $`\ell`$. It splits completely in $`\mathcal H_{m'}`$ since its ideal is generated by the rational integer $`\ell`$. At each place of $`\mathcal H_1`$ above it the local field is $`K_\lambda`$, and the inertia extension to $`\mathcal H_m`$ gives the full $`\ell`$-factor. Evaluate the singular coordinate at a tame generator $`g`$ mapping to $`\sigma_\ell`$. Before corestriction, at each such place (8) gives the reduction of the coordinate as
```math
\begin{aligned}
  \left(\frac{a_\ell(E)}p
        -\chi_{-111}(\ell)\frac{\ell+1}{p}\varphi_\ell^A\right)
                                                        \overline Z_{m'}
      &= \chi_{-111}(\ell)
             \left(\frac{a_\ell(A)}p-\frac{\ell+1}{p}\varphi_\ell^A\right)
                                                        \overline Z_{m'}\\
      &=-\chi_{-111}(\ell)\ell\,(\varphi_\ell^A)^{-1}
                                   v_{m'}(\mathrm{Fr}_\lambda).
 \end{aligned}
```
This is the calculation of (8) of the descent, applied over the local field at the specified place. The torsion coordinates are identified by reduction. In the last line the Frobenius of the local quadratic field acts on the reduction by $`(\varphi_\ell^A)^2`$.

In the localization of corestriction the summands are the conjugated local classes, one per place of $`\mathcal H_1`$ above $`\lambda`$. Transport the displayed computation to the common field $`K_\lambda`$ in each summand. The generator maps to the same $`\sigma_\ell`$ in each copy by abelianity of $`\mathcal H_m/K`$, and the operator on the right is defined by the reduced rational curve with the same scalar $`\chi_{-111}(\ell)`$. There is no local extension degree, since every completion already equals $`K_\lambda`$. Summing therefore gives exactly
```math
z_m(g)=-\chi_{-111}(\ell)\ell\,(\varphi_\ell^A)^{-1}
                                  z_{m'}(\mathrm{Fr}_\lambda).       \tag{9}
```
This equality relates **two sums**. In particular one does not replace the lower sum by 252 copies of a single lower local value. It is the localization of the corestricted lower class. Equation (9) holds also when $`p\mid252`$.

The extra sign in (9) is a unit and the finite-singular map still interchanges signs. The simultaneous Chebotarev and reciprocity argument in §4 of the descent applies to $`z_1,z_\ell,z_{\ell_1\ell_2}`$ over $`K`$ because the initial class has plus sign and is nonzero by (7), off the auxiliary primes we have the Kummer conditions, and the full action on $`V`$ over $`K`$ gives the same independent prescriptions. Hence $`\operatorname{Sel}_p(A/K)=\mathbb F_p z_1`$. Since $`X_{569}`$ is the other rational constituent of $`A/K`$, both curves have trivial odd-primary Tate–Shafarevich groups by restriction and corestriction.

## 5. The two-primary groups

Use the exact squareclass search of §5 of the descent, in the root order $`(-9d,d,8d)`$ on $`X_d`$. For $`d=-111`$ take the two independent torsion points and $`R`$, adding the local abscissa 4 at 2. The remaining candidate counts after the real place and $`2,5,7,17,3,37`$ are
```math
8192,\ 1024,\ 256,\ 64,\ 32,\ 8,\ 8 .
```
This proves triviality at two. For $`q=569,\ d=q`$, use the first two torsion points and add the local abscissae 1 at 2 and $`-2`$ at 7. The counts after the real place and $`2,5,7,17,q`$ are $`2048,256,128,64,64,64`$. The checks include the full local orders and membership of the following six independent Kummer classes. Modulo the two torsion classes the last search has basis
```math
b_1=(1,-1,-1),\qquad b_2=(2,-2,-1),\qquad
       b_3=(1,q,q),\qquad b_4=(q,1,q).
```
We use Cassels's explicit two-descent pairing with the conic tangents as in [`cassels-full-pair.md`](cassels-full-pair.md) §2. It suffices to compute only the last two columns on the first three rows. At infinity and the places $`2,5,7,17`$ the entries of $`b_3,b_4`$ are local squares. At every other good prime except $`q`$, the conics have good reduction and the primitive tangent values are of even valuation when nonzero on primitive local points. Indeed each conic projection remains primitive, since $`t`$ and two vanishing coordinates would force the third to vanish as well. The unimodular isotropic ternary equation has local form $`uv=\lambda w^2`$ with unit $`\lambda`$ and tangent $`v=0`$. If the tangent value is nonunit then $`u`$ is a unit, proving the even valuation. Thus only the place $`q`$ contributes.

For a row $`b`$, index its entries cyclically by $`i,j,k`$. Use the conic
```math
(e_j-e_k)t^2+b_j z_j^2-b_k z_k^2=0,
                    \qquad(e_1,e_2,e_3)=(-9q,q,8q).
```
Take the following rational points in coordinates $`(t,z_j,z_k)`$, with the column giving the omitted index $`i`$. Divide each polar form by the positive gcd of its coefficients.

| row | $`i=1`$ | $`i=2`$ | $`i=3`$ |
|---|---|---|---|
| $`b_1`$ | $`(0,-1,1)`$ | $`(-1,67,72)`$ | $`(-1,59,47)`$ |
| $`b_2`$ | $`(-1,-23,-71)`$ | $`(-1,95,-18)`$ | $`(-1,27,46)`$ |
| $`b_3`$ | $`(0,-1,1)`$ | $`(5,-12,-569)`$ | $`(-2,569,23)`$ |

At $`q`$, common local points $`(t,z_1,z_2,z_3)`$ for the first two rows are specified modulo $`q^2`$ by
```math
(0,1,318157,318157),\qquad
        (0,245992,288591,318157).
```
Take the individual Hensel lifts with $`b_i z_i^2=1`$. For the third row take $`(1,0,-273,230)\bmod q`$, lifting $`z_2^2=-10,\ z_3^2=-17`$ with $`z_1=0`$. The valuations and leading units modulo $`q`$ of the three tangent values on these lifts are
```math
\begin{pmatrix}
         (0,172)&(0,425)&(0,118)\\
         (1,132)&(0,161)&(0,263)\\
         (0,43)&(0,170)&(0,40)
      \end{pmatrix}.
```
They are determined by the indicated precisions. Since $`q\equiv1\bmod4`$, the Hilbert symbol bit against $`q`$ is the nonsquare bit of the leading unit. Summing the bits in positions $`2,3`$ and in positions $`1,3`$ gives the two columns
```math
\begin{pmatrix}1&1\\1&0\\0&0\end{pmatrix}.
```
The lower $`2`$-by-$`2`$ pairing block is zero by alternation and the $`(3,4)`$ entry. The upper-right block is invertible, so the pairing is perfect modulo the torsion classes independently of the $`(1,2)`$ entry. The radical on the Tate–Shafarevich two-torsion is its intersection with the subgroup of doubles, by the Cassels pairing theorem. Thus there are no higher two-primary elements or nonzero two-divisible part. This proves the second group in (1).

## 6. Consequences

Equations (3) and (7) give the two analytic quotients in (1). The finite Tamagawa products and the torsion order 4 give the same values $`256/16=16`$ and $`64\cdot16/16=64`$ after multiplying by the respective group orders. In particular all seven nontrivial rational quadratic constituents for the multiquadratic field in the introduction now have exact rank-zero or rank-one formulas and trivial Tate–Shafarevich groups, by combining $`d=-111`$ here with the six values of $`d`$ in the descent. The auxiliary $`d=569`$ is outside that set.

This also proves the real and arithmetic formulas for twists corresponding to affine sets of these characters avoiding the identity, using the standard isogeny invariance and Weil restriction compatibility of the full BSD formula. Explicitly let $`L=\mathbb Q(\sqrt{10},\sqrt{-7},\sqrt{-111})`$, let $`J`$ be any subgroup of its character group and $`L_J`$ the fixed field of the common kernel of $`J`$. For $`a`$ a character outside $`J`$, the Weil restriction to $`\mathbb Q`$ of $`E^a/L_J`$ is isogenous to $`\prod_{b\in J}E^{ab}`$, by the character decomposition of the regular representation over $`\mathbb Q`$. All factors occur in the seven just proved. Applying the indicated standard compatibilities transfers their full formulas to $`E^a/L_J`$. For example over $`\mathbb Q(\sqrt{10},\sqrt{-7})`$ the twist by $`-111`$ has constituents $`-111,-1110,777,7770`$ and rank two. The isogeny can change the two-primary group, so the rational vanishing statements alone do not assert field vanishing at two. On the odd-primary groups, the character maps are invertible up to powers of two.

For the original curve every such base change contains the identity character. Its rank-two rational term remains, and (1) gives no independent comparison for that term.

Run the companion script with cypari2 available and the calibration and descent scripts in the same directory.

```sh
python3 -B marked-59-genus.py
```

The replay checks the numerical and local inputs above, including the exact rational tangent data, the two local lifting precisions, the character splitting and class number, and the finite squareclass searches. The split Gross–Zagier theorem and the cohomological and CM arguments are mathematical inputs to the proof, outside the finite script.

The companion calculation is in [`marked-59-genus.py`](../checks/marked-59-genus.py).
