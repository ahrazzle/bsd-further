# The ordinary comparison for the conductor 1088 witness

This is a proposed continuation of the direct witness proof. Take
```math
E:\ y^2=x^3+x^2-25x+39,\qquad K=\mathbb Q(\sqrt{-151}),\qquad p=5.
```
Write $`w,\bar w`$ for the primes over 5. We use a pair of independent tame linear tests, the ordinary étale quotient at 5, and reciprocity on a smooth divisor. The comparison argument needs neither a higher-rank main conjecture nor the horizontal switches in the October paper.

## Statement and inputs

Let $`\Gamma\simeq\mathbb Z_5`$ be the maximal free pro-5 quotient of the ring class tower at 5. Write $`1+t`$ for its chosen generator. Use a bounded number of split tame directions of increasing depth, with the following properties.

* Every moving rational prime $`q`$ is good and $`5\nmid\#E(\mathbb F_q)`$. The tame characters are trivial at $`w,\bar w`$.
* The linear part of the alternating Kummer differential on $`t=0`$ spans the two-dimensional space of mixed entries modulo 5. The linear test of the finite note supplies such tuples with a bounded number of directions. Retain two independent entries on passage to a subsequence.
* Take compatible marked limits as in §3 of the [October 7 low-corank manuscript](../SOURCES.md) at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`. Keep global and local cochain models, their maps, conjugate duality, reciprocity and the local étale quotient. Include the point classes at the tame center and at every fixed finite character of $`\Gamma`$.

The fixed rational support is $`2,5,17`$ since the class number is seven. Put
```math
R=\mathbb Z_5[[t,\mathbf u]],\qquad R_0=R/(t).
```
Use $`\chi`$ for the product character and fix the simultaneous reciprocity convention in which the weighted sums correspond to $`T_5E(\chi)`$. Write $`C_w`$ for the complex with strict condition at $`w`$, full condition at $`\bar w`$ and full conditions away from 5 on the support. Let $`L_w`$ be its differential determinant up to an integral unit. Write $`b_w^0`$ for the bounded, 5-depleted single series without the non-5 Euler factors, and $`B_w`$ for the product with the two opposite orientations and full depletions, as in October §6. Use the same orientations and CM labels in the point and series constructions. Write $`\mathcal V`$ for the complete unramified coefficient DVR there, including its bounded coefficient enlargement when needed. We claim
```math
B_w\ \sim\ L_w\qquad\text{in }\mathcal V[[t,\mathbf u]],
                                                                    \tag{1}
```
where $`\sim`$ denotes equality up to an integral unit. In fact $`L_w\sim\ell^2`$ for a power-series coordinate $`\ell`$ over $`\mathbb Z_5[[t]]`$, and $`b_w^0\sim\ell`$. After removing all tame variables this yields (1) for the actual conductor-one tower over $`\mathcal V[[t]]`$, where the additional finite calculation below gives $`b_w^0\sim t`$ and $`L_w\sim t^2`$. Consequently every cyclic layer $`K_n/K`$ of degree $`5^n`$ has rank $`5^n+2`$ and trivial 5-primary Sha under the specified inputs. The same argument applies at the other choice of $`w`$.

The calculations also retain the cyclic extension of degree five from the conductor 11 character. In its compositum with the 5-primary tower, the proposed conclusion for every finite intermediate extension $`D/K`$ is
```math
\operatorname{rank}E(D)=[D:K]+2,\qquad
 \mathrm{Ш}(E/D)[5^\infty]\simeq
 \begin{cases}
     (\mathbb Z/5)^2 &\text{if } L\subseteq D,\\
     0 &\text{otherwise},
 \end{cases}
```
where $`L`$ is the degree-five extension defined by the linear cancellation in §8. The first derivative controls the cyclic quotients outside the exceptional line. Its quadratic term there and the two local indices in §9 account for the groups of order 25.

Here are the dependencies. We use the [finite conductor 1088 calculation](determinant-example.md), the rank and unit conclusions in the [direct calculation](direct-witness.md) including their cohomological and prime-prescription inputs, and the finite-model and marked-operations lemma of October §3. We use the CM disk and class-field descriptions and the Hecke and Atkin–Lehner actions in October §6. The needed analytic interpolation is explained below for this good prime. The local character at 5 is fixed on each finite-character fiber. In particular the nonzero tame Frobenius condition in the unramified-variable proof of the two-local-lines lemma there is unavailable here. We give the local argument separately.

## 1. A primitive local row and a smooth divisor

The ordinary trace is $`a_5=-4`$. For $`P=(-1,8)`$ the addition law gives
```math
-x([10]P)/y([10]P)\equiv15\pmod {25}.
```
For example, the parameter is
$`271167427973136847523706878530465449610/ 16041736332460088172191422807873728362209`$.
The formal logarithm equals its parameter modulo 25 on $`5\mathbb Z_5`$. Hence $`\log_\omega P`$ is a unit. As $`\#E(\mathbb F_5)=10`$, the logarithm takes $`E(\mathbb Q_5)`$ into $`\mathbb Z_5`$ and the reduction kernel is identified with $`5\mathbb Z_5`$. The image modulo that subgroup has order five, so the kernel of the logarithm on $`E(\mathbb Q_5)`$ has order two. In particular $`E(\mathbb Q_5)[5]=0`$.

By local duality and Euler characteristic the full local complex at each prime over 5 has just a free rank-two term in degree one over $`R`$. At every finite place of the support away from 5 the residual complex is acyclic, by the good-prime test and the bad-prime check in the direct proof. Those complexes stay acyclic. The local and global assertions here and below use the finite free models with derived base change. For the moving diagrams the number of places stays bounded. At a fixed Artin precision one retains the finitely many operations required there. The countable set of fixed character levels can be included by a diagonal choice, retaining successively more levels as precision increases.

On $`t=0`$ use Kummer conditions at both 5-adic places. Write $`J`$ for the resulting alternating matrix of size three, in sign order $`+,+,-`$. Its integral constant term is zero. Write
```math
W=(J_{23},-J_{13},J_{12})^{\mathsf t}=(x,y,z)^{\mathsf t}.
```
The first two entries have independent linear terms modulo 5. The third has zero linear term. Let $`\lambda`$ denote localization to the $`w`$-Kummer line in the basis given by logarithm. Its constant row is primitive already on the plus summand, by $`P`$. Thus $`\lambda W`$ has nonzero linear term modulo 5. In this model the weighted point class satisfies $`Z=gW`$ with $`g\in R_0^\times`$ by the finite unit comparison and compactness.

First imposing strictness at $`w`$ adds the row $`\lambda`$. Making $`\bar w`$ full adds a column whose projection to the original degree-two term is $`\pm\lambda^{\mathsf t}`$ modulo the image of $`J`$, by conjugate duality. Equivalently, the connecting map for the added singular line is adjoint to the removed Kummer localization on that projection. A column operation therefore gives the matrix
```math
\begin{pmatrix}J&\pm\lambda^{\mathsf t}\\ \lambda&*\end{pmatrix}
                                                     \quad\text{over }R_0.
```
The determinant is $`\pm(\lambda W)^2`$, using $`\operatorname{adj}J=WW^{\mathsf t}`$. The residual matrix has rank two. In the full family strict and full are exact conjugate complements. The same graded skew compact pairing as for the Kummer complex gives an alternating minimal differential, now of size two, over $`R`$. Write it as
```math
\begin{pmatrix}0&\ell\\-\ell&0\end{pmatrix}.
```
Consequently $`L_w\sim\ell^2`$, and $`\ell(0,\mathbf u)\sim\lambda W`$ by unique factorization in $`R_0`$. In particular $`\ell`$ has a unit partial derivative in a tame direction. Replacing that variable by $`\ell`$ is an automorphism over $`\mathbb Z_5[[t]]`$. For the remaining variables $`\mathbf v`$ we have
```math
A=R/(\ell)\simeq\mathbb Z_5[[t,\mathbf v]] .
```
In these coordinates $`H^1(C_w\otimes_R A)=A^2`$, compatibly with further specialization.

## 2. A class outside the local Kummer line

Write $`T=T_5E`$. At $`\bar w`$ the ordinary filtration has unramified rank-one quotient $`T^-`$. Frobenius acts by the unit root of $`X^2+4X+5`$, which is congruent to one modulo 5 and different from one. Use the corresponding twisted quotient $`T^-(\chi)`$.

We record the local criterion at $`t=0`$ and at finite characters of $`\Gamma`$, after inverting 5. At either 5-adic place the character is then fixed and finite, independent of the tame variables. For such a character $`\xi`$, the Kummer line is exactly the kernel of
```math
H^1(T(\xi))\longrightarrow H^1(T^-(\xi)).
                                                                    \tag{2}
```
Indeed the ordinary character on the quotient stays nontrivial after every finite twist, since its Frobenius eigenvalue is no root of unity. The dual of the connected piece with Tate twist is the untwisted étale quotient before the character is applied. Local duality thus makes (2) surjective. The two spaces have dimensions two and one by Euler characteristic, since the dual of the étale quotient with Tate twist has infinite inertia. Over the finite local extension cutting out $`\xi`$, multiplication by the residue point order sends every point into the formal group. Its Kummer class comes from the connected part, by formal division. After inverting 5 the Kummer subspace at $`\xi`$ has dimension one, by the logarithm, the normal basis theorem and character projection. This proves the criterion. Kummer lines for inverse characters annihilate one another exactly by local duality. These descriptions extend by scalars in the tame variables.

Put $`F_0=\operatorname{Frac}(A/(t))`$. On this field $`W\ne0`$, since $`\ell(0,\mathbf u)`$ cannot divide both $`x`$ and $`y`$ with their independent linear parts. The rank of $`J`$ is two, so the both-Kummer space has dimension one, generated by $`W`$. Its $`w`$-localization is zero. The strict-at-$`w`$, finite-at-$`\bar w`$ space therefore has dimension one, whereas the strict/full space has dimension two. The kernel of localization from the latter to the singular quotient at $`\bar w`$ is precisely the former, by the local triangle. Choose one of the two basis classes $`X`$ over $`A`$ whose localization over $`F_0`$ is outside the Kummer line.

This remains true at the generic point of $`\ell=0`$ for every sufficiently high finite character. To see it without assuming integral flatness of the étale cohomology, use the minimal local complex for $`T^-(\chi)`$ over $`A`$. Its residual action is trivial, so the ranks in degrees zero, one and two are $`1,2,0`$, as $`\mu_5(\mathbb Q_5)=1`$. Write $`d`$ for its single boundary column and $`c_X`$ for the image column of $`X`$. Then
```math
D=\det(d,c_X)\in A
```
has nonzero reduction at $`t=0`$ by (2), since $`d\ne0`$ over $`F_0`$. Some coefficient of $`\mathbf v`$ is a nonzero bounded series in $`t`$. By one-variable Weierstrass preparation it stays nonzero at $`1+t=\theta`$ of sufficiently high 5-power order. With $`\mathcal O_\theta=\mathbb Z_5[\theta]`$ we may thus work over
```math
F_\theta=\operatorname{Frac}(\mathcal O_\theta[[\mathbf u]]/
                              (\ell_\theta))
                    \simeq\operatorname{Frac}(\mathcal O_\theta[[\mathbf v]]).
```
The class $`X_\theta`$ is strict at $`w`$ and outside the Kummer line at $`\bar w`$ over $`F_\theta`$.

## 3. Interpolation with constant local tame characters

Here are details of the single series used in the comparison. They specialize the CM construction in October §6 to the good target and the active tame slice. Let $`V`$ be the canonical 5-isogeny on the ordinary source, let $`G=c_E^{-1}\log_\omega\phi`$, and use
```math
\mathcal H^0=
              \frac{\log_\omega([5]\phi-[a_5]\phi V+\phi V^2)}{5c_E}
                    =P_5(V)G,\qquad P_5(Z)=1-\tfrac{a_5}5 Z+\tfrac15 Z^2 .
```
This is integral on the ordinary formal region by the Frobenius polynomial argument of the conductor 1088 calculation and $`c_E\in\mathbb Z_5^\times`$. On each disk it gives a bounded measure in the Serre–Tate coordinate $`z`$ via the transform $`\int z^x\,d\mu(x)`$. Its support is on the units. In fact the five sources of the canonical quotient to a fixed target $`B`$ have parameters $`\zeta z`$ for $`\zeta^5=1`$, and the Hecke relation gives the sum of their $`G`$-values as $`a_5G(B)-G(VB)`$. The corresponding sum of the five $`\mathcal H^0`$-values is zero. Taking transforms shows $`5\mu|_{5\mathbb Z_5}=0`$.

For clarity, the CM labeling used here is the usual one from the order-class sequence and ordinary Serre–Tate theory. At tame conductor $`s`$, the centers have order $`\mathcal O_s`$. The points $`z=\zeta_{5^j}^{\,i}`$ with $`i`$ a unit have order $`\mathcal O_{5^js}`$, since the two local actions of a lifting endomorphism must agree modulo $`5^j`$. Over each center these roots are a torsor under $`(\mathbb Z/5^j)^\times`$, acting by the ratio of the local units. The order-class kernel has that same size since all units of $`K`$ are signs. Write $`\eta:\mathbb Z_5^\times\to\Gamma`$ for the ratio label in the chosen convention. Choose ideals $`\mathfrak a`$ indexing the disk centers, with Artin values $`t_{\mathfrak a}`$ in $`\Gamma`$, frame transport exponents $`\delta_{\mathfrak a}`$ and tame weights $`\psi_s(\mathfrak a)`$. Thus the root with exponent $`i`$ over $`\mathfrak a`$ has label $`t_{\mathfrak a}+\eta(i/\delta_{\mathfrak a})`$. With additive notation for $`\Gamma`$ and group-like powers $`[y]`$, form
```math
b_s^0=\sum_{\mathfrak a}
     [t_{\mathfrak a}-\eta(\delta_{\mathfrak a})]\psi_s(\mathfrak a)
                   \int_{\mathbb Z_5^\times}[-\eta(x)]\,d\mu_{\mathfrak a}(x).
```
Pass to the bounded coefficient limit $`b_w^0`$. Evaluation at $`t=0`$ sums the centers. Both canonical quotient translations preserve the tame weights by the triviality at 5. Hence
```math
b_w^0(0,\mathbf u)=2c_E^{-1}\lambda Z,       \tag{3}
```
up to a group-like translation, since $`P_5(1)=2`$.

For a high finite character $`\theta`$, let $`5^j`$ be the conductor of $`\theta\eta`$. Multiplying $`b_s^0(\theta,\mathbf u)`$ by the nonzero Gauss sum of $`\theta\eta`$ gives the weighted sum of the $`\mathcal H^0`$-values at the primitive roots, by finite Fourier summation. The two terms involving $`V`$ factor through lower conductors and disappear by primitivity. The remaining sum is precisely the unnormalized weighted $`G`$-sum over the ring class orbit of conductor $`5^js`$.

For this fixed $`\theta`$, write $`Z_\theta`$ for the weighted point class in the global model over $`\mathcal O_\theta[[\mathbf u]]`$, formed by Shapiro and coefficient projection at the stages. Its localizations after inverting 5 are Kummer at both places. We explain why the preceding logarithmic calculation continues to hold in this model. Trace the orbit point first to the field cut out by the joint finite characters. The local extensions there at 5 are the fixed extensions cut out by $`\theta`$, since the tame characters are trivial there. The possibly growing degree of the trace requires no denominator. Restriction of the Shapiro class to that fixed local extension yields the sum of the conjugate Kummer classes with their group weights. Thus after logarithm its value at $`w`$ is the same weighted sum of local logarithms. At fixed $`\theta`$ the local logarithm has a fixed denominator bound on all points of this one finite extension. The scalar projections and the finite-character idempotent on the local side likewise have fixed denominators. Consequently these identities pass to the limit at every fixed coefficient precision, first clearing the fixed denominators. Fixed-character substitution commutes with bounded coefficient limits since $`\theta-1`$ is topologically nilpotent. After inverting 5, restriction and logarithm identify the local Kummer line with a one-dimensional character space by the normal basis theorem. In particular $`b_w^0(\theta,\mathbf u)`$ is a nonzero scalar multiple of the localization coordinate of $`Z_\theta`$, allowing a finite extension of the measure coefficients and an invertible group-like translation. No scalar bound uniform in $`\theta`$ is used.

## 4. Reciprocity and integral cancellation

Pass to $`F_\theta`$, extending the constants if necessary. Pair $`X_\theta`$ with the conjugate of $`Z_\theta`$ by global reciprocity. Their characters are inverse. The local terms away from 5 vanish by acyclicity, and the term at $`w`$ vanishes by strictness. The term at $`\bar w`$ therefore vanishes. At $`\bar w`$ the first class lies outside its Kummer line, whereas the conjugate of the point class lies on the inverse Kummer line. The exact annihilator statement in §2 forces the latter localization to be zero. Thus $`Z_\theta`$ has zero localization at $`w`$ over this field.

By §3 this gives $`b_w^0(\theta,\mathbf u)=0`$ modulo $`\ell_\theta`$ after inverting 5. The coordinate substitution for $`\ell`$ also works over the extended coefficient integers, so the quotient is torsion-free and the vanishing holds integrally. Reducing $`b_w^0`$ modulo $`\ell`$ gives a series in $`t,\mathbf v`$. Each coefficient of $`\mathbf v`$ vanishes at every sufficiently high $`\theta`$. One-variable preparation makes each zero. Thus
```math
b_w^0=\ell H,\qquad H\in\mathcal V[[t,\mathbf u]].
```
At $`t=0`$, equation (3), the unit relation $`Z=gW`$, and $`\ell(0,\mathbf u)\sim\lambda W\ne0`$ make $`H(0,\mathbf u)`$ a unit by cancellation. Hence $`H`$ is a unit.

The non-5 depletion factors at 2 and 17 are units, as their central values are $`1`$ and $`1+1/17`$. Reversing orientations by Atkin–Lehner changes the raw logarithmic sums by a sign and a group-like translation, since the cusp correction is torsion. These equalities at high finite characters give the corresponding series identities by bounded uniqueness, as in October (11). Therefore $`B_w\sim(b_w^0)^2`$, proving (1).

To remove any tame variable, use the split Hecke trace at that moving prime $`q`$. For either single series it contributes
```math
a_q-\chi_{\rm old}(\operatorname{Frob}_{v_q})
                     -\chi_{\rm old}(\operatorname{Frob}_{v_q})^{-1}
```
up to orbit translation, since the two horizontal quotients are removed from the Hecke sum. This factor is a unit at every stage since $`q\equiv1\bmod5`$ and $`5\nmid\#E(\mathbb F_q)`$. Its marked limit remains a unit. For the arithmetic model the removed full and unramified local complexes are acyclic, so inflation identifies the specialized determinant up to a unit. The specialized model with every tame direction removed computes the fixed-group cohomology of the genuine tower. The single series likewise specializes, up to units, to the conductor-one construction. This proves the assertion on that line, allowing simultaneous zero. For the conductor-one power series the descent of its ideal to $`\mathbb Z_5[[t]]`$ also follows from the equality with the arithmetic ideal over the unramified coefficient extension.

## 5. The first coefficient in the genuine direction

For this curve we can exclude simultaneous zero by a second finite calculation. It uses the same 70 CM disks, vertices $`b_i`$, coefficient polynomial $`P+fQ`$, and 17-isogeny orientation as the conductor 1088 calculation. The companion [`ordinary-moment.py`](../checks/ordinary-moment.py) uses the data of [`heegner-1088.py`](../checks/heegner-1088.py). The first check below concerns the single series $`b_s^0`$ with $`s=11`$, the tame weight set to one and the genuine variable retained.

### Labels in the tower

Normalize the parameter by taking $`1+t=[\eta(6)]`$. Since the class number is seven, $`\eta`$ identifies $`1+5\mathbb Z_5`$ with $`\Gamma`$. For a 5-adic unit put
```math
\mathcal L(x)=\frac{x^4-1}{5}\cdot4^{-1}\pmod 5 .
```
It is the exponent of $`\eta(x)`$ modulo 5. Extend it by zero on $`5\mathbb Z_5`$. Use the quotient action of an ideal on CM curves. With this convention a principal ideal $`(a)`$, prime to 5, acts on the Serre–Tate parameter at its CM center by the power
```math
s(a)=a_{\rm conn}/a_{\rm et}.
```
Indeed for an isogeny $`a`$ with dual $`\widehat a`$ the Serre–Tate pairing satisfies $`q'(ae,e')=q(e,\widehat a e')`$ on the two étale Tate modules. For an endomorphism identified using the polarization, the two scalars are $`a_{\rm et}`$ and $`a_{\rm conn}`$. This also gives the exponent for prime-to-5 quasi-isogenies by composition. Use $`\eta`$ for the label that sends a primitive root parameter to its indicated power.

Let $`\mathfrak a`$ be the chosen prime over 2, and use the sign of $`\sqrt{-151}`$ for which $`\gamma=(338595+11\cdot5069\sqrt{-151})/2`$ is divisible by $`\mathfrak a`$. Thus $`\sqrt{-151}\equiv-1\bmod4`$ at $`\mathfrak a`$. In the maximal order,
```math
\mathfrak a^7=(\alpha),\qquad \alpha=(19-\sqrt{-151})/2.
```
This follows by norm and the same congruence at 2. The connected prime $`\mathfrak p`$ above 5 acts by Frobenius on the reductions, so its maximal-order class is that of $`\mathfrak a^{60}`$, or $`\mathfrak a^4`$. The element $`(3-\sqrt{-151})/2`$ has norm 40 and is divisible by $`\mathfrak a^3`$. Its other prime factor has class $`\mathfrak a^{-3}=\mathfrak a^4`$, hence is $`\mathfrak p`$.

Consequently $`\sqrt{-151}\equiv-7\bmod25`$ at the connected embedding. With $`\beta=\gamma/17`$, direct calculation gives
```math
s(\alpha)\equiv23,\qquad s(\beta)\equiv4\pmod{25}.
```
As $`\Gamma`$ is taken from the tower without the tame conductor, the ideal label $`t_{\mathfrak a}`$ satisfies $`7t_{\mathfrak a}=\eta(s(\alpha))`$. Its exponent in the chosen generator is thus $`\mathcal L(23)/7=1\bmod5`$.

Choose one Serre–Tate frame at vertex zero. Pull each disk function back to this disk along the first $`i`$ two-isogenies. Equivalently, use the transported frame there, so that $`\delta_{\mathfrak a^i}=1`$ in §3. These isogenies act on the underlying curves, with the cyclic levels at each vertex chosen as in the 70-cycle. The oriented CM levels extend uniquely on each disk since their orders are prime to 5. One may take representatives prime to the level, with the same actions and labels to the needed precision, by multiplying by principal ideals congruent to one at the two primes over 5 and at 11 to arbitrary prescribed depth. More explicitly, choose a scalar locally cancelling the ideal at every prime of the level and congruent to one at 5 and 11, by weak approximation. Its local power at 5 is one modulo 25. Thus neither the root labels through conductor 25 nor the series coefficients through degree fourteen modulo 5 are affected. This justifies using the two-isogenies even though 2 divides the level.

### Transported modular curves

Here all series are taken in characteristic five over an algebraic closure of the residue field. Write $`b_i(z)`$ for the coefficient in the normalized equation $`y^2=x^3+x+b_i(z)`$ obtained after $`i`$ steps, with $`b_i(1)=b_{i\bmod70}`$. The choice of normalized equation is unique locally after fixing the sign at the center. The differential transports with pullback factor one. The normalized Vélu formulas lift over the disk to
```math
r_i^3+r_i+b_i(z)=0,\qquad b_{i+1}(z)=2b_i(z)-r_i ,
```
with the root prescribed at the center. It is simple since the cubic is nonsingular. The recurrence is also used past step 70.

Set $`U_i=\sqrt2\, b_i(z)`$, $`h_i=(U_i-1)/(U_i+1)`$, and $`D=z\,d/dz`$. The following normalization needs no choice of an integral lift of the equations of the disks. Substitution of $`b_i=-r_i^3-r_i`$ and $`b_{i+1}=-2r_i^3-3r_i`$ gives
```math
d\log h_{i+1}=\tfrac12\,d\log h_i .
```
The composite of 70 steps has ideal $`\mathfrak a^{70}`$, generated by $`\pm\alpha^{10}`$ in $`\mathcal O_{11}`$ because the class has order 70 there and the only maximal-order units are signs. Put $`s_*=s(\alpha)^{10}`$. Thus $`b_{70}(z)=b_0(z^{s_*})`$, the sign being fixed by its nonzero central value. Since $`s_*\equiv 2^{-70}\equiv-1\bmod5`$, the function $`D h_0/h_0`$ is invariant under $`z\mapsto z^{s_*}`$.

This function must be constant. The exponent $`s_*`$ has infinite order, by the distinct valuations at the two primes over 2 of $`\alpha`$ and its conjugate. Distinct 5-adic exponents give distinct power substitutions in characteristic five. If an invariant series were nonconstant, subtracting its constant term would give a parameter of finite positive order. The Laurent series field is finite over the field generated topologically by such a parameter, so only finitely many automorphisms could fix it. Moreover $`D h_0/h_0`$ is nonzero since $`b_0`$ is a local parameter after subtracting its center. Indeed $`j=3/(1-2b^2)`$ has nonzero derivative there, and the tame-level map is étale at these ordinary points with no extra automorphisms. As $`D^5=D`$, the constant belongs to $`\mathbb F_5^\times`$. Replacing $`z`$ by a unit power makes $`D h_0/h_0=1`$. A common such frame change alters the first moment only by a multiple of the total central value, which vanishes modulo 5.

For the computation put
```math
u=\frac{z-z^{-1}}{2\sqrt2},\qquad
 H=\frac{z+z^{-1}}2=\sqrt{1+2u^2},\qquad D=\frac H{\sqrt2}\frac d{du}.
```
For use also in §8 we work modulo $`u^{15}`$, an ideal preserved by $`D`$. The normalization becomes
```math
H b_0'=b_0^2-\tfrac12 .
```
This recurrence determines all coefficients below degree fifteen except at degrees five and ten. The degree-five coefficient can be set to zero by a common parameter change
```math
z\longmapsto z\bigl(1+A(z-1)^5+\tbinom A2(z-1)^{10}\bigr)
                              \pmod{(z-1)^{15}}.
```
Indeed $`b_0`$ has a unit linear coefficient. Over the residue field this substitution commutes with $`D`$ and all power substitutions. For $`A\in\mathbb F_5`$ it is the power $`1+5A`$, and all the identities are polynomial in $`A`$ of degree at most two at this precision, proving them for arbitrary residue scalars.

Once degree five is fixed, the endpoint condition $`b_{70}(z)=b_0(z^{-1})`$ at this precision fixes degree ten. Here $`s_*\equiv-1\bmod25`$. Two solutions of the differential equation with the same lower coefficients have $`h_0`$-ratio $`1+C(z-1)^{10}`$ since $`D h_0=h_0`$. Thus they are related by $`z\mapsto z(1+C(z-1)^{10})`$. The recurrence transports this substitution to every vertex. To satisfy the endpoint condition it must commute with inversion, since $`b_0`$ is an invertible local coordinate up to a constant. Comparing degree ten forces $`2C=0`$. The certificate uses degree-ten coefficient $`4+T+T^2+3T^3+3T^5+2T^6`$ in the residue field of the original calculation and checks the full endpoint identity.

For $`d=2^j17^e`$ dividing 1088, the pulled-back series for $`E_6(d\tau)`$ at vertex $`i`$ is
```math
(-1)^j\sqrt2\, b_{i+j+33e}\bigl(z^{s(\beta)^{-e}}\bigr).
                                                                    \tag{4}
```
Indeed $`\mathfrak a^{33}=(\beta)\mathfrak b`$ relates the 33-step quotient to the 17-quotient. The principal factor acts on the deformation by $`s(\beta)`$, which must be undone to obtain the latter quotient. The normalized invariant and the Tate differential contribute the same constant factors as in the center calculation. Equivalently, the target $`j`$-series and the condition $`E_4=1`$ determine the $`E_6`$-series up to the common sign fixed at that center. For $`e=1`$, the power in (4) is $`19\equiv-6\bmod25`$, so $`u(z^{19})=-u-u^{11}+u^5 H\bmod u^{15}`$. The factor $`s(\beta)^{-1}`$ in (4) matters even though the centers agree.

Under this pullback the modular derivation on the given rational expressions is $`2^iD`$. In fact $`D h_k=2^{-k}h_k`$, hence applying $`2^iD`$ to each expression $`U`$ in (4) gives $`d(U^2-1)/2`$, using $`s(\beta)^{-1}\equiv4\bmod 5`$. These are exactly the differential equations used in the original congruence. Form
```math
F_i=(2^iD)^3(-P/Q)
```
using (4) for the modular coordinates. Each $`Q`$ has nonzero constant term. By the identity $`\overline{\mathcal H^0}=\theta_{\rm mod}^3 f`$ on the ordinary curve, these are the reduced disk transforms.

### The logarithmic moments

Let $`M`$ denote integration of $`\mathcal L`$ against the measure of a disk transform, reduced modulo five. In particular $`M(z^x)=\mathcal L(x)`$. For $`0\le j<25`$, $`M((z-1)^j)`$ is the $`j`$-th finite difference of $`\mathcal L`$ at zero. Direct substitution gives
```math
(0,0,2,3,0,0,1,1,1,0,\ldots,0).
```
The function factors modulo 25, so $`M`$ annihilates the ideal $`(z^{25}-1)=(z-1)^{25}`$. Thus degree nine suffices. Expanding $`u^n`$ into powers of $`z`$ gives
```math
M(F)=3[u^2]F+3[u^4]F+2[u^6]F+[u^8]F .
```
For §8 also use $`M_2(z^x)=\binom{-\mathcal L(x)}2`$. Its finite differences through degree 24 are $`0,0,3,1,3,0,1,0,3,0,0,1,2`$ followed by zeros. Thus
```math
M_2(F)=2[u^2]F+4[u^4]F+[u^6]F+3[u^{12}]F .
```
Consequently the precision used above suffices for both moments. A common change of degree five as above multiplies the resulting inverse-label series through degree two in $`t`$ by $`(1+t)^{-A}`$. Indeed for $`A\in\mathbb F_5`$ this is the effect of multiplying the measure argument by $`1+5A`$, and both sides are polynomial in $`A`$ of degree at most two. The same argument works with the ideal weights retained. Thus the first nonzero coefficient through degree two is unaffected.

The certificate computes the following three sums over the 70 disks.
```math
\sum_i F_i(1)=0,\qquad \sum_i i F_i(1)=4,\qquad \sum_i M(F_i)=2 .
```
Here the notation $`F_i(1)`$ uses $`z=1`$, or $`u=0`$. The first two sums also follow from the original certificate. Because the measure has the inverse label in §3 and the ideal label contributes $`i\bmod5`$, the first coefficient of the conductor 11 single series is $`4-2=2\bmod5`$. The factor for tracing away 11 at the center is $`a_{11}-2=-4\equiv1\bmod5`$. The constant of the conductor-one series vanishes integrally by (3), since $`W(0)=0`$ and all trace factors are units. Hence its first coefficient is a unit. With the indicated orientation and generator this yields
```math
b^0_{w,s=1}\sim t,\qquad
            L_{w,s=1}\sim B_{w,s=1}\sim t^2 .                     \tag{5}
```
For the strict minimal matrix at conductor one the entry itself is $`t`$ times an integral unit by (1) and (5), also over $`\mathbb Z_5[[t]]`$. Reversing the place over 5 conjugates the tower and preserves the orders.

## 6. Consequences in the finite layers

Let $`K_n/K`$ be the subextension of $`\Gamma`$ of degree $`d=5^n`$, including $`K_0=K`$. Under the inputs of this note we obtain
```math
\operatorname{rank}E(K_n)=5^n+2,\qquad
                          \mathrm{Ш}(E/K_n)[5^\infty]=0 .               \tag{6}
```

For the upper bound specialize the conductor-one strict/full complex to the regular representation
```math
\mathbb F_5[\operatorname{Gal}(K_n/K)]
                         \simeq\mathbb F_5[t]/(t^d).
```
Its differential is $`t`$ times an invertible matrix of size two, by (5). Its degree-one cohomology has dimension two. Shapiro for the marked local maps identifies this with the strict/full space over $`K_n`$. At either 5-adic prime there is no local 5-torsion over $`K_n`$, since a nonzero space of invariants over a Galois extension of 5-power degree would have nonzero invariants at the base. In particular the strict complex adds no degree-zero local invariants to the degree-one kernel. The Kummer space at the places over $`w`$ has total dimension $`d`$, by the local formal group and the sum of local degrees. The kernel of localization there on the usual 5-Selmer group lies in the strict/full space. It follows that $`\dim_{\mathbb F_5}\operatorname{Sel}_5(E/K_n)\le d+2`$.

For the lower bound take any nontrivial character of $`\operatorname{Gal}(K_n/K)`$, of order $`5^a`$. Its local conductor is $`5^{a+1}`$ because $`\eta`$ identifies the principal units with $`\Gamma`$. In the good-reduction conductor-one case the primitive formula in §3 already applies at $`j=a+1\ge2`$. In fact $`V`$ raises the root parameter to the fifth power, so both discarded terms are constant on fibers of the reduction from level $`j`$ to $`j-1`$. No extra 5-level is present in the modular parametrization. The nonzero Gauss sum and $`b^0_{w,s=1}\sim t`$ therefore give a nonzero logarithmic sum in this character. The corresponding projection of the orbit point traced to $`K_a`$ is nonzero in $`E(K_a)\otimes\overline{\mathbb Q}_5`$. Indeed the weighted logarithmic sum factors through that trace and annihilates torsion. Thus all $`d-1`$ nontrivial characters occur in the point space over $`K_n`$. The invariant part already has dimension three. This attains the upper bound. The Kummer sequence proves (6).

For the fixed field $`F_n=K_n^{\langle c\rangle}`$ of complex conjugation, the nontrivial character spaces pair off under inversion. Each pair contributes one invariant dimension. The base contributes two. Hence
```math
\operatorname{rank}E(F_n)=\frac{5^n+3}{2},\qquad
                        \mathrm{Ш}(E/F_n)[5^\infty]=0 ,
```
the vanishing following by restriction and corestriction. The complementary quadratic twist over $`F_n`$ has rank $`(5^n+1)/2`$ and the same vanishing.

## 7. Keeping a fixed finite tame extension

The comparison also permits a fixed finite tuple of the admissible split tame characters, including the original order-five character at 11. Let $`B`$ be their joint 5-group and $`S=\mathbb Z_5[B]`$. Assume surjective inertia on each separate coordinate, residual acyclicity at each moving pair, and triviality at both places over 5. The extension for $`B`$ is disjoint from the genuine tower by inertia. The analytic series now means the single series with the full $`B`$-weights retained at this tame conductor, after removing all *fresh* tame variables. Over this fixed group ring the conclusion is
```math
b^0_{w,B}\sim\ell_B,\qquad
                 L_{w,B}\sim B_{w,B}\sim\ell_B^2 ,                 \tag{7}
```
allowing the unramified coefficient extension. Here $`\ell_B`$ is the entry of the minimal strict/full matrix over $`S[[t]]`$.

We give the modifications of the proof, since $`S`$ has zero divisors. It is a complete local ring with residue field $`\mathbb F_5`$, finite free over $`\mathbb Z_5`$. It embeds in the product of the integer rings for its characteristic-zero characters by Fourier evaluation. It is therefore reduced. Use the full $`B`$-group ring in every stage, with its fixed inertia orders. Add the same fresh deep controls as before, retaining independence in the two fresh mixed directions on the residual $`B=1`$ slice. The marked limits use finite scalar rings at every fixed precision, and there are only finitely many further places. In the argument on $`t=0`$ the weighted point column now exists over $`S[[\mathbf u]]`$ directly by Shapiro. The increasing depth requirement applies only to the new power-series variables.

In the Kummer matrix the entries $`x,y`$ are still coordinates over $`S`$, by the unit Jacobian in the two fresh variables at the residue point. Their constants are in the maximal ideal of $`S`$, which is sufficient by completeness. Thus $`xZ_2=yZ_1`$ gives $`Z_1=xg`$ by reduction modulo $`x`$ and cancellation of the regular variable $`y`$. Cancelling $`x`$ yields $`Z=gW`$. Augmenting $`S`$ removes the fixed tuple. Its trace factors are units and the specialized point and Pfaffian columns transform as in the finite unit comparison. The specialized $`W`$ is nonzero by independence of the fresh directions, so the specialized $`g`$ is a unit. This makes $`g`$ a unit before augmentation as well.

The strict determinant calculation now gives $`\ell_0^2\sim(\lambda W)^2`$ over $`S[[\mathbf u]]`$, with $`\ell_0=\ell|_{t=0}`$. The element $`\lambda W`$ is again a power-series coordinate, so its quotient ring is reduced. Hence $`\lambda W`$ divides $`\ell_0`$, and cancellation makes their quotient a unit. In particular $`S[[t,\mathbf u]]/(\ell)\simeq S[[t,\mathbf v]]`$. For each characteristic-zero character of $`B`$, take its integer coefficient ring and repeat §2 on that component. The independent coordinates $`x,y`$ persist, so the argument at $`t=0`$ still applies and supplies the required class on that component. There are only finitely many choices, so §4 proves vanishing of the single series modulo $`\ell`$ after every such evaluation. Fourier injectivity on the free coefficient ring of the quotient gives the integral vanishing before evaluation. The same reasoning works with the unramified measure coefficients. Cancellation on $`t=0`$ takes place at a regular coordinate. This proves the unit relation on the enlarged tuple. The fresh trace factors are units, so their removal proves (7).

Here is a consequence for the field cut out by $`\Gamma\times B`$. Take any cyclic quotient of order $`d=5^n>1`$, and send the chosen generator of this quotient to $`1+v`$. Suppose the coefficient of $`v`$ in the image of $`b^0_{w,B}`$ in $`\overline{\mathbb F}_5[v]/(v^d)`$ is nonzero. The same holds for $`\ell_B`$ by (7) and the zero augmentation at the center. Then the rank over the quotient field is $`d+2`$ and the 5-primary Sha is zero. The upper bound in §6 applies verbatim. For the lower bound every nontrivial character of the quotient gives a nonzero value of the single series. Indeed at $`v=\zeta-1`$ for a root of unity of order dividing $`d`$ and greater than one, its linear term has strictly smaller valuation than all higher terms, and its constant term is zero. For nontrivial genuine component the primitive character calculation of §6 applies with the fixed $`B`$-weights. For trivial genuine component the formula (3) applies with those weights. In either case one obtains a nonzero logarithmic projection of a point traced to the quotient field, as in §6.

For instance take $`B`$ of order five from the conductor 11 witness, with its generator the image of $`\mathfrak a`$. Send $`[\eta(6)]`$ and this generator to the powers $`a,b`$ of the chosen cyclic generator. The linear coefficient modulo 5 is
```math
2a+4b .
```
The first term is §5. The second is the original tame moment. For $`n\ge2`$ every surjection has $`5\nmid a`$ and $`5\mid b`$, so the criterion applies to every cyclic quotient of that order. For $`n=1`$ it gives five of the six degree-five subfields, including the purely tame one. The remaining line $`a+2b=0\bmod5`$ requires the quadratic calculation below.

## 8. The exceptional degree-five extension

Let $`L/K`$ be the quotient for $`(a,b)=(1,2)`$, and let $`\sigma`$ denote the corresponding generator of $`G=\operatorname{Gal}(L/K)`$. Write $`v=\sigma-1`$. With the same inputs we obtain
```math
\operatorname{rank}E(L)=7,\qquad
                \mathrm{Ш}(E/L)[5^\infty]\simeq(\mathbb Z/5)^2 .        \tag{8}
```
Here is the argument for both the lower and upper bounds, including the place where the vanishing of a first derivative changes the answer.

The ideal $`\mathfrak a^i`$ now has exponent $`3i`$ modulo five. Expanding the product of that weight and the inverse measure weight through degree two gives, by the certificate in §5,
```math
\begin{aligned}
       3\sum_i iF_i(1)-\sum_i M(F_i)&=0,\\
       \sum_i\left(\binom{3i}{2}F_i(1)-3iM(F_i)+M_2(F_i)\right)&=1 .
 \end{aligned}
```
Thus the specialized single series has order two in $`\overline{\mathbb F}_5[v]/(v^5)`$, and so does the strict matrix entry $`\ell_L`$ by (7). At every primitive fifth root $`\zeta`$, both values have valuation two in the uniformizer $`\zeta-1`$. Indeed the constant is zero, the linear coefficient is divisible by 5, and coefficients in degrees at least three contribute only higher valuation. As in §6, interpolation gives a nonzero localized point in every nontrivial character. In particular $`E(L)`$ has rank at least seven, and the localization of $`E(L)\otimes\mathbb Q_5`$ at the single place above $`w`$ has rank five. For the latter assertion each character occurs once in the local logarithm space by the normal basis theorem, and the invariant character is covered by $`P`$. At each of $`w,\bar w`$ the extension is totally ramified of degree five because the genuine component is nontrivial and the tame one trivial there.

Let $`\Lambda=\mathbb Z_5[G]`$. On specializing the strict/full model to $`\Lambda`$, the two entries are $`\ell_L`$ and $`-\ell_L`$. Degree-two cohomology is $`(\Lambda/(\ell_L))^2`$. Evaluation at $`\zeta`$ identifies the augmentation ideal $`v\Lambda`$ with $`(\zeta-1)\mathbb Z_5[\zeta]`$. Its kernel there is zero since the kernel on all of $`\Lambda`$ is generated by $`\sum_{g\in G}g`$, which has nonzero augmentation. As $`(\ell_L)`$ maps onto $`(\zeta-1)^2\mathbb Z_5[\zeta]`$, degree-two cohomology as a $`\mathbb Z_5`$-module is
```math
\mathbb Z_5^2\oplus(\mathbb Z/5)^2 .
```
By Poitou–Tate duality and conjugate transport its Pontryagin dual is the strict/full group for $`E[5^\infty]`$ over $`L`$. There are no missing local terms at non-5 support, by acyclicity. This group has corank two and finite quotient of order 25 by its maximal divisible subgroup.

The map from $`E(L)\otimes\mathbb Q_5/\mathbb Z_5`$ to the local point space with these coefficients at the place above $`w`$ is onto, by the full rational localization rank. The divisible part of the kernel has corank $`\operatorname{rank}E(L)-5`$, and embeds in the strict/full group. This proves the rank upper bound seven. At equality, this divisible part is the entire maximal divisible subgroup of the strict/full group, since divisible subgroups split and the coranks agree. Every Sha class lifts to the usual Selmer group and can be made strict at $`w`$ by subtracting a global point class. The resulting strict/finite subgroup maps onto $`\mathrm{Ш}(E/L)[5^\infty]`$, killing the whole divisible subgroup just identified. Hence the latter Sha group is a subquotient of $`(\mathbb Z/5)^2`$.

To prove nonvanishing, first consider the residual strict/full space over $`K`$. It is the kernel of $`\lambda(0)`$ in the residual both-Kummer space, by the primitive row and the dual column of §1. Every member also localizes to zero at $`\bar w`$. Indeed the minus generator is represented by the point
```math
R=\left(-303/49,60\sqrt{-151}/343\right).
```
It is primitive modulo five since at the prime over 43 with $`\sqrt{-151}\equiv8`$, the residue group has order 40 and $`[8]R=(28,4)`$. Its reduction at 5 is $`(3,0)`$, so $`[2]R`$ belongs to the formal group and $`\log_\omega R`$ is divisible by 5. This gives zero residual localization since the logarithm generates the whole local Kummer row. The plus summand has the same localization at both places.

Over $`L`$ the mod-five strict/full group is a module
```math
U\simeq\left(v^3\mathbb F_5[v]/(v^5)\right)^2
```
by the order-two calculation. Its localization at $`\bar w`$ is invariant under $`G`$. In fact the localization matrix to the full local complex reduces to zero at $`v=0`$ by the preceding paragraph. The local complex has only a free degree-one term by §1. Thus localization sends $`U`$ into $`v^4`$ times that term, which is annihilated by $`v`$.

All these invariant local classes are Kummer. By inflation–restriction they come from $`H^1(\mathbb Q_5,E[5])`$, since there is no local 5-torsion over the extension. The local norm on points modulo five is zero. Indeed reduction identifies $`E(\mathbb Q_5)/5`$ with $`E(\mathbb F_5)/5`$, both of dimension one, and on reduction the norm of a point is five times its reduction by total ramification. Restriction and norm are adjoint under the local pairing. Thus the invariant classes annihilate the entire local Kummer space and belong to it by self-orthogonality. We have proved $`U\subset\operatorname{Sel}_5(E/L)`$ as $`G`$-modules.

If the 5-primary Sha group were zero, this Selmer group would be $`M/5M`$ for $`M=E(L)\otimes\mathbb Z_5`$. There is no 5-torsion at the 5-adic places. The invariant rank of $`M`$ is three and its total rank is seven. Hence $`vM`$ is a rank-one lattice over $`\mathbb Z_5[\zeta]`$. Indeed it is killed by the group norm, and its rationalization is one copy of the degree-four cyclotomic representation. This lattice is free over the DVR, so $`v(M/5M)`$, a quotient of $`vM/5vM`$, is cyclic over $`\mathbb F_5[v]/(v^5)`$. Its $`G`$-invariants have dimension at most one. But $`vU`$ has dimension two and consists of invariants. This contradiction proves nonvanishing. The perfect alternating Cassels–Tate pairing on the finite primary group then gives (8).

In particular every finite intermediate field $`D/K`$ of the tower with group $`\Gamma\times B`$, for this order-five $`B`$, has
```math
\operatorname{rank}E(D)=[D:K]+2 .
```
Indeed each nontrivial character factors through its own cyclic quotient, where it occurs exactly once by §§7–8. The proof for noncyclic intermediate fields requires the local calculation below.

## 9. The noncyclic layers

Retain the order-five $`B`$ from conductor 11. Write $`D_n/K`$ for the extension with group $`\Gamma_n\times B`$, where $`\Gamma_n=\Gamma/\Gamma^{5^n}`$ and $`n\ge1`$. Then
```math
\mathrm{Ш}(E/D_n)[5^\infty]\simeq(\mathbb Z/5)^2 .   \tag{9}
```
We compute the index of localization of global points, which occurs twice in passing from the strict complex to Sha.

### Opposite strict complexes

Let $`\beta_0`$ generate $`B`$ as in §7. Put $`S=\mathbb Z_5[B]`$, $`\Lambda=S[[t]]`$, $`\gamma=1+t`$ and $`\omega_n=\gamma^{5^n}-1`$. The strict alternating entry $`\ell`$ over $`\Lambda`$ has unit derivative in $`t`$ by §§5 and 7. Thus $`\ell\sim\gamma-h(\beta_0)`$, where $`h\in S^\times`$ and $`h(1)=1`$, by the inverse function theorem over $`S`$ and the vanishing at the center. For a primitive fifth root $`\zeta`$ put $`\pi=\zeta-1`$, $`\mathcal O=\mathbb Z_5[\zeta]`$ and $`a=h(\zeta)`$. The exceptional quotient sends $`\gamma`$ to the cube of the image of $`\beta_0`$. Thus §8 gives
```math
a=\zeta^3+c_0\pi^2,\qquad c_0\in\mathcal O^\times .
```
It follows that $`v_\pi(a-1)=1`$ and $`v_\pi(a^{5^n}-1)=4n+2`$. Indeed $`a/\zeta^3`$ differs from one to order two and each fifth power adds four.

Conjugation carries strictness at $`w`$ to strictness at $`\bar w`$ and inverts both group variables. The opposite determinant is therefore associated to $`(\gamma^{-1}-h(\beta_0^{-1}))^2`$. At $`(\gamma,\beta_0)=(a,\zeta)`$ its valuation is exactly four, because
```math
a^{-1}-h(\zeta^{-1})\equiv-2c_0\pi^2\pmod{\pi^3}.
```

Use $`J_*=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)`$. Adjoining the local degree-one term at $`w`$ to $`C_w`$ gives the global complex with both places full and differential $`(\ell J_*,\,P_*)`$. Write its localization at $`\bar w`$ as $`(D,M)`$, so $`D`$ is the localization of the strict basis. All blocks have size two. By Poitou–Tate adjunction the boundary $`P_*`$ modulo $`\ell`$ is $`D^{\mathsf t}`$ up to invertible factors, using the local cup between conjugate places and the strict pairing of §1. The homotopy ambiguity is a multiple of the strict differential. The opposite strict complex is the fiber of this localization, with differential
```math
\begin{pmatrix}\ell J_*&P_*\\D&M\end{pmatrix}.
```
At $`(a,\zeta)`$ its determinant therefore has valuation $`2v_\pi(\det D)`$, so $`v_\pi(\det D)=2`$. The entries of $`D`$ all vanish residually by §8. Hence at this evaluation both $`D`$ and $`P_*`$ are $`\pi`$ times invertible matrices over $`\mathcal O`$.

### The compact local Kummer lattice

Work locally over $`\mathbb Z_5[[t]]`$ at $`w`$. The tame group acts trivially there, so restoring its group ring just extends scalars. As in §2 let $`d(t)`$ be the single boundary column of the minimal local complex of $`T^-(\chi)`$, and let $`Q(t)`$ represent projection from the rank-two full local module to the degree-one term of that complex. The row
```math
r(t)Y=\det(d(t),Q(t)Y)
```
cuts out the Kummer line rationally at every finite character by (2). We claim it becomes $`(t,25)`$ by a basis change.

At the origin the unit root $`\alpha_5`$ of the Frobenius polynomial has $`v_5(\alpha_5-1)=1`$. Thus $`H^1(T^-)`$ has torsion of order five, given by $`H^0(T^-\otimes\mathbb Q_5/\mathbb Z_5)`$, so $`d(0)`$ is five times a primitive vector. Modulo five the vector $`d(0)/5`$ is a nonzero unramified class, while $`d'(0)`$ is ramified. Indeed apply the connecting homomorphism to the constant residual section $`1`$, first lifting modulo 25 with $`t=0`$ and then over $`\mathbb F_5[t]/(t^2)`$. The first cocycle is unramified with Frobenius value $`(\alpha_5-1)/5`$. The second is the signed additive logarithm of the genuine character modulo five, surjective on inertia. Naturality gives the same two classes on minimal models.

Choose the first vector over $`\mathbb Z_5[[t]]`$ lifting the Kummer class of $`P`$ at the origin. It projects there to a generator of the torsion of $`H^1(T^-)`$. The projection is torsion by (2), and its reduction is the nonzero unramified Kummer class of the reduction of $`P`$. This follows from the connected–étale sequence and the isomorphism of the point quotients modulo five under reduction. The first entry of $`r(t)`$ therefore has zero constant term and unit derivative. The image on the free part of $`H^1(T^-)`$ has index five. Indeed the cokernel is $`H^2(T^+)`$, dual to $`H^0(T^-\otimes\mathbb Q_5/\mathbb Z_5)`$, since $`H^2(T)=0`$, and the image contains all torsion. The factor of five in $`d(0)`$ contributes one more power. Hence the second entry at the origin has valuation two. Elementary column operations give the claimed row.

In $`\Lambda_n=\Lambda/(\omega_n)`$ write $`N_n=\omega_n/t`$. The compact Kummer lattice at the places over $`w`$ is
```math
\ker(t,25)=
               \Lambda_n(-25,t)^{\mathsf t}+\Lambda_n(N_n,0)^{\mathsf t}.
                                                                  \tag{10}
```
It is the kernel rationally by the finite-character criterion and Shapiro. Both lattices are saturated over $`\mathbb Z_5`$, since the local Kummer quotient is a torsion-free Tate module. For the generators, $`tx+25y=0`$ gives $`y\in t\Lambda_n`$ by augmentation in $`\Gamma_n`$. Writing $`y=ty'`$ gives $`x+25y'\in N_n\Lambda_n`$. The basis change only alters $`P_*`$ by an invertible factor.

### The two indices

The compact strict degree-two group over $`D_n`$ is two copies of
```math
\Lambda_n/(\ell)\simeq S/(h^{5^n}-1).
```
In each copy the torsion identifies under evaluation at $`\zeta`$ with $`\pi\mathcal O/\pi^{4n+2}\mathcal O`$, as in §8. Total torsion has order $`5^{8n+2}`$. The boundary image of (10) is torsion. Its augmentation vanishes because at the trivial character global points cover the Kummer line rationally. In the displayed torsion coordinates, the first vector of (10) has valuation one before applying $`P_*`$, while $`N_n`$ has valuation $`4n+1`$. Application of $`P_*`$ increases each valuation by one. The first vector then generates an image of order $`5^{4n}`$, since $`S\to\mathcal O`$ is onto, and the second maps to zero.

This image measures the index of compact point localization. Indeed the preimage of the local Kummer module in the full global degree-one group has rational dimension at most $`2+[D_n:K]`$, because its kernel is the compact strict/full group of rank two. It contains the global points of that rank by §8. All its classes therefore satisfy the Kummer conditions at $`\bar w`$ rationally and hence integrally by saturation. The 5-primary Sha group is finite by the lifting argument of §8. Global points cover the $`w`$-local Kummer space rationally by the character calculation, with kernel of rank two, and the discrete strict/full group has corank two. Thus the compact both-Kummer group is just the compact point group. Exactness identifies the boundary image with the cokernel of compact point localization.

On the discrete side the same boundary image is dual to the image of the strict/full group in the singular quotient at $`\bar w`$, by local orthogonality and adjunction. Cutting down to strict/finite divides the finite quotient order by $`5^{4n}`$. This quotient is taken modulo the corank-two divisible subgroup. Passing from strict/finite to Sha divides by $`5^{4n}`$ once more. Indeed the kernel is the kernel of point localization after tensoring with $`\mathbb Q_5/\mathbb Z_5`$. Its divisible part has corank two, and its quotient by that part has order the compact point index, by Smith normal form. Hence
```math
\#\mathrm{Ш}(E/D_n)[5^\infty]=5^{8n+2-4n-4n}=25 .
```
The alternating pairing proves (9).

Every finite noncyclic quotient of $`\Gamma\times B`$ is of this form. A subgroup defining such a quotient must intersect $`B`$ trivially and is then the graph of a map from an open subgroup of $`\Gamma`$ to $`B`$. A nonzero map would make the quotient cyclic. Thus (8) and (9) cover exactly the finite fields in this tower that contain the exceptional degree-five field.

## 10. Conjugation and descent to the fixed fields

Let $`D`$ be any finite intermediate extension of $`K`$ in this tower and $`F=D^{\langle c\rangle}`$. The nonzero 5-primary group always belongs to the minus sign. In particular, writing $`d=[D:K]`$, the conditional formulas are
```math
\begin{aligned}
  \operatorname{rank}E(F)&=(d+3)/2,&
                     \mathrm{Ш}(E/F)[5^\infty]&=0,\\
  \operatorname{rank}E^{(-151)}(F)&=(d+1)/2,&
      \mathrm{Ш}(E^{(-151)}/F)[5^\infty]&\simeq\mathrm{Ш}(E/D)[5^\infty].
 \end{aligned}
```
The ranks follow from the character count and inversion as in §6. Restriction and corestriction identify the primary groups with the corresponding signs, since $`D=F(\sqrt{-151})`$ and 2 is invertible at 5. It remains to determine the sign in (8) and (9).

First take $`D=L`$ and write $`\mathcal S=\operatorname{Sel}_5(E/L)`$, $`V=E(L)/5E(L)`$. Use $`\sigma,v,G,U`$ from §8. On the two-dimensional $`\mathrm{Ш}(E/L)[5]`$ the involution $`c`$ acts by a single sign $`\epsilon`$. Indeed it preserves the nondegenerate alternating Cassels–Tate pairing, so each orthogonal sign summand has even dimension.

The subspace $`vU`$ is precisely the restriction of the residual strict/full space over $`K`$. In the two-term model this is multiplication by $`v^4=\sum_{g\in G}g`$ on the residual basis, the restriction map under Shapiro. By §8 its two dimensions have opposite signs, and both come from global points over $`K`$. Take a nonzero $`x\in vU`$ of sign $`\epsilon`$, and $`y\in U`$ with $`vy=x`$. Since $`v^2y=0`$ and $`c\sigma c=\sigma^{-1}`$, we have $`vcy=-cx`$. Therefore
```math
y'=(y-\epsilon cy)/2\in V,\qquad vy'=x .
```
Here membership in $`V`$ follows by the opposite sign of $`y'`$ to Sha. No stability of the strict condition under $`c`$ is used.

Lift $`x`$ to $`X\in E(K)\otimes\mathbb Z_5`$ and $`y'`$ to $`Y\in E(L)\otimes\mathbb Z_5`$. Then $`X=vY+5Z`$ for some $`Z`$ in the latter module. Applying the norm gives $`5X=5N_G Z`$, whence $`X=N_G Z`$ by torsion-freeness. Thus $`v^4V\ne0`$, so $`\dim vV\ge4`$. The rational rank of $`v(E(L)\otimes\mathbb Z_5)`$ is four, hence equality holds. It follows that $`\dim V^G=7-4=3`$. This invariant space is precisely the restriction of $`E(K)/5E(K)`$, by restriction injectivity in degree one and the base rank.

Now relax both local conditions at 5 over $`K`$ in residual cohomology. The resulting space has dimension four. In fact it is obtained from the strict/full complex by adding the two-dimensional $`w`$-term with zero connecting map, by the vanishing of residual localization at $`\bar w`$ and adjunction as in §9. Modulo the three-dimensional Selmer space its remaining line is anti-invariant. To see this, localize to the two singular quotients. The image must annihilate the diagonal Kummer line from $`P`$ by reciprocity. The two local pairings are carried to one another by $`c`$, so the annihilator is the anti-diagonal line. All four dimensions restrict injectively to $`\mathcal S^G`$. At 5 this uses the local norm argument of §8, and away from 5 the added primes have acyclic complexes. Thus the anti-invariant line maps nontrivially to $`\mathcal S/V`$. This proves $`\epsilon=-1`$.

Finally take $`D=D_n`$. We show that restriction from $`L`$ to $`D_n`$ is nonzero on 5-primary Sha. Under the compact models the corestriction map on strict degree-two groups is induced by the quotient of the regular group rings, by Shapiro and base change. This map is onto on torsion. In each copy, the augmentation ideal represents the torsion subgroup as in §§8–9, and the quotient sends the larger augmentation ideal onto the smaller one. Dually, restriction on the discrete strict/full groups modulo their divisible subgroups is injective, by the compatible conjugate pairing.

Over $`L`$ the finite quotient of the discrete strict/full group is already exhausted by the strict/finite subgroup, and maps isomorphically to Sha, since both groups have order 25 by §8. Thus after restriction to $`D_n`$ it yields a two-dimensional subspace of the finite strict/finite quotient. The group $`B`$ fixes this subspace. Indeed $`G`$ acts trivially on $`\mathrm{Ш}(E/L)[5]`$, since $`c`$ acts by a scalar and inverts the odd-order action of $`G`$.

In contrast, the kernel of the map from this finite strict/finite quotient over $`D_n`$ to Sha has only one dimension of $`B`$-invariants. As a $`B`$-module this kernel is the compact point localization cokernel. This follows equivariantly by factoring the point map through its image, then tensoring with $`\mathbb Q_5/\mathbb Z_5`$. The free kernel contributes the divisible part, and the torsion cokernel contributes its canonical Tor term. By the calculation following (10) that cokernel is cyclic over $`\mathcal O`$ of length $`4n`$, with $`\beta_0`$ acting by $`\zeta`$ or its inverse. Its invariants are therefore killed by $`\pi`$ and have dimension one. Some class from $`L`$ survives in Sha over $`D_n`$. Restriction commutes with $`c`$, so (9) and the alternating pairing give the minus sign on the entire group.

## Scope

All conclusions depend on the finite witness and its arithmetic inputs, including the controlled cup tests, conjugate self-duality and compatible specialization. The use of ordinary CM theory, the marked cochain lemma and the standard duality results is explicit above. The two finite certificates check the stated polynomial and field computations. They do not verify those theoretical inputs, the identification of the disk coordinates, or the comparison of the Selmer complexes. The argument uses the ordinary rank-one quotient and the smooth tame divisor particular to these data. It does not establish a general higher-rank comparison or give the complex value $`L''(E,1)`$.
