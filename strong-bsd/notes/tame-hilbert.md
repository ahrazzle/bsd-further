# Two CM extensions and a common Hilbert period

Here is a proposed way to supply the two lower bounds left in [`tame-norm-example.md`](tame-norm-example.md). Fix $`\ell=449`$ or $`6317`$. The goal is
```math
\ell_{\mathbb Z_\ell}\mathrm{Ш}(E^{(4937)}/\mathbb Q(\zeta_{19})^+)
                                      [\ell^\infty]\ge2.                 \tag{1}
```

**Scope.** This is a conditional argument. Besides the inputs of the example, use solvable base change, ordinary Hida theory and the main-conjecture divisibility of [X. Wan, Theorem 101](https://doi.org/10.1017/fms.2015.16). Section 3 isolates the precise relative interpolation statement (H) used at a boundary specialization. Its justification from Wan's Proposition 84 and the weight-one extension of Hida's formula deserves separate review. We give the argument with (H) explicit so one can assess the conclusion without assuming an integral period comparison between base change and the original rational form.

## 1. Choice of fields

Use the notation
```math
\begin{aligned}
   F&=\mathbb Q(\zeta_{19})^+,\qquad T=3909=3\cdot1303,\qquad
                  H=F(\sqrt T),\\
   B&=E^{(-3)},\qquad E:y^2=x(x-10)(x-17),\\
   K&=H(\sqrt{-3\cdot4937}),\qquad
   K'=H(\sqrt{-59}).
 \end{aligned}
```
The totally real field $`H`$ has degree 18. Both $`K,K'`$ are CM, abelian over $`\mathbb Q`$, with group over $`F`$ elementary abelian of order four. Over $`H`$ we also have $`B\simeq E^{(-1303)}`$. In particular the only bad primes of $`B/H`$ are those over $`2,5,7,17`$. For either $`J=K,K'`$, Artin factorization gives
```math
L(B/J,s)=\prod_{d\in S_J} L(E^{(d)}/F,s),
```
where
```math
\begin{aligned}
   S_K &=\{-3,-1303,4937,19298733\},\\
   S_{K'} &=\{-3,-1303,177,76877\}.
 \end{aligned}
```
The two negative twists are common. The change from $`K'`$ to $`K`$ replaces two positive twists by two others.

Take $`\Sigma`$ in $`H`$ over the rational primes
```math
2,3,5,7,17,19,59,1303,4937,\ell .
```
Away from $`\ell`$ we remove these Euler factors. The residue degrees in $`H`$ for the nine fixed rational primes, in the displayed order, are
```math
18,9,9,6,9,2,9,3,18.
```
Every place in this list and over $`\ell`$ splits in **both** CM extensions, except that the places above 4937 ramify in $`K/H`$ and those above 59 ramify in $`K'/H`$. To check this, use orders modulo 19 up to sign for the degree in $`F`$, with degree one at 19. Double the residue degree for the primes inert in the quadratic factor of $`H`$. At 3 use the radicand $`-1303\cdot4937`$ for $`K`$. The remaining checks are quadratic characters over the residue fields, using the unramified quadratic character at 2. Thus both extensions satisfy Wan's condition (4), including splitting at every place ramified in $`H/\mathbb Q`$. Both have finite ramification.

For a place over $`\ell`$ the degree $`f_\ell`$ and rational trace $`a_\ell(B)`$ are
```math
(6,-10) \text{ at }449,\qquad (18,-18)\text{ at }6317.
```
In particular $`B`$ is ordinary at these places and $`a_\ell(B)^{f_\ell}\ne1\bmod\ell`$. At every fixed prime $`q`$ above, with degree $`f`$, the code checks $`q^f\not\equiv\pm1\bmod\ell`$ and that the inverse Euler factor at $`s=1`$ is an $`\ell`$-unit. At good places this last test is
```math
q^f+1-b_f\ne0\bmod\ell,\qquad
        b_0=2,\quad b_1=a_q,\quad b_{i+2}=a_q b_{i+1}-q b_i ,
```
using $`E^{(-1303)}`$ at 3 and $`B`$ elsewhere. At the multiplicative places the test is $`q^f-a_q^f\ne0\bmod\ell`$. At 2 the inverse Euler factor is one. The residue degrees are unchanged in the two CM extensions and ramification occurs only at good primes. All geometric component orders are $`\ell`$-units.

## 2. The ordinary family and the divisibility

Let $`f`$ be the Hilbert form of $`B/H`$, obtained by cyclic base change and ordinary stabilization. It is cuspidal by the large image. It has parallel weight two and trivial character. For a parallel Hida family through it take a local normal coefficient domain $`\mathbb I`$ finite over the parallel weight ring. Use the same branch and ordinary roots for both fields. The tame level is minimal. The following checks explain the use of Wan's Theorems 8, 82(ii) and 101.

* On each of the abelian fields, even after adjoining $`\mu_\ell`$, the residual image contains $`\mathrm{SL}_2(\mathbb F_\ell)`$ by the commutator argument of [`tame-triples.md`](tame-triples.md) §9. In particular the residual irreducibility hypotheses hold. The ordinary characters are distinct on inertia at $`\ell`$.
* At $`5,7,17`$ the geometric multiplicative order two is prime to $`\ell`$, so the residual inertia still has nontrivial monodromy. At 2 the potentially good inertia image has order dividing 24, so reduction preserves its ramification and conductor. Thus $`f`$ provides a minimal modular lift, ordinary of weight two at $`\ell`$. The Ihara condition for odd degree in Theorem 8 does not enter. The residue-size exclusion there holds at 2, and the other inertia restrictions away from $`\ell`$ are reducible.
* All primes dividing the tame level split in both extensions. Hence $`M^-=1`$, with zero prime factors, of the parity required for degree 18. The ramification condition at primes dividing $`M^-`$ is empty. The prime $`\ell`$ is unramified in $`H`$, and every place over it splits over $`H`$ in both CM fields. Theorem 101 is the relevant divisibility. The characteristic-zero infinitude statement in Theorem 102 has a different splitting hypothesis and would not give a bound on a finite group.

Write $`R_J=\mathbb I[[\Gamma_J]]`$ in Wan's notation, $`X_J^\Sigma`$ for the dual ordinary Selmer module of §2.5.2, and $`\mathcal L_J^\Sigma`$ for his integral imprimitive function, with trivial branch character. Let $`\phi_J`$ be specialization to $`f`$ and the trivial character of $`\Gamma_J`$, using a common coefficient DVR $`\mathcal O`$ at the two points. Write $`v_\ell(\ell)=1`$ also on $`\operatorname{Frac}\mathcal O`$. We use
```math
\operatorname{Fitt}_{R_K,0}(X_K^\Sigma)
       \ \subseteq\ \operatorname{char}_{R_K}(X_K^\Sigma)
       \ \subseteq\ (\mathcal L_K^\Sigma),\qquad
               \mathcal L_{K'}^\Sigma\in R_{K'}.                       \tag{2}
```
The first inclusion follows by localization at height one over the normal domain, including the zero-ideal convention for positive rank. The second is Wan's divisibility. Only integrality will be needed for the other field.

## 3. The precise interpolation issue

Use a fixed embedding of the algebraic numbers at $`\ell`$. The quotient on the right below is algebraic by §4. The input needed, when both complex values are nonzero, is
```math
\phi_K(\mathcal L_K^\Sigma)=
        u\,\frac{L(B/K,1)}{L(B/K',1)}\,\phi_{K'}(\mathcal L_{K'}^\Sigma),
            \qquad u\in\mathcal O^\times,                           \tag{H}
```
It suffices for the multiplier $`u`$ to be integral. We use the identity without dividing by the integral value to allow a common factor from integral normalization even if it specializes to zero.

Here is the proposed reduction of (H) to the specialization used by Wan. It matters that the **Hilbert cusp form stays fixed**.

1. In Wan §7.2.1 the integral functional is obtained by multiplying the projector by a congruence generator in the Hecke algebra of the form. Thus the multiplier between the two functions of Theorem 82 is common, as one sees on the generic interpolation locus, hence as an identity of fractions. At the classical point the projector is regular in characteristic zero, by separation of the new eigensystem and the distinct ordinary root. Use the same generator and branch. The ordinary classical comparison uses the same Petersson pairing, stabilization factor and congruence module in both quotients. This avoids any assertion that the Hilbert canonical period is a unit times a power of an elliptic period.
2. The interpolation locus of Theorem 82 by itself omits the desired point. Wan Remark 83 and Proposition 84 pass to [Hida's Rankin function](https://www.numdam.org/item/AIF_1991__41_2_311_0/) on the parallel subfamily. The comparison of the nonintegral functions is up to a unit and the Euler factors at deleted primes. At weight two with trivial CM character it uses the weight-one theta specialization. The local factors over $`\ell`$ are common since both quadratic algebras are split there. The ordinary unit root $`\alpha_v`$ satisfies $`\alpha_v\not\equiv1`$ in the residue field, so factors $`1-\alpha_v^{-1}`$ do not vanish. The root numbers away from $`\ell`$, the different factors and the powers of the conductors at the variable ramified places are units. The Euler factors deleted at $`\Sigma`$ are units by §1.
3. More explicitly, in [Hida, §§5 and 10](https://www.numdam.org/article/AIF_1991__41_2_311_0.pdf) the first form has parallel weight two and the second has parallel weight one, with the difference $`j=1`$ at the meeting point of the two cases of (10.3). No positive order of differentiation is needed. The local degree-two data for the second form at the trivial CM character are $`1\oplus\epsilon_{J/H}`$. The Rankin value therefore factors as $`L(B/H,1)L(B/H,\epsilon_{J/H},1)`$, with the same archimedean and first-form periods for $`J=K,K'`$. The second form varies, but its Petersson norm does not occur in Hida's denominator. Its ordinary stabilization at the split places is the specialization with unit root one. In the unfolding, the cusp form in the first variable ensures convergence initially in a right half-plane and kills the constant Fourier coefficient of the second form. At the weight-one endpoint one has to use this Eisenstein specialization of the theta series. Hida's Corollary 6.2 allows the parallel weight-one Eisenstein calculation for $`H\ne\mathbb Q`$.

### Approach by classical pairs of weight difference one

We give details of a proposed way to check the extension at the point of interest. Work on Hida's full families before restricting to the subfamily in Wan's Proposition 84. Only the endpoint needs to be on the latter subfamily. Use $`P`$ for $`f`$, $`Q`$ for the trivial-character theta specialization of the second input over $`J=K,K'`$, and $`{\bf t}`$ for the vector of ones. In Hida's notation the endpoint has
```math
n(P)=0,\quad n(Q)=-{\bf t},\quad v(P)=v(Q)=0,\quad
                   m(P)=0,\quad m(Q)=-1 .
```
The difficulty is that $`Q`$ is outside the stated classical arithmetic range. Replace $`(P,Q)`$ by cuspidal pairs $`(P_i,Q_i)`$ with
```math
n(P_i)=d_i{\bf t},\qquad n(Q_i)=(d_i-1){\bf t},\qquad
 v(P_i)=v(Q_i)=0,\qquad d_i>0,\quad d_i\to0\text{ in }\mathbb Z_\ell .
```
Keep the finite characters fixed. Then $`m(P_i)-m(Q_i)=1`$ throughout, and (5.3a) of Hida is satisfied at equality. The character $`\theta`$ in (5.3b) is trivial. Use weights on the fixed components, with $`d_i`$ sufficiently divisible as follows.

**The approaching points.** On the first family use ordinary control near the minimal new eigensystem of $`f`$. In characteristic zero the localization of the ordinary Hecke fiber at this point has dimension one by multiplicity one, minimal tame level and the simple ordinary stabilization. Equivalently the ordinary system has no other copy in the classical ordinary space at these characters. In higher $`\ell`$-level old spaces the further degeneracy roots are zero. After extension of coefficients in characteristic zero, the corresponding finite local Hecke algebra is generated by its identity over the completed local weight ring by Nakayama. The branch dominates weight space, so the resulting quotient of this local weight ring has zero kernel. This gives the local weight parametrization of the separated factor. Thus the indicated weights sufficiently near the initial weight lift with $`P_i\to P`$.

For the CM family one can use a quadratic imaginary subfield $`k\subset J`$ split at $`\ell`$. For $`K`$ take the radicand $`-1303\cdot4937`$ at 449 and $`-3\cdot4937`$ at 6317. For $`K'`$ take $`-59`$ at either prime. Each choice gives $`J=Hk`$. Choose the ordinary CM type induced from $`k`$, choosing the split factors compatibly in the comparison. Let $`h_k`$ be the class number and $`w_k`$ the order of the roots of unity. The ideal character on $`k`$ taking $`\mathfrak a`$ to $`a^{w_k}`$ for $`\mathfrak a^{h_k}=(a)`$ is well-defined, multiplicative and has no finite conductor. Pull it back by $`N_{J/k}`$. On ideals extended from $`H`$ it is the absolute norm to the power $`h_kw_k`$. Its positive powers have parallel CM type $`(d_i,0)`$ with $`d_i`$ the corresponding multiple of $`h_kw_k`$. Kill the torsion part of the $`\ell`$-adic character and the finite weight components by a fixed multiple, then take $`\ell^i`$-th powers. Increase the fixed multiple for both choices simultaneously. These give cuspidal theta series of weight $`d_i+1`$, since the two infinity types differ, with the prescribed ordinary refinements and fixed finite character $`\epsilon=\epsilon_{J/H}`$. Their characters tend to the trivial character. This construction uses the ordinary CM family with coefficients given by its ideal sums, as in Wan Remark 83.

**The expression that has a limit.** Write $`N_f,N_g`$ for the prime-to-$`\ell`$ levels and $`L`$ for their intersection as ideals. Put $`h=[H:\mathbb Q]`$. Keep fixed the auxiliary weight-one series
```math
\mathcal A=(2i\pi)^{-h}\left(G_{{\bf t},0}
                      (\,\cdot\,,\epsilon,1;1/2)\mid 1_\ell\right)
```
in the notation of Hida (10.4a), where the last operation deletes the indices nonunit over $`\ell`$, including the constant. This is Hida's classical series of Corollary 6.2, applicable since $`H\ne\mathbb Q`$. In its algebraic expansion the coefficient at an integral index $`y\mathfrak r`$ with $`y_\ell`$ a unit is
```math
|\operatorname{disc}H|^{-1}\mathcal N(y)
                \sum_{\substack{\mathfrak a\mid y\mathfrak r\\
                                  (\mathfrak a,L\ell)=1}}
                            \epsilon(\mathfrak a),
```
in the normalization of (10.4a). The restriction on the divisor and the restriction on the index are different. In particular the displayed support conditions in (8.1a,b) of the printed paper, with the entire index prime to $`L\ell`$, differ from the expansion on page 385. Here we use the latter directly from (6.3), Corollary 6.2 and the twist as described on page 375. The argument only uses the classical realizations and does not require evaluating the measure of §8 at $`Q`$.

Let $`\lambda_{P_i}`$ extract the first coefficient of the projection onto $`f_{P_i}`$, normalized by $`\lambda_{P_i}(f_{P_i})=1`$. Let $`e`$ be the ordinary projector and $`T_{L/N_f}`$ the trace of §7. The classical expression for Hida's fraction is
```math
\mathcal D(P_i,Q_i)=
       \lambda_{P_i}\!\left(
          T_{L/N_f}\, e\big((g_{Q_i}\mid[L/N_g])\,\mathcal A\big)
                         \right).                                   \tag{P}
```
To see this start with the interpolation identity (5.3c) of Hida Theorem 5.1 on the classical pair. Use the classical Case I calculation (10.4a)–(10.4c) in reverse, ending at the first pairing on page 386. The differentiation order is zero. The Petersson quotient there is precisely the first-form projector by Lemma 9.3. In particular the constant in (5.3c) at $`d=d_i`$ is
```math
C(P_i,Q_i)=i^{-h}2^{-(2d+3)h}\pi^{-(d+2)h}(d!)^h
                 =(2i\pi)^{-h}(4\pi)^{-(d+1)h}(d!)^h .
```
The level powers on the left of (5.3c) are
$`\mathrm N(N_f\ell^\alpha)^{d/2}/\mathrm N(N_g\ell^\alpha)`$ in the multi-index convention for $`\alpha`$. They are included in the classical identity before taking the limit. Neither the complex values nor the gamma factors nor these level powers are separately passed to the limit.

**Continuity.** In the ordinary theta series the ideal sum for an index $`\mathfrak b`$ runs over ideals of relative norm $`\mathfrak b`$ avoiding the excluded prime over each $`v\mid\ell`$. The remaining character values are $`\ell`$-adic units. After the fixed multiple above they are uniformly in $`1+\mathfrak m`$ in a fixed finite local field. Raising to $`\ell^i`$ gives convergence to one uniformly over *all* retained ideals. Finite sums preserve this bound independently of their lengths. The standard constants of the approaching cusp forms are zero. Equivalently use the uniform expansion topology on the ordinary family in Hida §3.

The limiting positive coefficients at indices prime to $`\ell`$ count ideals of relative norm $`\mathfrak b`$, hence are $`\sum_{\mathfrak a\mid\mathfrak b}\epsilon(\mathfrak a)`$ by the two zeta factors. At powers of $`v\mid\ell`$ exactly one unremoved prime is allowed, giving coefficient one. This is the ordinary stabilization of the parallel weight-one Eisenstein series for $`(1,\epsilon)`$, normalized at the unit ideal. To check the constants on all standard components, let $`A_v`$ be translation by a uniformizer on the finite ray class group of standard constants (Hida, Theorem 1.1). In (2.2a), $`v(Q)=0`$ and $`q_v\langle v\rangle=\epsilon(v)=1`$, with $`q_v=\mathrm N v`$. The Hecke eigenvalue on the unstabilized series is two. Hence $`(A_v+A_v^{-1})a_0=2a_0`$. Finite order in characteristic zero gives $`A_va_0=a_0`$, so $`1-[\varpi_v]`$ kills these constants by §7.B. This reasoning never divides by a difference of roots at weight one.

Tame level change, multiplication by the fixed series (Hida (1.4)), ordinary projection and trace are continuous in the completed spaces of §§3 and 7. The output of the limit is of weight **two**. Formula (2.2b) transports the matching expansions through all powers of the ordinary operators, hence through the projector. On the classical side the projector exists on the finite-dimensional space at this level. On the completed cuspidal side Corollary 3.3 identifies the ordinary output at this weight with classical cusp forms at sufficiently large level. By the classical expansion principle the projected products agree before the trace.

The first-form projector functional varies continuously here. In the ordinary Hecke algebra over the first branch, clear its denominator by a congruence annihilator $`H_0`$ nonzero at $`P`$, possible by the separated classical factor above. The resulting element is a finite sum $`\sum h_j\otimes b_j`$ of Hecke operators with coefficients in the branch, as in Hida §5. The numerator acting on varying forms $`u_i`$ is $`\sum b_j(P_i)a_1(h_j u_i)`$, a continuous expression. The denominator assertion of Hida Theorem 5.1 likewise gives regularity of $`\mathcal D`$ at $`(P,Q)`$ since $`H_0(P)\ne0`$. Thus (P) passes to $`(P,Q)`$.

**Evaluation of the limiting pairing.** Apply the classical calculation on pages 386–387 to this weight-two product. Propositions 7.3 and 7.4 apply to modular forms and the differentiation order is zero. Trace adjunction pairs the result against the first cusp form. The Rankin unfolding (4.6)–(4.9) converges in a right half-plane because the second input has polynomial growth at cusps. In the unipotent integral its constant term could pair only with the zero coefficient of the cusp form. It therefore contributes zero. Continue the identity meromorphically to (10.4b,c). The Fricke and local data of the second input are those of the two inducing characters. Its conductor is the relative discriminant, prime to the level of $`f`$, and its root number away from $`\ell`$ and conductor powers are units. The two local factors are those for $`f`$ and $`f\otimes\epsilon`$, with the stated imprimitive factors deleted.

One can see the unit Fricke multiplier here without taking an unregularized Mellin transform of an Eisenstein series. For the primitive weight-one series use the principal series induced by $`1,\epsilon`$. The twisted Fricke operator on page 343 carries the local newvector lines to those for the pair $`\epsilon,1`$. The normalized positive coefficients agree at all ideals by the local Euler factors, including at the conductor. If all positive coefficients of their difference vanish, the holomorphic form is constant on each component and hence zero by a lower unipotent in the stabilizer and the positive weight. The primitive unitarized series is thus a Fricke eigenform. Squaring the operator gives $`\epsilon(-1_f)=1`$ since the degree is even, so the eigenvalue is a unit.

Write $`q_v=\ell^{f_\ell}`$. To track conductor powers in this calculation, write $`\eta_v`$ for the first unit root at weight $`d+2`$, and $`\xi_v,\xi'_v`$ for the two parameters of the second series, so $`\xi_v\xi'_v=q_v^d`$ at these split places. The ordinary second series is obtained from the primitive one by $`1-\xi'_v[\varpi_v]`$. In the twist by $`1_\ell`$ its further depletion uses $`1-\xi_v[\varpi_v]`$. Thus Lemma 5.3(i)–(iii) uses $`\beta(v)=0,\ \alpha(v)=2`$, even at $`d=0`$ when the roots coincide. Higher common levels reduce to this choice by (5.6a,b). In Lemma 5.3(v) the local multiplier in $`C_1`$ is $`\eta_v^2 q_v^{-2}`$, while in (vi) the multiplier before $`S_v`$ is $`\eta_v^2 q_v^{-d}`$. Their quotient cancels $`q_v^{2-d}`$ on solving (5.3c) for $`\mathcal D`$. The conductor powers left are $`\mathrm N(N_g)^{(d+1)/2}/\mathrm N(N_f)^{d/2}`$, which are units. This is a check within the classical calculation at the given weights.

At the endpoint write $`\alpha_v`$ for the unit root at $`v`$. With Hida's nonunitary parameters the second form has $`\xi=\xi'=1`$ on a uniformizer, the first has $`\eta=\alpha_v,\ \eta'=q_v/\alpha_v`$. Hida's Lemma 5.3(v), unramified principal-series case, gives
```math
E_v=\frac{(1-\alpha_v^{-1})^2}{(1-\alpha_v/q_v)^2}.
```
The deleted local factors relative to the complete complex value contribute $`(1-\alpha_v^{-1})^2(1-\alpha_v/q_v)^2`$. The product is $`(1-\alpha_v^{-1})^4`$. The stabilization term of Lemma 5.3(vi) involves $`(1-\alpha_v^{-2})(1-q_v\alpha_v^{-2})`$. Both expressions are units since $`\alpha_v\bmod\ell`$ equals 77 or 5083 and the squares are 92 or 359, respectively. The $`\ell`$-local expressions are identical for the two CM fields in any case.

This is the proposed verification of the boundary input. The most sensitive identifications are the normalized ordinary theta expansion on Wan's subfamily, the passage to the limit in (P), and the passage from the projector function to its integral multiple at that point. We retain (H) in the hypotheses pending independent review of these identifications.

## 4. The signed computations

Let $`d`$ be one of the six fundamental discriminants in §1 and $`\eta_d=(d/\cdot)`$. For $`t=1,19`$ take the half sums of [`tame-norm-example.md`](tame-norm-example.md) at denominator $`|d|t`$. For $`d<0`$ replace the real projection by the imaginary projection in units of the primitive imaginary length $`\omega_E^-`$. Indeed then $`\eta_d\chi`$ is odd for $`\chi`$ an even character of conductor $`t`$. Pairing opposite paths gives twice $`i`$ times the imaginary projection in the full Fourier sum. With $`\tau(\eta_d)=i\sqrt{|d|}`$ the resulting half sums are the corresponding Gauss-normalized values. Use [`companion-three.md`](companion-three.md) §5 for exactness in the imaginary calculation. For $`d>0`$ use [`cassels-period-proof.md`](cassels-period-proof.md). The two algorithms keep the signs of the continued-fraction columns differently.

Write $`b_d`$ for the first sum and $`P_d`$ for the polynomial of the nine half sums at $`t=19`$, sorted by the exponent of 2 modulo 19 up to sign. Let $`x_d^2,y_d^2`$ be the norms of $`P_d(\zeta_3)`$, $`P_d(\zeta_9)`$, respectively. The exact output is

| $`d`$ | $`b_d`$ | $`x_d`$ | $`y_d`$ |
|---:|---:|---:|---:|
| $`-3`$ | 4 | 4 | 359 |
| $`-1303`$ | 144 | 72 | 2368521 |
| 177 | 16 | 82 | 199153 |
| 76877 | 64 | 1104 | 3811040109 |
| 4937 | 144 | 6 | 8508999 |
| 19298733 | 4096 | 12720 | 9397930902189 |

The program [`tame-hilbert.cc`](../checks/tame-hilbert.cc) recomputes all twelve sums, building the imaginary table with ball arithmetic. The program [`tame-hilbert.py`](../checks/tame-hilbert.py) records every coefficient, checks the norms by integer determinants and verifies
```math
P_d(1)=(4-2\eta_d(19))b_d .
```
With the executable option it compares the complete arrays. The largest denominator is $`366675927`$.

The product over the nine even characters has the corresponding real or imaginary period to the ninth power. The remaining factors besides $`b_dx_d^2y_d^2`$ are powers of two, roots of unity, Gauss sums and powers of $`\sqrt{|d|}`$, all $`\ell`$-units. The negative twists coincide and there are two positive twists in each set. Thus all transcendental periods cancel in the quotient of the two complex values. Its valuation is
```math
\sum_{d\in S_K} v_\ell(b_dx_d^2y_d^2)
       -\sum_{d\in S_{K'}} v_\ell(b_dx_d^2y_d^2)=2 .                 \tag{3}
```
The entire contribution is from $`y_{4937}=3\cdot449\cdot6317`$. Both values are nonzero. By (H) and **integrality** at $`K'`$, (3) gives
```math
\phi_K(\mathcal L_K^\Sigma)\in\ell^2\mathcal O .
```
There is no need for a unit theorem for the value at $`K'`$.

## 5. Integral specialization and extraction of the summand

Here are details of the algebraic specialization. In particular specializing an equality of characteristic ideals is unnecessary. Let $`R=R_K`$, $`\phi=\phi_K`$, $`\mathcal T`$ be the free big representation in Wan §2.5.2 and $`M=\mathcal T\otimes_R R^\vee`$, with $`{}^\vee`$ the continuous Pontryagin dual. At $`\phi`$ the geometric representation is twisted by the cyclotomic character there, giving the ordinary Tate module of $`B`$. The representation at weight two is determined integrally up to homothety by residual irreducibility. The rank-one ordinary quotient is unramified at each place over $`\ell`$ at this point. The Frobenius eigenvalue is the unit root or its inverse according to the Frobenius convention, nontrivial modulo the maximal ideal.

For clarity, use the $`\Sigma`$-imprimitive definition in Wan §2.4 with global cohomology unramified outside $`\Sigma`$. All ramification of the representation is included. Outside $`\Sigma`$, classes restricting trivially to inertia are inflated from that global quotient because the coefficients are unramified there. At $`v\mid\ell`$, the ordinary local condition on $`M`$ is the kernel of restriction to $`H^1(I_v,M^-)`$. It is also the kernel of the map to $`H^1(K_v,M^-)`$. Indeed Frobenius minus one is a unit on the rank-one quotient before tensoring, by reduction modulo the maximal ideal of $`R`$. It is invertible also on inertia invariants, so the unramified subgroup is zero. The same applies after specialization.

We record a control argument including a possible coefficient extension. For a finite presentation $`R^b\to R^c\to\mathcal O\to0`$, applying $`\operatorname{Hom}_R(-,M)`$ gives the kernel description
```math
M_\phi=\operatorname{Hom}_R(\mathcal O,M)
                        =\ker(M^c\to M^b).
```
For global cohomology the natural map
```math
H^1(K_\Sigma/K,M_\phi)\longrightarrow
         \operatorname{Hom}_R(\mathcal O,H^1(K_\Sigma/K,M))            \tag{4}
```
is an isomorphism. Indeed split the map $`M^c\to M^b`$ at its image. Both the image and cokernel have zero global invariants, since every finite constituent on reduction is the absolutely irreducible nontrivial residual representation. To see this for an arbitrary element in a subquotient, lift it to a tuple annihilated by some power of the maximal ideal. The submodule of all such tuples has finite length and a filtration by the residual representation. The two degree-one exact sequences therefore identify the kernel on cohomology with cohomology of the kernel. The same argument applies locally to $`M^-`$ at $`v\mid\ell`$ by the nontrivial residual unramified character. Taking kernels of the global-to-local maps gives the corresponding isomorphism on ordinary Selmer groups. Here $`M_\phi`$ uses $`\mathcal O^\vee`$, isomorphic to $`\operatorname{Frac}(\mathcal O)/\mathcal O`$ as an $`\mathcal O`$-module by the inverse different.

At this specialization the ordinary condition is the Kummer condition. For example, over the unramified local field the étale quotient has no invariants on $`\ell`$-torsion by §1. The connected formal subgroup supplies the full completed point lattice. Its Kummer sequence on the valuation ring gives precisely the cohomology of the connected torsion subgroup on this finite condition. More explicitly, after unramified splitting of the height-one connected part it is the multiplicative Kummer condition. The extra valuation quotient in field cohomology has no invariants after twisting back, by the same unit-root test. Equivalently the image of $`H^1(K_v,B[\ell^\infty]^+)`$ is divisible of corank $`[K_v:\mathbb Q_\ell]`$ by local duality, the local Euler formula and the absence of invariants of the residual étale quotient. The formal Kummer image lies inside it and has this full corank. At the removed places away from $`\ell`$, the local $`H^1(K_w,B[\ell^\infty])`$ is zero. The Kummer subgroup there is zero by divisibility of the tensor factor, and the rest is dual to the completed point group, zero by the Euler and component unit tests of §1.

Dualizing (4) with local conditions, we thus obtain
```math
\operatorname{length}_{\mathcal O}(X_K^\Sigma\otimes_{R,\phi}\mathcal O)
     = e(\mathcal O/\mathbb Z_\ell)\,
        \ell_{\mathbb Z_\ell}\operatorname{Sel}_{\ell^\infty}(B/K),
```
whenever the group on the right is finite. This proof needs neither flat specialization nor an assumption excluding submodules supported in codimension two.

For finiteness, decompose the Selmer group under $`\operatorname{Gal}(K/F)`$ by the four quadratic characters. Their idempotents are integral at $`\ell`$ and ordinary restriction and corestriction identify the pieces with the Selmer groups of $`E^{(d)}/F`$, $`d\in S_K`$. This can also be done place by place since the local degrees divide four. For each $`d`$, (3) and its table show nonvanishing at every character. The rational rank-zero input gives the base contribution, zero at both primes by the first column, the period scaling and component and torsion units. Indeed the discriminants are prime to $`19040\ell`$. At a negative twist the connected real period scales from the imaginary length, and any power of two in changing the real-period convention is a unit. The two odd-order nontrivial orbits are bounded as in [`tame-norm-example.md`](tame-norm-example.md) §3 by $`v_\ell(x_d^2y_d^2)`$. Here the curve is good at $`\ell`$, its twist at the character of conductor 19 is unramified at $`\ell`$, and the full-image criterion holds for each quadratic twist by the same commutator argument. Hence the Selmer group is finite, and only $`d=4937`$ can contribute. It contributes at most two.

Finally Fitting ideals commute with this base change. By (2) and (3) with (H), the specialized Fitting ideal is contained in $`\ell^2\mathcal O`$. The length on the right of the preceding display is therefore at least $`2e(\mathcal O/\mathbb Z_\ell)`$. This proves (1) under the stated inputs, and gives equality. Together with the elementary divisors at three, the two-descent and the character exclusions, this yields the proposed degree-nine order in [`tame-norm-example.md`](tame-norm-example.md).
