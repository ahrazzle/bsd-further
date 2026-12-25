# Direct summands in the two octic class groups

Computations pending review. Take the fields, maps and minus class groups $`C,C'`$ at three of [`cassels-lines.md`](cassels-lines.md) for $`D=15121`$. The two primary conclusions here are
```math
\begin{gathered}
      C=\langle i\rangle\oplus C_0,\quad C'=\langle j\rangle\oplus C'_0,
      \qquad |i|=|j|=3,\\
      \rho i=0,\quad \sigma j=0,\qquad
      \rho C\subseteq C'_0,\quad \sigma C'\subseteq C_0,\qquad
      \sigma C'\not\subseteq 3C.                                  \tag{1}
 \end{gathered}
```
In particular $`9\mid |C|`$, and $`27\mid |C'|`$ by the ratio of [`cassels-units.md`](cassels-units.md). No absolute class group output is used here.

## 1. Character coordinates

Use $`s,t`$ for the two slope variables and $`H,J`$ for their polynomials in [`cassels-three.md`](cassels-three.md). As before, a scalar with all ideal valuations divisible by three, satisfying the opposite-point cube test and locally a cube at three, gives an everywhere unramified odd cubic character of the **other** field by [`cassels-lines.md`](cassels-lines.md) §3. The line-product test is needed for the character to kill the image by incidence. It is unnecessary for constructing a character.

Use the two scalar tests $`P_1,P_2`$ of [`cassels-three.gp`](../checks/cassels-three.gp) in $`L`$ and the two additional polynomials $`Q_1,Q_2`$ in $`L'`$ in [`cassels-incidence.gp`](../checks/cassels-incidence.gp). Denote their corresponding pairs of characters by $`a_1,a_2`$ on $`C'`$ and $`b_1,b_2`$ on $`C`$. The opposite-point and valuation tests pass in both fields. At the unique prime over three in $`L'`$, put $`u=3/t`$. The unit parts $`Q_1(t)/u^3,Q_2(t)`$ agree with cubes to precisions 17 and 18 in this uniformizer. The approximate roots are
```math
u^8-u^6-u^5+u^3-u^2-u-1,\qquad -u^7-u^6+u^4+u^3-u^2-u+1.
```
Both $`P_i`$ and the product $`Q_1Q_2`$ satisfy their line tests. Hence $`a_i`$ annihilate $`\rho C`$ and $`b_1+b_2`$ annihilates $`\sigma C'`$.

For the reverse line test, use the short model of $`A_{-3}`$ with coefficients $`9a,-27b`$. Its point slopes are $`t`$, and its geometric line slopes are $`s`$. The projective identification with the other field agrees with transposed incidence up to sign. In detail, the abscissa omitted by the line of slope $`t/3`$ is $`-t^2/9`$. Its parallel direction has point slopes $`s`$ with $`s^2=-t^2/3`$. Fixing a primitive cube root $`\zeta`$, the identification by Weil pairing in the lines note sends a point of slope $`s`$ to a line parameter $`t=\pm(\zeta-\zeta^2)s`$. The sign is global by transitivity, since changing the root changes both orientations. The same argument for the reverse line gives the bidual identification up to an overall sign. In particular the reverse test detects vanishing for the transpose.

At a degree-one prime of $`L`$ with slope $`s_0`$ and residue characteristic $`p\ne3`$, the coordinate $`b_i`$ can be computed up to this common sign as follows. Over $`\mathbb F_{p^k}`$ with $`k=1`$ or 2 minimal for $`\mu_3`$, choose $`\zeta`$ and evaluate
```math
Q_i\big((\zeta-\zeta^2)s_0\big)^{(p^k-1)/3}
                              =\zeta^{k b_i}.
```
This is Kummer evaluation on the $`k`$-th power of Frobenius. Only unit evaluations at primes of simple reduction of the two polynomials are used. Changing $`\zeta`$ changes the argument sign and inverts the residue by the opposite-point test, leaving the answer unchanged. For $`a_i`$ use $`P_i(t_0/(\zeta-\zeta^2))`$ instead. This procedure never needs the full division field.

## 2. Ideal representatives and evaluations

The program uses the polynomials named aa and bb. The first represents the relaxed class of [`cassels-lines.gp`](../checks/cassels-lines.gp), checked by finding an exact cube root of their ratio. The second is an odd virtual unit of the line field, and its reverse incidence product is a cube. Thus their ideal cube roots define $`i\in\ker\rho`$ and $`j\in\ker\sigma`$, by taking ideals in the two product identities. The ideal factorizations and character values are as follows. Every row is one degree-one prime occurring once in the cube root ideal.

| Class | Rational prime | Slope at that prime | Character pair |
|---|---:|---:|---|
| $`i`$ | 193521955424209 | 17059284924917 | $`(1,0)`$ |
| $`j`$ | 3049 | 2352 | $`(0,0)`$ |
| $`j`$ | 186369159719 | 20199327632 | $`(1,1)`$ |

Consequently $`b_1+b_2`$ detects $`i`$ and $`a_1`$ detects $`j`$. Taking $`C_0=\ker(b_1+b_2)`$, $`C'_0=\ker a_1`$ gives the two decompositions in (1). This also proves both classes have exact order three.

At 787 the eight degree-one primes on each side give two independent rows for each pair of characters. On applying $`b_1,b_2`$ after $`\sigma`$ to the line primes in increasing residue order, the matrix is
```math
\begin{pmatrix}
                0&2&1&1&2&2&1&0\\
                0&1&2&2&1&1&2&0
                \end{pmatrix}
```
up to sign. The columns here use the products of the three incident primes, exactly as in the class group algorithm of [`cassels-companion.md`](cassels-companion.md). The characters automatically take only the minus three-primary projections of the ideal classes into account. This proves the last assertion of (1).

## 3. Consequence for the remaining upper bound

The exact sequences of [`cassels-units.md`](cassels-units.md) show
```math
\dim\ker(\rho|_{C_0})=\dim\mathrm{Ш}(A)[3]-2,\qquad
          \dim(C_0/\sigma C'_0)=\dim\mathrm{Ш}(A_{-3})[3].
```
For the second equality use the rank and the nonzero point localization of the companion note, and (1) of the lines note. If $`\dim\mathrm{Ш}(A)[3]=2`$, the first map is injective. Then $`\rho\sigma`$ is nonzero by (1), so $`C'`$ contains an element of order at least nine. If the companion also has trivial three-torsion in Sha, then $`\sigma C'_0=C_0`$, $`\rho C_0=3C'_0`$, and $`C'_0/3C'_0`$ has dimension one by the strict formula on $`A`$. In that case $`C'_0`$ is cyclic of order $`3^n`$ with $`n\ge2`$, and $`C_0`$ is cyclic of order $`3^{n-1}`$. These are implications. The direct checks in (1) do not assume either upper bound.

Run all the scalar and residue checks with

```bash
gp -f -q cassels-incidence.gp
```
