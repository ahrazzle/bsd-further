# Which split primes occur in the conserved denominators?

Let
```math
\begin{aligned}
  E&: y^2=x(x-10)(x-17),& P_1&=(1,12),& P_2&=(8,12),\\
  T_0&=(0,0),& S&=(10,0),&
                  h(P)&=B(2P+S)
 \end{aligned}
```
where $`B`$ is the positive denominator root of the abscissa off the origin. This is the integral weight of [`incidence-character-pencil-modular-coset.md`](incidence-character-pencil-modular-coset.md). We compute the natural prime density
```math
\boxed{\displaystyle
    \operatorname{dens}\{p:\ p\mid h(P)
                      \text{ for some }P\in E(\mathbb Q)\}
                                  =\frac{383}{2240}.}               \tag{1}
```
All such primes split completely in $`\mathbb Q(\sqrt{10},\sqrt{-7})`$, up to the already excluded bad primes. The relative density in that splitting set is $`383/560`$. The membership test uses the rational reduction image, which explains why the density is strictly below $`1/4`$.

The inputs are the saturated generators $`P_1,P_2,T_0,S`$ from [`cassels-full-analytic.md`](cassels-full-analytic.md) §§4–5 with the two-descent in [`cassels-full-two.md`](cassels-full-two.md) §5, the elementary torsion image calculation recalled below, and ordinary Chebotarev for finite extensions. We impose no equidistribution hypothesis at a growing level.

## 1. The joint image on the two free generators

Choose a basis of the Tate module $`T=T_2 E\simeq\mathbb Z_2^2`$ reducing to $`T_0,S`$ in that order. For a Galois element use the notation
```math
(F,U),\qquad F=1+2H,\qquad
              U=(U_1,U_2)\in M_2(\mathbb Z_2).
```
The columns of $`U`$ are the Kummer cocycles of $`P_1,P_2`$, formed from compatible towers of halves. The product convention is $`(F,U)(G,V)=(FG,U+FV)`$. Let $`a,b`$ be the two bits recording the action on $`\sqrt{-1},\sqrt2`$, respectively, with one for the nontrivial sign. They depend on $`\det F\bmod8`$ by the Weil pairing. In particular $`a=1`$ for determinant $`3\bmod4`$ and $`b=1`$ for determinant $`3,5\bmod8`$.

The full image is given by
```math
\boxed{\displaystyle
       H\in M_2(\mathbb Z_2)\text{ arbitrary},\qquad
                U\equiv\begin{pmatrix}a&a+b\\0&b\end{pmatrix}
                                               \pmod2 .}           \tag{2}
```
Here and below arithmetic on bits is modulo two. In fact the standard Kummer coordinates $`(x,x-10)`$ for $`P_1,P_2`$ are $`(1,-1),(2,-2)`$ as squareclasses. The descent entries record pairings with $`T_0,S`$, respectively, so one reverses them to give coordinates in this symplectic basis. This proves the displayed constraint.

For the first projection one can use §3 of [`incidence-character-pencil-coherent.md`](incidence-character-pencil-coherent.md). To recall the proof, the half fields of $`T_0,S`$ come from $`(170,-10),(10,-70)`$. The four independent squareclasses spanning them are $`-1,10,7,17`$, giving the full 16-element image modulo four. Squaring lifts $`1+2A`$ gives $`1+4(A+A^2)\bmod8`$. These terms span the trace-zero matrices by the two off-diagonal elementary matrices and an order-three matrix. The squareclass of 2 lies outside the four-dimensional span. Thus an element fixing $`E[4]`$ moves $`\sqrt2`$, with determinant five modulo eight, supplying the missing trace direction. Squaring $`1+2^j A`$ for $`j\ge2`$ lifts the full kernel at each next step. Compactness gives the full first projection in (2).

To prove that all translations allowed by (2) occur, consider the closed subgroup of translations above $`F=1`$, contained in $`2M_2(\mathbb Z_2)`$. For a diagonal matrix having entry $`v`$ in place $`i`$ and the other entry one write $`D_i(v)`$. Take arbitrary lifts of $`D_i(-1),D_i(5)`$, which commute in the first projection. Their commutator has translation
```math
(1-D_i(5))U_{-1}+(D_i(-1)-1)U_5
                                          \equiv 2E_{i2}\pmod4 .
```
Indeed at determinant $`5`$ the second column of $`U_5`$ is odd in both rows and the first is even. Here $`E_{ij}`$ denotes an elementary matrix. Next take lifts of the two involutions
```math
D_2(-1),\qquad
                        \begin{pmatrix}-1&0\\2&1\end{pmatrix}.
```
Their squares have translations $`(1+F)U`$ congruent modulo four to
$`2(E_{11}+E_{12})`$ and $`2(E_{21}+E_{22})`$ respectively, by the row of two ones at determinant $`-1`$. The four translations divided by two span the full matrix space modulo two. They generate the full even matrix module by taking $`\mathbb Z_2`$-linear combinations, which are in the closed subgroup. This proves (2) without assuming independence of the two initial half fields. In particular in Haar probability $`H`$ is uniform on the four additive coordinates and conditional on $`H`$ the entries of $`U`$ are independently uniform above the specified bits. The same law follows by counting the equal-sized fibers in the finite quotients at levels at least eight.

## 2. The local event

Use arithmetic Frobenius at a good odd prime, with a choice of place in the division fields. These fields are unramified there by good reduction and the étaleness of two-power division. The two-primary quotient of $`E(\mathbb F_p)`$ is identified by Kummer with $`T/(F-1)T`$. At level $`2^j`$ this is the injection of the local points modulo $`2^j`$ into $`E[2^j]/(F-1)E[2^j]`$ by the division-point cocycle. It is an isomorphism by comparing orders, since the kernel and cokernel of $`F-1`$ on the finite module have the same size. Pass to the inverse limit. In this description the two rational generators have images $`U_1,U_2`$, and $`T_0,S`$ have images $`H_1,H_2`$, the columns of $`H`$, by taking their compatible division points in the torsion tower.

The two-primary image of all rational points is therefore
$`(HT+UT)/2HT`$. An odd-order component can always be removed by choosing an odd multiple of a lift. Thus a prime occurs in (1) precisely when $`H_2\in2(HT+UT)`$, equivalently
```math
H_2=2w,\qquad
              w\in L=\langle H_1,U_1,U_2\rangle_{\mathbb Z_2}.        \tag{3}
```
Indeed the coefficient of $`H_2`$ on the right in the original condition can be moved to the left, giving an odd unit. This proves the equivalence. The first condition alone is the full-group divisibility of $`S`$, or splitting in the indicated biquadratic field by the Kummer coordinates of $`S`$.

For the Haar calculation (3) is independent of choices up to conjugacy. Conjugation changes $`F`$ to $`BFB^{-1}`$ and the columns of $`U`$ to $`BU_i`$ modulo $`(BFB^{-1}-1)T`$. Since $`B\equiv1\bmod2`$, the columns of the new $`H`$ are also $`BH_i`$ modulo that image. This preserves the original membership condition. The matrix $`H`$ is nonsingular over $`\mathbb Q_2`$ almost surely since its determinant is a nonzero polynomial, and always so for the prime Frobenius values by $`\det(1-F)=\#E(\mathbb F_p)`$. Off the determinant-zero set the test factors locally through a finite quotient, since $`2HT`$ contains $`2^{1+v_2(\det H)}T`$ by the adjugate identity. For fixed $`j`$ the test on $`v_2(\det H)<j`$ is accordingly a union of conjugacy classes in a finite quotient. The discarded set $`v_2(\det H)\ge j`$ has prime density its finite-level Haar measure by Chebotarev, tending to zero as $`j\to\infty`$. This justifies using the Haar calculation for natural prime density.

## 3. The integral over matrices

Condition on $`H_2`$ even, of probability $`1/4`$. Write
```math
H_1=\binom{a+2D}{c+2E'},\quad H_2=2w,\quad d=D\bmod2 .
```
The first bit is $`a`$ since $`\det F\equiv1+2H_{11}\bmod4`$. Also
```math
\det F\equiv 1+2a+4(D+w_2)\pmod8,
                    \qquad w_2\equiv a+b+d\pmod2 .                \tag{4}
```
It follows that $`a,b,c`$ are three independent fair bits. For fixed $`a,b,c`$, $`D,E'`$ are independent Haar integers. The parity of $`w_2`$ is as in (4), and $`w`$ is uniform on that half of $`T`$ independently of the further bits of $`U`$. The reductions of the three columns generating $`L`$ are
```math
(a,c),\qquad(a,0),\qquad(a+b,b).
```

Let $`I=[T:L]`$, finite almost surely. When $`L`$ has a vector with odd second coordinate, the conditional probability of $`w\in L`$ given $`H_1,U`$ and $`a,b,c`$ is $`1/I`$. Otherwise it is $`2/I`$ when $`a+b+d=0`$, zero when this bit is one. The resulting table is
```math
\begin{array}{c|c|c}
 (a,b,c)& \operatorname{rank}(L\bmod2)&
                      \Pr(w\in L\mid a,b,c)\\ \hline
 \text{at least two ones}&2&1\\
 \text{exactly one nonzero bit}&1&3/7\\
 000&0&13/70
\end{array}
```

Here are details of the index averages.

* In rank two the columns span $`T`$.
* In rank one, first choose a column that is primitive modulo two. Quotienting by it leaves the other two columns as independent uniform even scalars, conditional on the chosen column. This follows by a unimodular row change since the two columns are uniform lifts of fixed reductions in its line. Thus $`v_2(I)=1+J`$ with $`\Pr(J\ge j)=4^{-j}`$ for $`j\ge0`$, giving $`\mathbb E(1/I)=3/7`$. The only exceptional parity restriction on $`w`$ occurs at $`100`$. There the primitive column can be $`H_1`$, and the same index average holds conditional on $`d`$, so the probability factor two on half the cases gives the same result.
* At $`000`$ write $`L=2L'`$ for the image of a uniform two-by-three matrix with first column $`(D,E')^{\mathsf t}`$. The event requires $`d=0`$, of probability $`1/2`$. For that parity the conditional probability given $`L'`$ is $`1/(2[T:L'])`$. To compute the mean reciprocal index when the first entry of row one is even, let $`k`$ be the minimum valuation of that row. It is zero with probability $`3/4`$, and otherwise $`1+k'`$ with $`\Pr(k'\ge j)=8^{-j}`$. Thus $`\mathbb E 2^{-k}=13/15`$. By a column operation depending only on row one, make it $`(2^k,0,0)`$. Row two remains uniform. The minimum valuation of its last two entries has mean reciprocal power $`6/7`$. By the two-row minors the index is $`2^k`$ times this last power of two. The mean reciprocal index is therefore $`26/35`$, and multiplication by the two factors of $`1/2`$ gives $`13/70`$.

Combining the cases gives the conditional probability
```math
\frac18\left(4+3\cdot\frac37+\frac{13}{70}\right)
                              =\frac{383}{560}.
```
Multiplying by $`1/4`$ proves (1).

## 4. Checks and scope

The companion verifies the four translation directions modulo four, the finite version of (3) by direct enumeration of short matrices, and the rational reduction event at small primes. In the mod-eight lattice check the rank-one probability is $`55/128`$, and the rank-zero case gives $`24467/131072`$. The script checks the claimed limiting values lie between the finite probabilities and the lower bounds obtained by discarding all image indices at least eight. The remaining indices are already exact, since reduction modulo eight retains the two elementary divisors whenever their product is below eight. Among 160 split primes below 5000 the script finds 115 occurring and 45 absent. It does not use a prime sample to estimate the limiting constant. The result concerns occurrence at a single prime at a time. Common occurrence for the primes of a composite modulus requires compatible rational coefficients.

The companion calculation is in [`incidence-character-pencil-modular-density-check.py`](../checks/incidence-character-pencil-modular-density-check.py).
