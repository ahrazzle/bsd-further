# A rank-nine leading coefficient in a degree-sixteen field

Let $`E:y^2+y=x^3+x^2-2x`$, $`A=E^{(-1)}`$, and
```math
t^8=-2,\qquad \alpha=t^7-t^5+t,\qquad
             F=\mathbb Q(t),\qquad F'=F(\sqrt\alpha).
```
Use the notation and inputs of [`dyadic-reflection.md`](dyadic-reflection.md). We obtain
```math
\boxed{\quad J_5=s_5=1,\qquad
                    \Delta_A(F')=\#\mathrm{Ш}(A/F')=1 .\quad}           \tag{1}
```
Both $`A`$ and $`E`$ have rank nine, algebraically and analytically, over $`F'`$. For $`E`$, restriction identifies Sha with the rational group and $`\Delta_E(F')=\Delta_E(\mathbb Q)`$. This last equality leaves the rational rank-two coefficient to determine.

The argument uses a lower bound for the covolume of the new point lattice and an upper bound for the covolume of four projected CM points. The first uses arithmetic and height calculations. Only the second needs the analytic comparison.

## 1. Dependencies

By §1 of [`dyadic-saturation.md`](dyadic-saturation.md) the pair $`(F,F')`$ is isomorphic to $`(B_4,B_5)`$ in the dyadic tower. Put
```math
L=\ker(1+\epsilon:E(F')\to E(F))
```
for the involution $`\epsilon`$ of $`F'/F`$. We use the rank and torsion results of the tower and reflection notes. Section 2 here proves a lower bound on heights in $`L`$ without assuming any generators. With this bound, the saturation note establishes
```math
13<\operatorname{covol}(L)<22                \tag{2}
```
for the pairing $`B_{\rm abs}`$, whose diagonal $`H`$ is the canonical limit of the absolute logarithmic $`x`$-height $`h`$. Section 3 here uses only the lower bound in (2).

## 2. An absolute height exclusion

We claim
```math
H(Q)>2/5\qquad(0\ne Q\in L).          \tag{3}
```
As $`\epsilon Q=-Q`$, its $`x`$-coordinate is in $`F`$ and $`D(x)/\alpha`$ is a square in $`F`$ for $`D(x)=4x^3+4x^2-8x+1`$.

### A uniform bound on the duplication error

Use the homogeneous quartics
```math
f(u,v)=u^4+4u^2v^2-2uv^3+3v^4,\qquad
   g(u,v)=4u^3v+4u^2v^2-8uv^3+v^4 .
```
For complex $`u,v`$,
```math
\max(|f|,|g|)\ge\tfrac45\max(|u|,|v|)^4.          \tag{4}
```
For $`|u|\le|v|`$, divide by $`v^4`$ and use the first polynomial identity in §4 of [`dyadic-quartic.md`](dyadic-quartic.md). The sum of the absolute coefficients of the multipliers is $`323<389`$. For $`|v|\le|u|`$ with $`u\ne0`$, bound $`f(1,z),g(1,z)`$ on the square $`[-1,1]+i[-1,1]`$. Both derivatives have modulus below 80 there by $`|z|\le\sqrt2`$.

A box with center $`(a+bi)/m`$ and half-width $`1/m`$ in each component is certified if either modulus at its center is at least $`4/5+120/m`$. Otherwise subdivide into four equal boxes, replacing $`a,b,m`$ by $`2a\pm1,2b\pm1,2m`$. Starting at $`0,0,1`$ gives 65,026 terminal boxes and maximum $`m=4096`$. The program [`dyadic-sixteen.py`](../checks/dyadic-sixteen.py) verifies this by integer arithmetic after squaring and clearing denominators.

At each finite place choose locally primitive coordinates. There is no cancellation in the duplication forms, by the same smooth-reduction argument as for the quartic field, since $`F'`$ is unramified at 389. Iterating (4) gives
```math
H(Q)\ge h(x)-\tfrac13\log(5/4)>h(x)-1/10 .
```
Thus if (3) fails we have $`h(x)<1/2`$.

### Possible denominators

Let $`R=\mathbb Z[t]`$, the full integer ring by Eisenstein at two and the polynomial discriminant up to sign $`2^{31}`$. The norm of the denominator ideal of $`x`$ is at most $`e^{8h(x)}<55`$. At any odd prime ideal at which $`x`$ has a pole, its order is even, since $`\alpha`$ is a unit there and the leading term of $`D`$ determines its valuation. Thus every odd prime ideal involved has norm at most seven. The only such prime ideals are $`(t\pm1)`$, each of norm three. This follows by reducing $`X^8+2`$ at $`3,5,7`$ and taking norms of $`t\pm1`$. The unique dyadic prime is $`(t)`$. We can therefore use
```math
x=u/v,\qquad v=t^k\ (0\le k\le5)
       \quad\text{or}\quad v=t^k(t\pm1)^2\ (0\le k\le2),            \tag{5}
```
with $`u,v\in R`$ coprime. The list may include extra denominators.

### Possible numerators

For representatives of the four conjugate pairs of embeddings, write subscripts $`j`$ and $`M_j=\max(|u_j|,|v_j|)`$. Then $`\prod M_j^2=e^{8h(x)}<55`$, in particular $`|N(u)|<55`$. For $`z=\sum_{k=0}^7a_kt^k`$ put
```math
Q_0(z)=\tfrac14\sum_j |z_j|^2
                  =\sum_{k=0}^7 2^{k/4}a_k^2 ,
```
by orthogonality on the eight roots of $`X^8+2`$. Since $`M_j^2/|v_j|^2\ge1`$, the sum of their excesses over one is at most the product minus one. Thus
```math
Q_0(u)\le Q_0(v)+\frac{\max_j|v_j|^2}{4}
                              \left(\frac{55}{|N(v)|}-1\right)<33.
```
For the second inequality use $`2^{1/4}<1.19`$, $`2^{1/8}<1.1`$ in (5). For $`v=t^k(t\pm1)^2`$, the respective upper bounds for $`Q_0(v)`$ and $`\max_j|v_j|^2`$ are $`7.3\cdot1.19^k`$ and $`20\cdot1.19^k`$.

Round the eight weights $`2^{k/4}`$ down to $`(100,118,141,168,200,237,282,336)/100`$, and allow equality in the bounds 33 and 55. There are 1,205 possible numerators. For each pair the necessary square condition is that
```math
\alpha g(u,v)=(\alpha v^2)^2D(x)/\alpha
```
is a square in $`R`$, by integral closedness. Reduce at odd primes $`(p,t-r)`$, $`r^8=-2\bmod p`$, in increasing lexicographic order of $`p,0\le r<p`$. The exact program above leaves 52 pairs after ten tests and no pairs after 17 tests, ending with $`(131,22)`$. This proves (3).

## 3. The primitive comparison

Work in the notation of §§3–5 of the reflection note with $`a=5,\ D=16,\ m=4`$. We may conjugate the odd reflection to that of §1 of the saturation note. This preserves the absolute height and the covolume of $`L`$. Let $`V`$ be the lattice on the four plus columns of (5) of the reflection note, and let $`\Lambda`$ be the full projected lattice. Thus
```math
[\Lambda:V]=J_5,\qquad L\subseteq\Lambda,\qquad
                     2\Lambda\subseteq L.
```
In fact $`[\Lambda:L]\le2`$. The trace relation gives $`Y^-=Y_5+Y_4+Y_3/2`$. For $`j=1,2,3`$ the column $`(\sigma^j-\sigma^{-j})Y^-`$ is integral. On $`Y_3`$ the difference for $`j=2`$ vanishes, and for $`j=1,3`$ it is twice a point by $`(1+\sigma^2)Y_3=-2Y_2`$. The indicated integral columns have the required signs, so belong to $`L`$. The columns span $`\Lambda/L`$ since $`J_5`$ is odd. This leaves only the last column in a group killed by two. It follows from (2) that
```math
\operatorname{covol}(\Lambda)>13/2 .
```

For a primitive character $`\chi`$, let $`L_\chi=L(E/K,\chi,\cdot)`$. Use one character from each of the four inversion pairs in the product below and all eight in the mean $`\mathcal L`$. The column calculation in §4 and formula (8) of the reflection note yield
```math
\begin{split}
  \operatorname{covol}(V)^2&=
       \frac{\prod H_\chi}{2\cdot16^4},
     \qquad H_\chi=\frac{32}{\mathcal A_E}L'_\chi(1),\\
  \operatorname{covol}(V)&\le
       2\sqrt2\left(\frac{\mathcal L}{\mathcal A_E}\right)^2 ,
      \qquad \mathcal L=\tfrac18\sum_\chi L'_\chi(1) .
 \end{split}                                                       \tag{6}
```
The factor $`16^4`$ converts the determinant to absolute heights. For the inequality use the arithmetic and geometric means, since each derivative is positive and inverse characters have equal heights.

Use (4) of [`dyadic-octic.md`](dyadic-octic.md) with 8 replaced by 16 throughout the kernel and theta sum. Indeed the conductor of the character is now $`32\mathbb Z[i]`$, since $`1+16+16i`$ has nontrivial image and $`16+16i`$ has uniformizer valuation nine. The induced conductor is $`4\cdot32^2`$, and the nonzero primitive character averages occur at slopes $`0,16\bmod32`$, with signs $`1,-1`$. The program [`dyadic-sixteen.cc`](../checks/dyadic-sixteen.cc) uses 4,950 prime traces and 11,263 nonzero terms. The partial mean through $`2^{19}`$ lies strictly between 21 and 22 by interval arithmetic.

Through $`2^{22}`$ beyond that cutoff use $`k=\lfloor3.14\sqrt n/(16\sqrt{389})\rfloor`$ in the block sums $`S_k`$ of §3 of the octic calculation with step 16. The sum of these $`S_k`$ is 1,179,108 with $`7\le k\le20`$. The contribution in absolute value is bounded by
```math
\sum_k\frac{4\cdot314 S_k}{16\cdot1970 k}\,2.71^{-k}<1/2 .
```
The remaining dyadic blocks are bounded by
```math
8\cdot2048\cdot2^{j/2}(18+j)^3e^{-20\cdot2^{j/2}},
                 \qquad j\ge0 ,
```
since the kernel argument at $`2^{22}`$ exceeds 20. Their sum is below $`1/4`$. Both tail bounds are checked in the short-point program. Thus $`\mathcal L<23`$. With $`\mathcal A_E>9`$ from the quartic calculation, (6) gives $`\operatorname{covol}(V)<19`$. In particular
```math
J_5=\frac{\operatorname{covol}(V)}
                            {\operatorname{covol}(\Lambda)}
                           <38/13<3.
```
This forces $`J_5=1`$ by oddness and $`s_5=1`$ by divisibility. Combining the relative formulas with the octic result proves (1) and the assertions for $`E`$.
