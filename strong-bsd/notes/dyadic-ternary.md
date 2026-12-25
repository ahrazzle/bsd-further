# A rank-sixteen packing bound with reductions at three and seven

For the odd index at level seven we obtain
```math
\boxed{\quad J_7<3\,633\,047\,000<2^{32}.\quad}    \tag{1}
```
This uses [`dyadic-green.md`](dyadic-green.md) and the rank-sixteen data and Laguerre conventions in [`dyadic-packing.md`](dyadic-packing.md). The additional input to Poisson summation is a finite sum of characters on the point lattice with nonnegative coefficients.

## 1. Two finite reductions

Let $`L\subset E(B_7)`$ and $`T`$ be as in [`dyadic-seventh.md`](dyadic-seventh.md), with $`D=64`$. For $`p=3,7`$, take a place of $`H_7`$ over $`p`$. Both primes are inert in $`\mathbb Q(\mathrm i)`$, unramified in the tower and have Frobenius a reflection, so all reductions are in $`E(\mathbb F_{p^2})`$. Define a function $`m_p`$ on this group by
```math
\begin{array}{c|ccccc}
     & O & x=0 & x=1 & x=1/2 & \text{other}\\ \hline
 m_p &46 &4&1&4&0
 \end{array}
```
and $`\bar m_p(P)=64^{-1}\sum_{i=0}^{63} m_p(\overline{\sigma^i P})`$.
In the notation of [`dyadic-green.md`](dyadic-green.md) §1 the residual contribution (3) in units of $`\log p`$ is at least $`m_p/32`$. This follows at a finite abscissa from the factors of $`W`$, and at the origin from the pole order being at least two. Indeed the field is unramified at $`p`$ and the abscissa has a double pole there in the formal parameter.

Write
```math
\begin{aligned}
 q&=1.098/32,\qquad r=1.945/32,\qquad
 \beta=10q/64,\qquad K=46(q+r),\\
 \mu&=q(5+50/64)+64r/39,\qquad
 E_0(P)=q\bar m_3(P)+r\bar m_7(P)-\mu.
 \end{aligned}
```
Thus $`E_0(0)=K-\mu`$. At three choose the place of [`dyadic-green.md`](dyadic-green.md) §1. For two rotations the reductions lie in $`E(\mathbb F_3)`$, each contributing at least one. For two others they lie in the kernel of Frobenius plus one, contributing at least four each. Hence $`E_0(P)\ge\beta-\mu`$. For $`P\ne0`$ in $`M_j=T^jL`$ use $`v_j=23+4j,\ h_j=h(v_j)`$ from [`dyadic-packing.md`](dyadic-packing.md) §1. The proof of [`dyadic-green.md`](dyadic-green.md) (1), now retaining both residual terms, gives
```math
\beta-\mu\ \le E_0(P)<
                        H(P)-h_j+\beta-\mu.                       \tag{2}
```
Here $`h_j`$ already includes $`\beta`$, and $`\log3>1.098,\ \log7>1.945`$.

We claim $`E_0`$ is a finite linear combination of characters on $`L`$ with nonnegative real coefficients. The groups $`E(\mathbb F_9),E(\mathbb F_{49})`$ have orders $`12,39`$, respectively, from $`a_3=-2,a_7=-5`$, directly by point counts. The sum of $`m_3`$ is $`60`$, since $`x=0,1`$ give two points each and $`x=1/2=-1`$ gives one. At seven the three abscissas each give two points over $`\mathbb F_{49}`$, since their discriminants are nonzero in $`\mathbb F_7`$. The sum of $`m_7`$ is $`64`$. In either case $`m_p`$ is even and its value at zero exceeds the sum of all other values, giving nonnegative real Fourier coefficients. The same proof applies to its restriction to a subgroup.

On the two special subgroups at three the averages are $`60/6=10`$ and $`(46+4)/2=25`$, respectively. On the other rotations use $`60/12=5`$. At seven use $`64/39`$ throughout. Expand each function on the indicated group and pull back the characters along the corresponding reduction homomorphism. This supplies a constant coefficient at least $`\mu`$ before subtraction, proving the claim. No surjectivity of any reduction homomorphism is needed.

## 2. A pair of polynomial families

Use the operator $`\mathcal T`$ of [`dyadic-packing.md`](dyadic-packing.md) §2 with $`n=8`$. Take polynomials $`B_j,D_j`$ for $`0\le j\le3`$, and $`B_4=D_4=0`$. Define
```math
\begin{aligned}
    A_j&=\mathcal T(B_j-B_{j+1}/2),&
    C_j&=\mathcal T(D_j-D_{j+1}/2),\\
    F_j&=\sum_{i=0}^j A_i,&
    G_j&=\sum_{i=0}^j C_i .
 \end{aligned}
```
Set $`\alpha=0.15`$. The certificate verifies, for each $`j`$,
```math
\begin{array}{rrl}
    B_j(x),D_j(x)&\ge0 & (x\ge0),\\
    F_j(x)+(\beta-\mu) G_j(x)&\le0 & (x\ge h_j/\alpha),\\
    F_j(x)+(\alpha x-h_j+\beta-\mu)G_j(x)&\le0 & (x\ge h_j/\alpha).
 \end{array}                                                       \tag{3}
```

For each $`j`$, sum over $`P\in M_j`$ the terms
```math
e^{-x}\big(A_j(x)+E_0(P) C_j(x)\big),\qquad x=H(P)/\alpha .
```
Sum these four series. The contribution of a nonzero point with last membership in $`M_j`$ is nonpositive by (2) and the two endpoint inequalities in (3), since the combined expression is linear in $`E_0(P)`$. The original side is therefore at most $`F_3(0)+(K-\mu)G_3(0)`$.

For the transformed side use Poisson summation termwise after expanding $`E_0`$ as above. For each character choose a vector $`z`$ representing it on $`L`$ by $`P\mapsto e^{2\pi\mathrm i P\cdot z}`$, in the real Euclidean space of the height pairing. Its restrictions to all $`M_j`$ use that same vector. Thus the corresponding dual sums have translated supports $`M_j^*-z`$, which are still nested. At any frequency first appearing for $`j=i`$, its combined polynomial, after the common Gaussian, character coefficient and covolume factors, is $`2^{-i}D_i`$ by telescoping. This is nonnegative. The terms without $`E_0`$ similarly have $`2^{-i}B_i`$. Keeping the latter terms at frequency zero gives
```math
\operatorname{covol}(L)\ \ge\
         \frac{(\pi\alpha)^8 B_0(0)}
                   {F_3(0)+(K-\mu)G_3(0)} .                       \tag{4}
```
Numerator and denominator here are positive.

## 3. Verification

Run with Python 3.10 or later, assertions enabled, and [`dyadic-packing.py`](../checks/dyadic-packing.py) alongside.

```bash
python3 -B dyadic-ternary.py
```

The arrays are integer coefficients in the normalized Laguerre basis up to degree 19, suggested by numerical linear programming. The verifier converts the polynomials to monomials and uses the exact Bernstein test in [`dyadic-packing.md`](dyadic-packing.md) §3. For the final inequality it starts with the negative of twice the second left side of (3), and adds $`2(h_j-\alpha x)G_j(x)`$ using the same positive scaling. The 16 polynomial tests together use 323 accepted subintervals. The exact comparison of (4) with $`\operatorname{covol}(L)<32\cdot28467/J_7`$ from [`dyadic-seventh.md`](dyadic-seventh.md) (6) gives (1).

The companion calculation is in [`dyadic-ternary.py`](../checks/dyadic-ternary.py).
