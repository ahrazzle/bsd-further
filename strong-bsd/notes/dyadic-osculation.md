# A common-zero bound in the split case

With the notation of [`dyadic-ordinary.md`](dyadic-ordinary.md) and [`dyadic-fifth.md`](dyadic-fifth.md),
```math
\boxed{\qquad a\ge40,\qquad \ell\equiv17\bmod32
                       \quad\Longrightarrow\quad \ell\nmid J_a .\qquad} \tag{1}
```
This uses both vanishing frequencies. The range $`a\ge42`$ follows with no additional computation. For $`a=40,41`$, [`dyadic-osculation.py`](../checks/dyadic-osculation.py) and [`dyadic-osculation.cc`](../checks/dyadic-osculation.cc) verify a rank assertion on truncated cusp expansions. The only earlier Python file used by this check is [`dyadic-uniform.py`](../checks/dyadic-uniform.py).

## 1. Two rational functions

Suppose $`\ell\mid J_a`$ is prime in the class $`17\bmod32`$, so $`b=16`$ and $`\ell\ge241`$ by [`dyadic-thirty-two.md`](dyadic-thirty-two.md). Use the full frame curve $`\mathcal C_b`$ and the functions
```math
F=F_\xi,\qquad G=F_{\xi^{-1}}
```
of [`dyadic-ordinary.md`](dyadic-ordinary.md) §3, with the vanishing pair chosen there. By §4 of that note, $`F,G`$ have at least $`b^2 2^{a-4}`$ distinct common ordinary zeros over all components. In fact all the changes of frame and the Fricke operation in that argument preserve simultaneous vanishing, allowing an exchange of the two functions.

On each component the only possible poles of $`F,G`$ are supersingular, of order at most $`\ell`$. Moreover their differentials have pole orders at most two. To see this, first on the original curve the identity of meromorphic differentials is
```math
dF_\ell=\left(f-a_\ell f^\ell/A^2\right)\frac{dq}q,
                                                                    \tag{2}
```
where the notation on the right means the differential corresponding to that weight-two meromorphic form, and $`A`$ is the Hasse invariant. The identity follows by differentiating (4) of [`dyadic-ordinary.md`](dyadic-ordinary.md) and applying $`a_{\ell j}\equiv a_\ell a_j\bmod\ell`$. This proves equality by the expansion principle. Pull back (2) along each of the leaf quotients. The common Hasse divisor on the full frame curve has simple zeros: it has degree $`(\ell-1)\mu/12`$ on a component by [`dyadic-ordinary.md`](dyadic-ordinary.md) §3 and the number of supersingular frames there is exactly that degree. The latter count follows from the usual supersingular mass formula $`\sum 1/|{\rm Aut}|=(\ell-1)/24`$ used in [`dyadic-uniform.md`](dyadic-uniform.md), since the number of choices of level and frame with fixed Weil pairing is $`2\mu`$, with free automorphism action. The quotient isogenies identify the Hasse divisors as in [`dyadic-ordinary.md`](dyadic-ordinary.md). This proves the assertions about the poles, using no separability assumption on $`F,G`$.

In particular at a supersingular point with parameter $`z`$,
```math
F=\alpha z^{-\ell}+F_0,\qquad
                 G=\beta z^{-\ell}+G_0,                             \tag{3}
```
where $`F_0,G_0`$ have poles of order at most one. Indeed coefficients at orders $`2,\ldots,\ell-1`$ would contribute poles of orders at least three to the corresponding differentials.

## 2. Determinant estimate in characteristic $`\ell`$

Take a finite downward-closed set of monomials in two variables $`X,Y`$, of maximum total degree $`d`$, including the constant monomial. Let $`t`$ be the number of nonconstant monomials and assume $`t<\ell`$. In local coordinates form the Wronskian of the $`t`$ nonconstant monomials evaluated at $`F,G`$, using ordinary derivatives of orders zero through $`t-1`$. Write $`M=t(t-1)/2`$. This determinant times $`(dz)^M`$ defines a meromorphic $`M`$-fold tensor of differentials: the derivative columns transform by a triangular change with the chain-rule powers on the diagonal. We will verify nonvanishing on every component explicitly.

For the order estimates let $`\mathcal V(X,Y)`$ be the column of all selected monomials, starting with one. The determinant in question is equivalently the determinant of the $`t+1`$ columns
```math
\mathcal V(0,0),\ \mathcal V(F,G),\
         \partial_z\mathcal V(F,G),\ldots,\partial_z^{t-1}\mathcal V(F,G).
```
At a common zero, using a parameter vanishing there, the first column is congruent modulo $`z^t`$ to
```math
\sum_{j=0}^{t-1}\frac{(-z)^j}{j!}
                       \partial_z^j\mathcal V(F,G)
```
by the binomial formula on the Taylor coefficients. All denominators are units. Thus each such zero contributes at least $`t`$ to the divisor.

At a supersingular point translate the polynomial variables as in (3). Translation on this set of monomials is unit triangular in degree order. The translation matrix by $`(\alpha z^{-\ell},\beta z^{-\ell})`$ has zero derivative in characteristic $`\ell`$. Applying its inverse to all columns leaves the determinant unchanged, replaces the first column by $`\mathcal V(-\alpha z^{-\ell},-\beta z^{-\ell})`$, and replaces $`F,G`$ in the other columns by $`F_0,G_0`$. The first column costs at most $`d\ell`$ in pole order. In every minor obtained by deleting that column and one row the functions have pole order at most $`d`$. Extracting the common factor $`z^{-d}`$ from these functions multiplies the determinant of their regular parts by $`z^{-dt}`$, by the triangular Leibniz formula on derivative columns. The total pole order is therefore at most $`d\ell+dt`$.

The canonical degree on each component is at most $`\mu/6`$ by the Hodge bundle calculation in [`dyadic-ordinary.md`](dyadic-ordinary.md) §3. Consequently if the Wronskian is nonzero on every component we have
```math
\boxed{\quad
             2^{a-4}t\le1560\big((\ell-1)(d\ell+dt)+t(t-1)\big).
             \quad}                                                 \tag{4}
```
Indeed sum the bound on the zeros of a meromorphic $`M`$-fold differential over the $`b/2`$ components, using the supersingular count above. The constant is $`(b/2)\mu/(12 b^2)=1560`$. This argument uses only the displayed local determinant identities and the indicated degree and mass inputs.

## 3. Leading orders at the cusp

In each component the two expansions at a suitable Tate cusp, after omitting a common nonzero factor $`16`$ and possibly exchanging $`F,G`$, are
```math
\sum_{j\ge0,\ \ell\nmid 16j+u}
                       \frac{a_{16j+u}}{16j+u}\,z^{16j+u},
           \qquad
                  \sum_{j\ge0,\ \ell\nmid 16j+v}
                       \frac{a_{16j+v}}{16j+v}\,z^{16j+v},            \tag{5}
```
where $`(u,v)=(1,15)`$ or $`(3,13)`$. This is the cusp calculation in [`dyadic-ordinary.md`](dyadic-ordinary.md) §3: modulo eight every odd residue is one of $`\pm1,\pm3`$, and multiplying by a square realizes the desired choice modulo sixteen. Here $`z`$ is the sixteenth root of the original Tate parameter. It is a cusp parameter since the width with full level sixteen at that cusp is sixteen. When an exchange is required we choose the corresponding monomial set in the exchanged variables on that component, keeping $`t,d`$ unchanged.

In characteristic $`\ell`$, a list with distinct leading orders modulo $`\ell`$ has nonzero Wronskian for the indicated derivatives. Indeed the expected leading determinant is the product of leading coefficients times the Vandermonde determinant on these orders, using the monic falling factorials. This also works after a constant invertible change of the list.

Take $`d=16`$ and the set $`X^iY^j`$ with $`0\le i<13,\ j\ge0,\ i+j\le16`$, giving $`t=142`$. The leading orders are $`ui+vj`$, since $`a_1,a_3,a_{13},a_{15}=1,-2,-3,6`$, respectively. They are distinct by coprimality of $`u,v`$ and $`i<v`$, and all at most $`240<\ell`$. Thus (4) holds. But by [`dyadic-reach.md`](dyadic-reach.md) and [`dyadic-fifth.md`](dyadic-fifth.md) we have
```math
\ell<U(a)=\big((2379/1640)(1.965a+53)\big)^2
                                                  \qquad(a\ge29).
```
At $`a=42`$ the right side of (4), even with $`U(42)`$ in place of $`\ell`$, is strictly less than the left side. The majorant is a polynomial in $`U(a)`$ with positive coefficients and degree two, so thereafter grows by a factor at most $`(43/42)^4<2`$ per step. This proves (1) from $`a=42`$ onward.

## 4. The last two levels

For $`a=40,41`$ test (4) first with the same monomial set for every prime in range. For any candidate left over take all monomials of degree at most $`d`$, so $`t=d(d+3)/2`$. Choose the first $`d`$ in $`24,32,40,48,56,64`$ which contradicts (4). When both levels require a check at a prime, the larger degree suffices to check independence of both lists.

We check that the nonconstant monomials in (5) have independent expansions modulo $`z^{16L}`$, where $`L=\lfloor t/16\rfloor+16`$ at the selected degree. Every remaining prime exceeds $`19000`$ and $`16L\le2400`$. Thus Gaussian elimination over $`\mathbb F_\ell`$ gives a basis with distinct leading orders below $`\ell`$, proving the required Wronskian nonvanishing. In particular we do not infer this from independence over the constant field alone.

Build and run with assertions enabled, Python 3.10 or later, and [`dyadic-uniform.py`](../checks/dyadic-uniform.py) alongside.

```bash
g++ -std=c++17 -O3 -Wall -Wextra dyadic-osculation.cc -o dyadic-osculation
python3 -B dyadic-osculation.py ./dyadic-osculation
```

The Python program uses exact fractions and trial division, and supplies the Fourier coefficients computed as in [`dyadic-uniform.md`](dyadic-uniform.md). The helper splits monomials by exponent modulo sixteen, computing ordinary truncated products of the remaining series in $`z^{16}`$ after the leading powers are removed. For each of the two cusp choices it checks full rank in the direct sum of the sixteen blocks by pivot elimination. All arithmetic of coefficients is modulo the candidate prime. Delayed reductions in a product or an elimination entry use at most $`250`$ terms of size below $`50000^2`$, within signed 64-bit range. The check covers $`108`$ primes, with counts $`29,28,15,12,16,8`$ in increasing order of the selected degree. Hence (4) excludes every remaining case at the two levels and proves (1).
