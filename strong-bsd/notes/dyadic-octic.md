# A rank-five formula over the octic field of a root of $`-2`$

Put $`E:y^2+y=x^3+x^2-2x,\ A=E^{(-1)}`$. Use the hypotheses and notation of [`dyadic-reflection.md`](dyadic-reflection.md) and the result over the quartic field in [`dyadic-quartic.md`](dyadic-quartic.md). We obtain, with $`t^8=-2`$,
```math
\boxed{\quad J_4=s_4=1,\qquad
       \Delta_A(\mathbb Q(t))=\#\mathrm{Ш}(A/\mathbb Q(t))=1.\quad}       \tag{1}
```
For $`E`$ over the same octic field the analytic and arithmetic ranks are also five. The leading expression equals $`\Delta_E(\mathbb Q)`$, and restriction identifies Sha with the rational group. The rational rank-two leading-term problem persists.

We use the mean of the primitive Rankin derivatives to control the area of a rank-two lattice. Any nontrivial index forces a point short enough to be ruled out by a finite calculation over the quartic field.

## 1. The octic field

Fix $`t_0=2^{1/8}e^{i\pi/8},\ \zeta=e^{i\pi/4},\ K=\mathbb Q(i)`$. Then
```math
H_4=K(t_0),\qquad B_4=\mathbb Q(t)
                   \quad\text{for some }t=\zeta^j t_0 .
```
Indeed $`\mathbb Q(t_0^2)`$ is a quartic subfield of $`H_3=K(t_0^2)`$ by the quartic calculation. Its quadratic extensions by $`t_0`$ and by $`i`$ are distinct, since $`t_0^2`$ has odd valuation at the unique dyadic prime and $`-1`$ is a unit there. Thus $`K(t_0)`$ has degree eight over $`K`$, and contains $`\zeta=(1+i)/\sqrt2`$.

Let $`\rho`$ fix $`K`$ and send $`t_0`$ to $`\zeta^{-1}t_0`$. Then $`\rho\zeta=-\zeta`$, $`\rho^2 t_0=i t_0`$, and $`\rho`$ has order eight. Complex conjugation $`c`$ inverts $`\rho`$ since $`c\rho`$ fixes $`t_0`$ and negates $`i`$. As in the quartic case, no odd prime ramifies and all odd rational principal ideals have trivial Artin symbol. This proves the assertion about $`H_4`$. With $`\sigma=\sigma_4`$ any generator in the specified CM construction, $`d=\sigma^{-1}c`$ sends $`t_0`$ to $`\zeta^b t_0`$ for even $`b`$ and sends $`\zeta`$ to $`\zeta^3`$. Choose $`2j\equiv-b\bmod8`$. Then $`t`$ is fixed by $`d`$, giving the claim by degree. With $`s=t^2`$ we have $`B_3=\mathbb Q(s)`$, $`s^4=-2`$, and $`\epsilon=\sigma^4`$ negates $`t`$.

## 2. Area from two columns

Use $`H(P)=B_{\rm abs}(P,P)`$, and put
```math
L=\ker(1+\epsilon:E(B_4)\longrightarrow E(B_3)),\qquad
  \Lambda=(1-\epsilon)E(B_4)/2 .
```
Both have rank two, and $`\Lambda/L`$ is killed by two. By the trace relation in [`dyadic-tower.md`](dyadic-tower.md) and the columns in (5) of the reflection note, put
```math
\begin{split}
     Y^-&=Y_4+Y_3+\tfrac12Y_2,\qquad
     C=\sigma^2Y^-,\qquad D=(\sigma-\sigma^{-1})Y^-,\\
     [\Lambda:\mathbb Z C+\mathbb Z D]&=J_4 .
 \end{split}
```
The difference in $`D`$ kills $`Y_2`$, so $`D,2C\in L`$. Their span has index at least $`J_4`$ in $`L`$, since that index times $`[\Lambda:L]`$ is $`2J_4`$ and $`J_4`$ is odd. Moreover $`H(D)=2H(C)`$, as the inverse of $`\sigma^2`$ on the primitive space is $`-\sigma^2`$, making its pairing with the identity skew. Thus the area of $`L`$ is at most $`2\sqrt2 H(C)/J_4`$.

A rank-two lattice of area $`S`$ has a nonzero vector of squared length at most $`2S/\sqrt3`$. Indeed take a shortest vector, extend it to a basis and reduce the parallel component of the second vector to at most half the first length. If $`J_4>1`$ then $`J_4\ge7`$ by the congruence modulo eight in (1) of the reflection note. It suffices to prove
```math
H(C)<2,\qquad H(Q)>1\quad(0\ne Q\in L),          \tag{2}
```
since $`8\sqrt{2/3}/7<1`$.

## 3. A rational character average

For the four primitive characters $`\chi`$ of $`\langle\sigma\rangle`$, write $`L_\chi=L(E/K,\chi,\cdot)`$. The orthogonal character projections of $`Y^-`$ are $`P_\chi/8`$ with the notation of the reflection note. By (8) there,
```math
H(C)=\frac1{64}\sum_\chi H_\chi
             =\frac{1}{4\mathcal A_E}\sum_\chi L_\chi'(1).        \tag{3}
```
Here $`\mathcal A_E>9`$ by §3 of the quartic calculation.

The calculation of (4)–(5) in the quartic note applies with conductor $`16\mathbb Z[i]`$, so the induced representation has conductor $`4\cdot16^2`$. Exactness at two follows as there using $`1+8i`$ and $`1+8+8i`$. Averaging the four characters gives values $`1,-1,0`$ on the identity, the element of order two and all other elements, respectively. In the slope coordinates of the tower note these first two classes have slopes $`0,8\bmod16`$. Thus the primitive mean of the derivatives is
```math
\begin{split}
    \frac14\sum_\chi L_\chi'(1)
        &=4\sum_{n\ {\rm odd}}\frac{c_n}n
                       K_0\left(\frac{\pi\sqrt n}{8\sqrt{389}}\right),\\
    c_n&=\sum_{\substack{d^2u=n\\(d,2\cdot389)=1}}
                     d\chi_{-4}(d)a_u b_u,\\
    b_u&=\sum_{\substack{x>0\ {\rm odd},\;y\in8\mathbb Z\\x^2+y^2=u}}
                       (-1)^{y/8}.
 \end{split}                                                       \tag{4}
```
The $`a_u`$ are the newform coefficients of $`E`$. The mean $`b_u`$ can lose multiplicativity. In particular a zero at a prime alone is insufficient to skip its trace. The interval program [`dyadic-octic.cc`](../checks/dyadic-octic.cc) checks every possible multiple before skipping a large prime. It uses 2,274 prime traces and 4,491 nonzero terms to bound the sum through $`2^{17}`$ strictly between 15 and 16.

For $`2^{17}<n\le2^{20}`$ group terms by
```math
k=\left\lfloor\frac{3.14\sqrt n}{8\sqrt{389}}\right\rfloor,
    \qquad S_k=\sum_{\substack{n=d^2u\ {\rm in\ this\ group}\\(d,2\cdot389)=1}}
                          |b_u|\,d_2(u),
```
where $`d_2`$ counts divisors. We have $`7\le k\le20`$ and $`\sum S_k=388635`$. Since $`|a_u|\le d_2(u)\sqrt u`$, $`K_0`$ here is at most $`e^{-k}`$, and $`1/\sqrt n\le314/(8\cdot1970 k)`$, the absolute contribution is at most
```math
\sum_k \frac{4\cdot314 S_k}{8\cdot1970 k}\,2.71^{-k}
                        <\tfrac12 .
```
Beyond $`2^{20}`$ the same divisor bound as in §3 of the quartic note gives blocks bounded by
```math
8\cdot1024\cdot 2^{j/2}(16+j)^3 e^{-20\cdot2^{j/2}},
                   \qquad j\ge0 .
```
The ratio is below $`1/100`$ and the total is below $`1/10`$. Equation (3) now gives $`H(C)<2`$.

## 4. Short vectors over the quartic subfield

Let $`0\ne Q\in L`$. Then $`x=x(Q)\in B_3`$ and $`2y(Q)+1\in tB_3`$. With $`f(X)=4X^3+4X^2-8X+1`$, the element $`f(x)/s`$ is a square in $`B_3`$.

The ring of integers of $`B_3`$ is $`R=\mathbb Z[s]`$, by Eisenstein at two and the polynomial discriminant $`2^{11}`$. Its ideal class group is trivial. Indeed the Minkowski bound $`(4/\pi)^2(24/256)\sqrt{2048}`$ is less than seven. Above two the prime is generated by $`s`$. The primes of norm three are generated by $`s\pm1`$, from reduction of $`X^4+2`$ at three and their norms. There is no root at five. This accounts for all prime ideals of norm below seven.

Write $`x=u/v`$ with coprime $`u,v\in R`$, and for the embeddings $`s\mapsto\pm2^{1/4}e^{i\pi/4}`$ put $`M_\pm=\max(|u_\pm|,|v_\pm|)`$. These embeddings represent the two conjugate pairs. Thus $`h(x)=\tfrac12\log(M_+M_-)`$. The duplication polynomials of §4 of the quartic note again have no common prime factor, since $`B_4`$ is unramified at 389. Applying the two polynomial identities at each embedding gives the same lower bound
```math
H(Q)\ge h(x)-(\log5)/3 .
```
Suppose $`H(Q)\le1`$. Then $`M_+M_-\le e^2 5^{2/3}<22`$.

The unit $`\eta=s^3-s^2+1`$ satisfies $`\eta(s)\eta(-s)=-1`$. Its two absolute values are $`U,U^{-1}`$ with $`U>1`$ and $`(U+U^{-1})^2=8+4\sqrt2<16`$. By multiplying both coordinates by a common power of this unit we may arrange $`U^{-1}\le M_+/M_-\le U`$. Consequently $`(M_+^2+M_-^2)/2<44`$. Each coordinate $`z=a+bs+cs^2+ds^3`$ satisfies
```math
\begin{split}
       (|z_+|^2+|z_-|^2)/2&=a^2+2c^2+\sqrt2(b^2+2d^2)<44,\\
           |N(z)|&=(a^2-2c^2+4bd)^2+2(2ac-b^2+2d^2)^2<22^2 .
 \end{split}
```
Replace $`\sqrt2`$ in the first inequality by $`7/5`$ and allow equality in both. There are 1,553 vectors. Choose the common sign to give $`v`$ a positive first nonzero coefficient, leaving 1,205,128 ordered pairs.

For any pair from $`Q`$ we have the integral square
```math
s(4u^3v+4u^2v^2-8uv^3+v^4)
                 =(sv^2)^2 f(x)/s .
```
An element of $`R`$ which is a square in $`B_3`$ has its square root in $`R`$ by integral closedness. Reduce at $`(p,s-r)`$ for odd primes $`p`$ and roots $`r^4=-2\bmod p`$, in increasing lexicographic order on $`p,0\le r<p`$. Allow zero as a square. After 10 such tests there are 4,526 pairs, after 20 there are two and after 23, ending at $`(107,41)`$, there are none. The exact check [`dyadic-octic.py`](../checks/dyadic-octic.py) replays this exclusion and the tail bounds in §3.

This proves (2) and hence $`J_4=1`$. The divisibility $`s_4\mid J_4`$, vanishing at two, and both relative leading expressions in the reflection note now give (1) and the claims for $`E`$ by the quartic result.
