# Sharp coefficient growth for the origin of a Fourier-invariant pencil

Section 7 of [`incidence-character-pencil-exact.md`](incidence-character-pencil-exact.md) gives Fourier-invariant changes that preserve endpoint derivatives on individual rays but change a global leading coefficient. The sizes of their imprimitive coefficients matter. We give the exact growth threshold, including the effect of requiring integral values. At the threshold a single prime-power depth controls the entire discrepancy.

In particular **the square-root coefficient bound of [`pencil-reflection.md`](pencil-reflection.md) rules out this mechanism**. The rigidity proved here requires the specified endpoint agreements, and compares origins of two series. It does not evaluate an elliptic leading coefficient from the Mordell–Weil lattice.

## 1. Statement

Fix integers $`K\ge1,\ L\ge0,\ h\ge1`$. Use the determinant Fourier transform on vectors modulo $`p^k`$ with normalization $`p^{-k}`$. Consider changes $`b_{p^k}(v)`$ of a given set of local tables, satisfying the following requirements at each prime under consideration.

1. Every change is fixed by this Fourier transform, vanishes on primitive vectors and is identically zero for $`k\le h`$.
2. Uniformly in $`p,k`$, for some $`0\le\beta<1`$,
```math
\|b_{p^k}\|_\infty\le C p^{\beta k}.     \tag{1}
```
3. For each finite content exponent $`j\ge0`$, average $`b_{p^k}`$ on the $`p`$-adic vectors of exact content $`p^j`$ with normalized Haar measure. The series of these averages against $`p^{-ks}`$ has a zero of order at least $`K`$ at $`s=1`$ and $`L`$ at $`s=0`$. The order counts the value as the first condition. The averages converge analytically near both points by §2. Finite-depth changes preserving the same orders at every vector automatically satisfy this condition. At $`s=1`$ this implication also holds at infinite depth by (1).

Write
```math
\begin{split}
      m&=h+1\quad\text{in general},\\
      m&=\max(h+1,K+1)
         \quad\text{if the values }b_{p^k}(0)\text{ are integers},\\
      N&=m+2K+L,\qquad \beta_* =1-\frac1N,\qquad
                         a=m+K,\quad n=K+L .
 \end{split}                                                       \tag{2}
```
The integral version assumes integrality only at zero. The sharp examples below are integral on every vector.

Let $`A_p(u)`$ be the reference origin series at $`s=1+u`$. Require that these are holomorphic near zero, nonzero there, and $`A_p(u)=1+O(p^{-\epsilon_0})`$ for some $`\epsilon_0>0`$ on a common small disk. For instance both the original uncentered tables and the elliptic choice in the exact pencil note satisfy this at their good primes by Hasse. Finitely many omitted primes are allowed throughout. Put
```math
E_p(u)=\sum_{k\ge1} b_{p^k}(0)p^{-k(1+u)},\qquad
               Q(u)=\prod_p\left(1+\frac{E_p(u)}{A_p(u)}\right).    \tag{3}
```
Thus $`Q`$ compares the two origins, initially on the domain of convergence. For real-valued changes the following conclusions about arbitrary positive multipliers apply, and the formulas for the log also hold for complex changes using the specified local branches.

* If $`\beta<\beta_*`$, the quotient converges normally in a neighborhood of zero, is holomorphic and nonvanishing there after shrinking, and $`Q(0)=1`$.
* If $`\beta=\beta_*`$, put $`\tau_p=(-1)^n b_{p^N}(0)/p^{N-1}`$. These numbers are bounded, and near zero in $`\Re u>0`$
```math
\boxed{\displaystyle
      \log Q(u)= H_0(u)+
           \sum_p\frac{\tau_p}{p}\,p^{-au}(1-p^{-u})^n,}           \tag{4}
```
where $`H_0`$ is holomorphic across zero with $`H_0(0)=0`$. In particular if $`\tau_p\to\tau`$ then
```math
\lim_{u\downarrow0} Q(u)=\exp(\tau I_{a,n}),\quad
       I_{a,n}=\int_0^\infty e^{-at}(1-e^{-t})^n\frac{dt}t
             =-\sum_{j=0}^n(-1)^j\binom nj\log(a+j)>0 .            \tag{5}
```
  If $`\tau_p=\tau+O(p^{-\epsilon})`$ for some $`\epsilon>0`$, this is a holomorphic nonzero value after continuation. There are changes at critical growth for which the positive real limit fails to exist.
* Both thresholds are sharp, already for changes with finitely many modified depths at each prime, invariant under scalar units and satisfying the endpoint requirements on every individual vector. These examples can be used in the continued Poisson identity of §3 of the exact pencil note with the same domain of that identity.

The first conclusion also holds with the usual $`O_\epsilon(p^{(\beta+\epsilon)k})`$ convention below the threshold, by taking one sufficiently small $`\epsilon`$. Formula (4) at equality uses the stated uniform bound (1).

## 2. Averaging and the scaled power series

Fix $`p`$, and average each change under $`{\rm SL}_2(\mathbb Z_p)`$. The group is transitive on each content shell, since a primitive vector extends to a determinant-one basis. Averaging preserves (1), Fourier invariance and the value at zero. In particular only the radial averages need be considered in (3). Suppress $`p`$ from the notation and write their unique expansion in subgroup indicators as
```math
\bar b_{p^k}(v)=
                    \sum_{i+j=k} a_{ij}\mathbf1_{p^i\mid v},
                                \qquad i,j\ge0.
```
The coefficients are differences of consecutive shell values, hence $`|a_{ij}|\le2C p^{\beta(i+j)}`$. The normalized transform of the $`i`$-th indicator is $`p^{j-i}`$ times the $`j`$-th indicator by summation on the subgroup. Thus
```math
a_{ji}=p^{j-i}a_{ij},\qquad
                   a_{0j}=a_{j0}=0.
```
Here the last assertion follows from the primitive constraint and Fourier invariance. Take $`a_{00}=0`$.

Let
```math
D_p(X,Y)=\sum_{i,j\ge1}p^{-i}a_{ij} X^iY^j,\qquad
       r_p=p^{\beta-1},\qquad
       F_p(x,y)=D_p(p^{1-\beta}x,p^{-\beta}y).
```
The first series is symmetric. The coefficient of $`x^i y^j`$ in the second is $`a_{ij}p^{-\beta(i+j)}`$, bounded by $`2C`$. Hence $`F_p`$ is holomorphic on the open unit bidisk with uniform bounds on smaller closed bidisks.

Write $`z=p^{-s}`$. The difference between the series on the shells with content exponents $`i`$ and $`i-1`$ is $`z^i\sum_{j\ge1}a_{ij} z^j`$. For every fixed $`i`$ this is analytic on $`|z|<p^{1-\beta}`$, since
```math
|a_{ij}|=p^{i-j}|a_{ji}|
                              \le 2C p^{(1+\beta)i-(1-\beta)j}.
```
This proves the shell convergence assertion. By condition 3 each coefficient row of $`D_p`$, as a function of $`Y`$, vanishes to order at least $`K`$ at $`Y=1/p`$ and $`L`$ at $`Y=1`$. By symmetry the same holds in the column variable. Consequently on the unit bidisk $`F_p(x,y)`$ contains the factors
```math
(x-r_p/p)^K(x-r_p)^L(y-r_p)^K.                 \tag{6}
```
Indeed the zeros at $`X=1/p,1`$ and $`Y=1/p`$ all lie in the indicated scaled disks, so termwise differentiation on the corresponding compact subsets is allowed. Division by the linear factors in one variable preserves vanishing in the other, first away from the removed zeros and then by holomorphy. We have no need to evaluate the full bidisk series at $`Y=1`$.

On the diagonal one has
```math
f_p(t)=F_p(t,t)=\sum_{k\ge1} b_{p^k}(0)p^{-\beta k}t^k,
                      \qquad E_p(u)=f_p(r_p p^{-u}).               \tag{7}
```
In particular the factors in (6) give the **sum** $`K+L`$ of the orders at $`t=r_p`$. If the coefficients at zero through degree $`b-1`$ vanish then
```math
f_p(t)=t^b(t-r_p/p)^K(t-r_p)^n U_{p,b}(t).                 \tag{8}
```
For each fixed $`b`$ the holomorphic quotient $`U_{p,b}`$ is uniformly bounded on $`|t|\le1/2`$ for large $`p`$, as follows on $`|t|=3/4`$ from the uniform bounds and $`r_p\to0`$, then by the maximum principle. No lower bound on an individual Fourier coefficient has been used.

## 3. Integrality and the threshold

In general $`b=h+1`$ is available in (8). If the values at zero are integers, compare the coefficient at degree $`b`$ there. For all sufficiently large primes
```math
|b_{p^b}(0)|\ll p^{\beta b}(r_p/p)^K r_p^n
                       =p^{b-K-(b+2K+L)(1-\beta)} .
```
If $`b\le K`$ this goes to zero, forcing the coefficient to vanish. Inductively one can take $`b=m`$ of (2) for all large primes, proving the improved order. This argument explains why integrality at the origin alone suffices.

Taking $`t=r_p p^{-u}`$ in (8) with $`b=m`$ gives
```math
|E_p(u)|\ll p^{-N(1-\beta)+N\eta}\qquad(|u|\le\eta)      \tag{9}
```
for sufficiently small $`\eta>0`$. When $`\beta<\beta_*`$ choose $`\eta`$ with $`N(1-\beta-\eta)>1`$. Since $`E_p(0)=0`$ at every prime by (6), normal convergence of (3) proves the first assertion, including the finitely many exceptions by shrinking the disk.

Suppose $`\beta=\beta_*`$, so $`r_p=p^{-1/N}`$. By (8) and Cauchy estimates for the first $`N`$ Taylor coefficients of $`U_{p,m}`$, comparison at degree $`N`$ gives
```math
b_{p^N}(0)p^{1-N}=U_{p,m}(0)+O(r_p).
```
Indeed the degree-$`N`$ polynomial factor in (8) is monic and every lower coefficient is $`O(r_p)`$. Inserting this into (8) at $`t=r_p p^{-u}`$ gives
```math
E_p(u)=\frac{\tau_p}{p}\,p^{-au}(1-p^{-u})^n
                                      +O(p^{-1-\delta})             \tag{10}
```
for some $`\delta>0`$ on a fixed small disk. In detail, the polynomial factor is
$`p^{-1}p^{-mu}(p^{-u}-1/p)^K(p^{-u}-1)^n`$. The error from replacing the quotient by its constant is bounded by $`O(r_p p^\eta)`$ times $`O(p^{-1+N\eta})`$ on $`|u|\le\eta`$. Dropping $`1/p`$ in the $`K`$-th power costs $`O(p^{-2+N\eta})`$. Taking $`\eta`$ small proves the estimate. Every remainder is holomorphic and vanishes at zero. The corrections from dividing by $`A_p`$ and expanding the log about one are normally summable on a possibly smaller disk by (9) and the assumptions on $`A_p`$. For finitely many smaller primes use the local logarithm with value zero at zero. This proves (4).

## 4. The limiting multiplier

The total mass of the positive weights $`p^{-1}p^{-au}(1-p^{-u})^n`$, $`u>0`$ real, tends to $`I_{a,n}`$. In fact for $`\Re z>0`$ near zero, $`\sum_p p^{-1-z}=\log\zeta(1+z)+D(z)`$ with $`D`$ holomorphic across zero, by the absolutely summable terms of exponent two or higher. Expand $`(1-p^{-u})^n`$. The sum of the binomial coefficients with signs is zero since $`n\ge1`$, so the contributions of $`D(0)`$ and $`-\log u`$ cancel. The remaining value is the log sum in (5). This argument continues the mass holomorphically across zero, using the branch real on the positive axis. Removing finitely many primes has no effect on its limiting value. The integral formula follows by integrating differences of exponentials over $`dt/t`$. Its integrand is positive and integrable at both ends.

Each individual weight tends to zero. Thus $`\tau_p\to\tau`$ implies (5) by discarding finitely many primes and bounding the difference on the remainder. If $`\tau_p-\tau=O(p^{-\epsilon})`$, the additional sum converges normally in a full disk about zero, proving the stronger assertion. In particular the little-oh condition $`b_{p^N}(0)=o(p^{N-1})`$ already gives real limit one at the critical exponent.

## 5. Sharp examples with arbitrary endpoint orders

Use $`m`$ of (2). For each sufficiently large $`p`$ put
```math
\Phi_m(v)=\mathbf1_{p^{\lfloor m/2\rfloor}\mid v_1}
             \mathbf1_{p^{\lceil m/2\rceil}\mid v_2}
                                 \qquad(v\bmod p^m).
```
Its supporting subgroup is self-annihilating for the determinant pairing and has cardinality $`p^m`$, so $`\Phi_m`$ is Fourier invariant. It is supported on imprimitive vectors because $`m\ge2`$. Write
```math
(1-pX)^K(1-pY)^K(1-X)^L(1-Y)^L
                             =\sum_{i,j\ge0}c_{ij}X^iY^j .
```
Take any bounded real sequence $`\lambda_p`$ and use
```math
\boxed{\displaystyle
    b_{p^k}(v)=(-1)^K\lambda_p p^{m-K-1}
         \sum_{\substack{i,j\ge0\\m+i+j=k}}p^i c_{ij}\,
                        \mathbf1_{p^i\mid v}\Phi_m(v/p^i).}         \tag{11}
```
The argument of $`\Phi_m`$ is used only when the indicator is one. Take zero changes at all other primes. This preserves every depth through $`h`$. With $`m\ge K+1`$ and integer $`\lambda_p`$ the changes are integral.

The normalized transform of $`\mathbf1_{p^i\mid v}\Phi_m(v/p^i)`$ modulo $`p^{m+i+j}`$ is $`p^{j-i}\mathbf1_{p^j\mid v}\Phi_m(v/p^j)`$. This follows by summing over the $`p^{2j}`$ lifts of the vector at depth $`m`$, forcing dual divisibility by $`p^j`$ and leaving the level $`m`$ transform. Hence symmetry of $`c_{ij}`$ proves invariance. The tables are scalar-unit invariant and zero on primitive vectors. For any fixed $`v`$ the generating polynomial of its changes is a sum over $`i`$ of multiples of $`z^{m+i}\sum_j c_{ij}z^j`$, $`z=p^{-s}`$, each divisible by $`(1-pz)^K(1-z)^L`$. This proves the pointwise endpoint assertions.

For the growth estimate write $`i=A+B,\ j=D+F`$ where $`A,D\le K`$ come from the factors with $`p`$, and $`B,F\le L`$ from the others. A corresponding term in (11) is $`O(p^e)`$ with
```math
e=m-K-1+i+A+D,\qquad k-e=K+1-A+F\ge1+F .
```
Since $`k\le N+F`$, this gives $`e\le(1-1/N)k`$. Thus the critical growth bound holds. In the strip $`\Re s\ge1/2`$ the same term multiplied by $`p^{-ks}`$ has exponent
```math
e-k/2=m/2-K-1+(i-j)/2+A+D
                     \le m/2-1+i ,
```
since $`A+D\le K+(i+j)/2`$. If the term is nonzero, the content exponent is at least $`\lfloor m/2\rfloor+i`$. Hence at finite content exponent $`l`$ the local series changes by $`O(p^l)`$ there. These are exactly the individual and imprimitive bounds needed for the extension of (7) of the exact pencil note, as checked in §7 there.

Finally direct evaluation at $`v=0`$ gives
```math
E_p(u)=\frac{\lambda_p}{p}p^{-au}(1-p^{-u})^n
                           (1-p^{u-1})^K(1-p^{-1-u})^L.            \tag{12}
```
Its log quotient therefore obeys (4) with $`\lambda_p`$ in place of $`\tau_p`$, since replacing the two final factors by one costs a normally summable error vanishing at zero. Equivalently the coefficient at depth $`N`$ gives $`\tau_p=\lambda_p+O(1/p)`$. Taking $`\lambda_p=1`$ produces a multiplier strictly larger than one, also in the integral case. Taking a real constant permits any positive multiplier. This establishes sharpness.

For a nonconvergent example start with $`M_1>2`$, put $`M_{j+1}=M_j^5`$, and take $`\lambda_p`$ alternately zero and one on the blocks $`M_j\le\log p<M_{j+1}`$. At $`u_j=M_j^{-3}`$, the total weight from $`\log p<M_j`$ is $`O((M_j+1)M_j^{-2n})`$, by comparison with the ordinary harmonic sum. The weight from $`\log p\ge M_{j+1}`$ is $`O_a(M_j^3e^{-aM_j^2})`$, by comparison with $`\sum_{l\ge\exp M_{j+1}} l^{-1-au_j}`$. Thus almost all the mass lies in the current block. The two subsequences of quotients tend to $`1`$ and $`\exp(I_{a,n})`$. The individual endpoint agreements persist for this example.

For illustration, if $`h=1,K=1,L=0`$, the threshold in both versions is $`3/4`$ and the multiplier in (12) for $`\lambda_p=1`$ is $`4/3`$ in the limit. Preserving also the value at $`s=0`$ raises the threshold to $`4/5`$ and changes that limit to $`16/15`$. For $`h=1,K=2,L=0`$, the unrestricted threshold is $`5/6`$ and the integral one is $`6/7`$. These statements concern choices of local tables. They do not assert ambiguity of the leading coefficient of a fixed elliptic $`L`$-function.

The companion [`incidence-character-pencil-growth-check.py`](../checks/incidence-character-pencil-growth-check.py) checks 288 finite tables by exact rational arithmetic, including transformed subgroup coefficients, endpoint derivatives, the single-depth formula and the growth exponents. It also checks 77 Fourier targets by direct summation with cyclotomic reduction, and the two example multipliers $`4/3,16/15`$. These tests concern the finite identities and numerical constants only.
