# A class number ratio from relaxed three-descent

Proof attempt pending review. Keep the transitivity and component hypotheses of [`cassels-lines.md`](cassels-lines.md). The fields $`L,L'`$ come from the nonzero points and nonzero covectors of $`V=A[3]`$. The maps $`\rho,\sigma`$ are extension and norm along incidence. They act on field elements as well as on ideals. Write $`h,h'`$ for the two ordinary class numbers.

Let $`U,U'`$ be the unit groups modulo torsion. Define
```math
k=\log_3[U':\rho U],\qquad k'=\log_3[U:\sigma U'].
```
Then
```math
k+k'=2,\qquad h'/h=3^{k-1}.                                     \tag{1}
```
More precisely, with $`C,C'`$ the odd-under-negation three-primary class groups as before, let $`R(A)`$ be the relaxed Selmer group obtained by dropping the local condition at three. There is a short exact sequence
```math
0\longrightarrow\ker(U/3\to U'/3)\longrightarrow R(A)
    \xrightarrow{\ d\ }\ker(\rho:C\to C')\longrightarrow 0.          \tag{2}
```
The map $`d`$ takes the ideal cube root of the descent scalar. There is the corresponding sequence for $`A_{-3}`$ with the fields interchanged. In the example $`D=15121`$ I find $`k=2`$ and therefore $`h'=3h`$ without having to certify either absolute class number.

## 1. The integral compositions

Denote negation on the respective fields by $`\tau`$. On either free unit group and either full class group the composite from the starting field back to itself is
```math
2-\tau .
```
Indeed the matrix of double incidence is three on the diagonal, zero at the opposite point and one elsewhere. It is $`2-\tau`$ plus the all-ones matrix, and the last term is extension of a rational norm. This vanishes on both groups, with additive notation. In particular the maps induce isomorphisms on the class groups at every prime other than three since $`(2+\tau)(2-\tau)=3`$. At three the plus parts are isomorphic too. Thus $`h'/h=|C'|/|C|`$.

Complex conjugation on $`V`$ has eigenvalues $`1,-1`$. Each octic field has two real embeddings and three conjugate pairs, and each quartic fixed field has two real embeddings and one conjugate pair. Hence the free units have rank four with plus and minus ranks two each. Their only torsion before the quotient is $`\{\pm1\}`$. The composites on units have determinant nine and cokernel killed by three. This proves the first equality of (1). It also shows the kernel of $`\rho`$ on $`U/3`$ is in the minus space and has dimension $`k`$, and similarly on the other side.

## 2. Lifting ideal classes by using both twists

Let $`\mathcal V(L)\subset L^\times/L^{\times3}`$ consist of classes with valuations divisible by three everywhere. There is an elementary exact sequence
```math
0\to U/3\to\mathcal V(L)\to\operatorname{Cl}(L)[3]\to0.
```
The last map sends $`z`$ to the class of $`I`$ where $`(z)=I^3`$. It commutes with incidence, since norm and extension for elements agree with those for principal ideals.

In the scalar description,
```math
R(A)=\ker\big(\mathcal V(L)^-\to\mathcal V(L')^-\big).
```
Indeed the arrow on scalar classes is the product over incident points by Shapiro and Kummer. The global kernel and local injectivity are proved in [`cassels-lines.md`](cassels-lines.md) §2. Away from three, unramifiedness on the scalar side means precisely that the valuations are multiples of three. At the unique prime over three, negation fixes the valuation, so oddness already gives the required multiple. This proves exactness in (2) except possibly at the right. The target is killed by three by the composition on $`C`$.

Set $`t=\dim T(A)`$ for the strict dimension. By (1) of that note,
```math
|C'/\rho C|=3^t,\qquad \dim\ker(\rho:C\to C')=t-\log_3(h'/h).
```
On the other hand $`\dim R(A)=t+1`$. In detail, the image of $`R(A)`$ in $`H^1(\mathbb Q_3,V)`$ is its own annihilator by Poitou–Tate for the strict and relaxed conditions, since the other local conditions are self-dual. The local space has dimension two, and the kernel is the strict group.

The possible failure of surjectivity in (2) therefore has dimension
```math
k-1-\log_3(h'/h).
```
For the companion the corresponding dimension is $`k'-1+\log_3(h'/h)`$. Both are nonnegative and their sum is zero. This proves both remaining assertions. In particular the two applications of local duality give the class number ratio without using a residue formula for either field.

For comparison the fields have the same Dedekind zeta function. The incidence matrix is invertible over the rationals by the double incidence calculation on the full permutation modules. This identifies the representations, including their inertia invariants. The ratio in (1) agrees with the archimedean determinant calculation. With the Euclidean metric on all eight embeddings, the incidence map on the conjugation-fixed hyperplane of logarithms orthogonal to constants has singular values $`1,1,\sqrt3,\sqrt3`$. The two signatures coincide, so passage from covolumes to ordinary regulators has the same factor on each side. Hence the regulator ratio $`R_{L'}/R_L`$ is $`3^{1-k}`$.

## 3. Explicit units and an ideal of order three

For $`A=E_{15121}`$, let $`\alpha_1,\alpha_2`$ be the two strict representatives of [`cassels-three.gp`](../checks/cassels-three.gp). Both ideals $`I_i`$ defined by $`(\alpha_i)=I_i^3`$ are principal. To check this run

```bash
gp -f -q -s 240000000 cassels-units.gp
```

The script first checks the two descent certificates. It computes a reduced polynomial for the point field and checks the image of the original generator. PARI's class group algorithm supplies candidate generators $`\gamma_i`$ for the ideals in the form of products of powers of small field elements. For each generator the program factors the individual principal ideals, keys the prime ideals by Hermite normal form and adds the exponents with multiplicity. It checks equality with the specified cube root ideal including vanishing at every extra prime. In a fresh run there were 586 factors in each product and respectively 515 and 516 prime ideals to compare. These counts can change with the relation search. Only the product identities are needed. The computation makes no use of an upper bound for a class group.

Now $`\alpha_i/\gamma_i^3`$ are units with independent images modulo cubes by the residue tests in the original script. They are killed by the incidence map on units modulo cubes by the line tests, since a cube root of a unit in the field is a unit. Thus $`k\ge2`$, forcing $`k=2,\ k'=0`$ and
```math
h'=3h,\qquad R_{L'}=R_L/3 .
```
This is consistent with the conditional absolute outputs of [`cassels-companion.md`](cassels-companion.md).

In particular the entire kernel on units in (2) is strict. The relaxed scalar $`z`$ of [`cassels-lines.gp`](../checks/cassels-lines.gp) is not strict, and therefore the cube root $`I`$ of $`(z)`$ has exact class order three. Its norm is $`5^2\cdot1174407036323`$. The kernel of $`\rho`$ on $`C`$ is the direct sum, as a vector space, of the line generated by this class and the image of $`T(A)`$ under $`d`$. The latter image has dimension $`\dim\mathrm{Ш}(A)[3]-2`$. Thus showing the indicated ideal class exhausts the kernel would suffice for the upper bound on three-torsion.

On $`B=A_{-3}`$ the kernel on units is zero and the rational points hit the local Kummer line by [`cassels-companion.md`](cassels-companion.md). Consequently
```math
\operatorname{Sel}_3(B)\simeq \ker\sigma
                              \ \subseteq\ C'[3].
```
Here the source of $`\sigma`$ is $`C'`$. There are at least two independent elements in this kernel coming from rational points. In particular $`9\mid h'`$ and $`3\mid h`$. These statements alone give no upper bound on either class number.

The companion calculation is in [`cassels-units.gp`](../checks/cassels-units.gp).
