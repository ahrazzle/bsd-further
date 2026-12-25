# A point and a dual row at every odd prime

**Research draft, 20 December 2026.** This note treats points and dual rows. It includes the finite incidence calculation and an arithmetic criterion. Applying the criterion requires unit and class group information beyond those tests. The note has no Lean verification or external review.

Use $`E:y^2=x(x-10)(x-17)`$, $`V=E[\ell]`$ for an arbitrary odd prime $`\ell`$, and $`k=\mathbb F_\ell`$. The full image on $`V`$ is $`\operatorname{GL}_2(k)`$, and the decomposition group at $`\ell`$ contains a scalar $`bI`$ with $`b\ne1`$, by §§1–3 of [`incidence-character-pencil-modular-class-field.md`](incidence-character-pencil-modular-class-field.md). We use the local Kummer and reduction facts proved there. Write $`\mathcal X=\operatorname{Sha}(E/\mathbb Q)`$.

The point and line construction at three appears in [`cassels-lines.md`](cassels-lines.md) and [`cassels-units.md`](cassels-units.md). We give the point and dual-row case for this curve **at every odd prime**, including ordinary and multiplicative reduction, using the weaker decomposition-group scalar property and the full global image. We also separate the two defects after including the rational generators.

## 1. Fields, weights and statement

Take
```math
X=V\setminus\{0\},\qquad Y=V^*\setminus\{0\},
          \qquad Z=\{(v,\lambda)\in X\times Y:\lambda(v)=1\}.
```
Here $`^*`$ is the linear dual with trivial target $`k`$. The three sets are transitive for the full linear group, with fields $`K_X,K_Y,K_Z`$ of degrees $`\ell^2-1,\ell^2-1,\ell(\ell^2-1)`$. Fix one incident pair to realize both inclusions in $`K_Z`$. Write $`\rho`$ for extension from $`K_X`$ to $`K_Z`$ followed by norm to $`K_Y`$, and $`\sigma`$ for the opposite direction. We apply these maps to elements, units, fractional ideals and ideal classes.

The scalar action $`u`$ on either set $`X,Y`$ means multiplication by $`u\in k^\times`$ **on that set**. In terms of the Galois group, the scalar $`uI`$ on $`V`$ acts by $`u^{-1}`$ on $`Y`$. Write $`\tau_u`$ for the field automorphism induced by multiplication by $`u`$ on the specified set. More precisely the embedding indexed by $`x`$ composed with $`\tau_u`$ is the embedding indexed by $`ux`$. On $`\mathbb Z_\ell`$-modules use the weight $`j`$ summand for which $`\tau_u`$ acts by $`\omega(u)^j`$ for all $`u`$, with $`\omega`$ the Teichmüller lift. These are direct summands since $`\ell-1`$ is a unit.

Define
```math
\begin{aligned}
 C_X&=\big(\operatorname{Cl}(K_X)\otimes\mathbb Z_\ell\big)^{(1)},
 &C_Y&=\big(\operatorname{Cl}(K_Y)\otimes\mathbb Z_\ell\big)^{(-1)},\\
 U_X&=\big(\mathcal O_{K_X}^\times\otimes\mathbb Z_\ell\big)^{(1)},
 &U_Y&=\big(\mathcal O_{K_Y}^\times\otimes\mathbb Z_\ell\big)^{(-1)} .
 \end{aligned}
```
Set $`u=\log_\ell[U_Y:\rho U_X]`$, $`v=\dim_k\ker(\rho:C_X\to C_Y)`$. Let $`T(V)`$ denote the strict Selmer group, zero at $`\ell`$ and unramified elsewhere at finite places. Let $`R(V)`$ have no condition at $`\ell`$ and the same conditions elsewhere. The usual Kummer group $`\operatorname{Sel}_\ell(E)`$ lies between them. Put $`r_\ell=\dim_k\operatorname{loc}_\ell\operatorname{Sel}_\ell(E)\in\{0,1\}`$.

**Theorem.** The indices and dimensions above are defined, and
```math
\boxed{\begin{aligned}
       T(V)&\simeq\operatorname{Hom}(C_Y/\rho C_X,k),\\
       |C_Y|/|C_X|&=\ell^{\,u-1},\qquad 0\le u\le(\ell+1)/2,\\
       \dim_k\mathcal X[\ell]&=u+v-3+r_\ell .
 \end{aligned}}                                                      \tag{1}
```
The class ratio refers only to the indicated eigenspaces. The quotient $`C_Y/\rho C_X`$ and kernel on the class groups are killed by $`\ell`$. More precisely, writing $`\bar U=U/\ell U`$, there is an exact sequence
```math
0\longrightarrow\ker(\rho:\bar U_X\to\bar U_Y)
       \longrightarrow R(V)
       \longrightarrow\ker(\rho:C_X\to C_Y)\longrightarrow0 .       \tag{2}
```
In particular $`u+v=2`$ suffices to rule out all $`\ell`$-primary classes in $`\mathcal X`$, and is necessary for that vanishing when a rational point is locally nondivisible at $`\ell`$.

## 2. Integral compositions and unit ranks

On permutation functions the map from $`X`$ to $`Y`$ sends $`f`$ to the line sums $`\lambda\mapsto\sum_{\lambda(v)=1} f(v)`$. Its transpose sends a row function to the corresponding sums on points. They take scalar weight $`j`$ to $`-j`$. Each double incidence has diagonal $`\ell`$, entry zero at distinct proportional vectors, and entry one at independent vectors. The off-diagonal terms vanish on every nontrivial scalar weight by summing over the lines through the origin. This proves
```math
\sigma\rho=\ell,\qquad\rho\sigma=\ell        \tag{3}
```
on the indicated unit and class modules. For the integral interpretation one may first extend elements or fractional ideals to $`\mathbb Q(E[\ell])`$. There extending a norm is the product of all the corresponding conjugates with their embedding multiplicities, also at ramified ideals. Extension is injective on fractional ideals, so the identity there descends and then passes to class groups.

Each $`U_X,U_Y`$ is free of rank $`(\ell+1)/2`$. To see freeness, neither field contains $`\mu_\ell`$ since the point and row stabilizers have all determinants. For the ranks use Dirichlet's unit theorem on the embeddings. The nontrivial scalar summands are unaffected by removing the constant line. Before taking invariants under complex conjugation, each scalar weight has dimension $`\ell+1`$, with one coordinate for each line. Complex conjugation on $`V`$ has eigenvalues $`1,-1`$. The two fixed lines contribute one invariant and one anti-invariant for weights $`1,-1`$, since both weights are odd. The other $`\ell-1`$ lines are exchanged in pairs. This gives the asserted rank for each field. The calculation over complex scalars computes the same multiplicities after transfer of the roots of unity to $`\mathbb Z_\ell`$, since the action on units modulo torsion is integral.

Consequently, writing $`u'=\log_\ell[U_X:\sigma U_Y]`$, (3) gives
```math
u+u'=(\ell+1)/2,\qquad
                  \dim\ker(\rho:\bar U_X\to\bar U_Y)=u.             \tag{4}
```
For the last assertion all elementary divisors are one or $`\ell`$ by (3). The analogous assertion holds in the reverse direction.

There is no contribution from valuations at $`\ell`$ in these weights. The decomposition image contains a nonidentity scalar $`bI`$, hence so do all its conjugates. It preserves each decomposition orbit on both sets and thus fixes each prime above $`\ell`$, acting as $`\tau_b`$ on $`K_X`$ and $`\tau_{b^{-1}}`$ on $`K_Y`$. Its eigenvalues on the indicated weight summands are different from one modulo $`\ell`$. It follows that the classes of these primes project to zero, and their valuation coordinates vanish for scalar classes in the indicated weights, also modulo $`\ell`$.

## 3. Two complementary representations

Let $`M_X(j)`$ be the $`k`$-space of functions on $`X`$ with $`f(av)=a^j f(v)`$ for $`a\in k^\times`$, with Galois acting by inverse substitution. Define $`M_Y(j)`$ in the same way. Denote the two incidence maps on functions by $`I_X,I_Y`$, with the source indicated. Put
```math
W=\operatorname{Sym}^{\ell-2}V^*.
```
There are short exact sequences
```math
\begin{aligned}
   0&\longrightarrow V\longrightarrow M_Y(1)
          \xrightarrow{I_Y} W\longrightarrow0,\\
   0&\longrightarrow W\longrightarrow M_X(-1)
          \xrightarrow{I_X} V\longrightarrow0.                    \tag{5}
 \end{aligned}
```
In the first sequence vectors evaluate linearly on rows. In the second, homogeneous polynomials in the vector coordinates of degree $`\ell-2`$ restrict to functions of weight $`-1`$.

For a direct check, take one row $`\lambda`$ per projective line. Its contribution to $`(I_Y f)(v)`$ is
$`f(\lambda)\lambda(v)^{\ell-2}`$, including zero on $`\lambda(v)=0`$. The powers of degree $`\ell-2`$ span the homogeneous polynomials of that degree by a Vandermonde matrix, since none of the binomial coefficients vanish modulo $`\ell`$. Their evaluation on the nonzero vectors is injective, by restriction to $`(1,t)`$ and the degree bound. Thus the image has dimension $`\ell-1`$. Linear functions on rows sum to zero on each affine line of size $`\ell`$, so they give the whole two-dimensional kernel. In the reverse direction a projective representative $`v`$ contributes $`f(v)\lambda(v)`$, so the image is all linear functions. Composition vanishes by (3) modulo $`\ell`$, which proves (5).

Write $`M^\dagger=\operatorname{Hom}(M,\mu_\ell)`$ for the Tate dual. The dual of $`M_X(j)`$ is $`M_X(-j)\otimes\mu_\ell`$, by summing products over $`X`$. This pairing on opposite weights is perfect since $`\ell-1\ne0`$ in $`k`$. The same holds on $`Y`$, and the two incidence maps transpose. Thus the dual sequences have kernels $`V^\dagger\simeq V`$ in $`M_X(1)\otimes\mu_\ell`$ and $`W^\dagger`$ in $`M_Y(-1)\otimes\mu_\ell`$, respectively. These are again spaces of homogeneous polynomial functions, of degrees $`1`$ and $`\ell-2`$, with the indicated twist.

### Local injectivity

Each inclusion in (5) and in the two dual sequences is injective on $`H^1`$ over any closed subgroup of the absolute Galois group. Indeed if the cocycle in the polynomial space dies in the function space, it vanishes on the kernel of the action on $`V`$, since all modules here factor through the linear action, using the Weil pairing for the twist. Thus the cocycle descends to the finite image. Restrict there to a Sylow $`\ell`$-subgroup, which detects $`H^1`$ by restriction and corestriction. If nontrivial this subgroup is cyclic of order $`\ell`$ generated by a transvection. On its argument space choose coordinates so the action on arguments is $`(x,y)\mapsto(x+y,y)`$. The twist is trivial on the subgroup.

In degree $`j=1`$ or $`j=\ell-2`$, the image of $`U-1`$ on polynomials, with $`U`$ the generator acting by inverse substitution, is exactly the polynomials vanishing at $`(1,0)`$. Indeed the differences on $`x^i y^{j-i}`$ for $`i=1,\ldots,j`$ have distinct leading powers $`x^{i-1}`$ with nonzero coefficients $`-i`$, and all vanish there. A coboundary in the function space evaluated on $`U`$ vanishes at this fixed argument. The polynomial cocycle on the generator therefore already belongs to $`(U-1)`$ of the polynomial space, proving it is a coboundary.

Consequently the kernel of the incidence map on $`H^1`$ of either function space is exactly $`H^1`$ of its polynomial kernel. Use first the corresponding short exact sequence and then injectivity for its image inside the other function space. The same assertion holds with the strict or relaxed local restrictions since the local injections also apply to inertia.

## 4. Passing to ideals and units

For a finite module $`M`$, let $`T(M)`$ impose unramifiedness away from $`\ell`$ and vanishing at $`\ell`$, and $`R(M)`$ retain only the conditions away from $`\ell`$. Here and below real local cohomology in degree one is zero. Recall that unramifiedness means vanishing on inertia as a cohomology class.

### Characters

By Shapiro, $`T(M_Y(1))`$ consists of unramified characters of the row field of the corresponding weight, trivial at every prime above $`\ell`$. Indeed restricting a permutation module to an inertia or decomposition group decomposes into the corresponding orbits, and Shapiro uses their stabilizers. For a character $`\theta`$ of the row field, the action by precomposition with scaling of the argument by $`a`$ sends the ideal evaluation at $`\mathfrak b`$ to the evaluation at $`\tau_a^{-1}\mathfrak b`$. This follows also by conjugating the character as in §1 of the class-field note. Thus function weight $`1`$ pairs with ideal weight $`-1`$. For $`X`$ the function weight $`-1`$ pairs with ideal weight $`1`$. The primes above $`\ell`$ impose no further quotient in these weights by §2.

On characters the map $`I_Y`$ is restriction to the incidence field followed by corestriction to the point field. By reciprocity this is precomposition with $`\rho`$, since restriction precomposes with the norm and corestriction with extension of ideals. This can be checked on unramified primes by summing the Frobenius evaluations above the initial prime. Applying (5) and the injectivities now gives
```math
\begin{aligned}
      T(V)&\simeq\operatorname{Hom}(C_Y/\rho C_X,k),\\
      T(W)&\simeq\operatorname{Hom}(C_X/\sigma C_Y,k).
 \end{aligned}                                                       \tag{6}
```
Both quotients are killed by $`\ell`$ by (3).

### Kummer classes

For either field $`K`$ put
```math
\mathcal V(K)=
         \{z\in K^\times/K^{\times\ell}:
                   v_\mathfrak p(z)\equiv0\bmod\ell
                                      \text{ at all finite primes}\}.
```
Write $`\mathcal V_X,\mathcal V_Y`$ for its weight $`1`$ and $`-1`$ parts on the respective fields. Under Kummer theory $`R(M_X(1)\otimes\mu_\ell)`$ is $`\mathcal V_X`$, and $`R(M_Y(-1)\otimes\mu_\ell)`$ is $`\mathcal V_Y`$. To justify the weights, scaling the embedding index by $`a`$ sends the scalar Kummer class of $`z`$ to that of $`\tau_a z`$. The corresponding scalar class therefore has the same weight as the function, since Kummer theory is covariant on elements. At primes away from $`\ell`$ the unramified condition after Shapiro is exactly divisibility of the valuation, by taking roots over the maximal unramified extension. At primes above $`\ell`$ that divisibility follows already from the scalar weight by §2. The incidence maps on scalar classes are extension and norm in the displayed direction. By the dual sequences of §3,
```math
R(V^\dagger)=\ker(\rho:\mathcal V_X\to\mathcal V_Y),
      \qquad
          R(W^\dagger)=\ker(\sigma:\mathcal V_Y\to\mathcal V_X).    \tag{7}
```

There are exact sequences compatible with incidence,
```math
0\longrightarrow\bar U_X\longrightarrow\mathcal V_X
                \longrightarrow C_X[\ell]\longrightarrow0
```
and likewise for $`Y`$. The last map sends $`z`$ with $`(z)=\mathfrak a^\ell`$ to the class of $`\mathfrak a`$. It is compatible since extension and norm commute with forming principal ideals. As (3) kills the kernels on class groups by $`\ell`$, (7) gives the asserted sequences (2) and its counterpart with $`W^\dagger`$, except for surjectivity on the right. We prove both surjections simultaneously.

## 5. The complementary dimension inequalities

Let $`t=\dim T(V),\ t'=\dim T(W)`$, $`v'=\dim\ker(\sigma:C_Y\to C_X)`$, and $`\theta=\log_\ell(|C_Y|/|C_X|)`$. Taking orders in (6) gives
```math
v=t-\theta,\qquad v'=t'+\theta.            \tag{8}
```
For $`A=V,W`$ one has
```math
\dim R(A^\dagger)-\dim T(A)
                                 =\dim A^{c=1},                    \tag{9}
```
where $`c`$ denotes complex conjugation. Here is the local calculation in the Greenberg–Wiles formula for the dual Selmer conditions. Apply it to the relaxed conditions on $`A^\dagger`$, dual to the strict ones on $`A`$. At finite $`p\ne\ell`$ the unramified subgroups are mutual annihilators by local duality. Their pairing vanishes by inflation of cups from the residue Galois group, and their dimensions add to the full local dimension by the kernel-cokernel count on inertia invariants and the local Euler characteristic. Their contribution to the dimension difference is zero. Global invariants in $`A,A^\dagger`$ vanish, since the scalar $`bI`$ of §1 acts by $`b`$ on both $`V`$ and $`W`$, and also on both dual twists since $`\det(bI)=b^2`$. The same scalar gives $`H^0(\mathbb Q_\ell,A)=0`$. The contribution at $`\ell`$ is
```math
h^1(\mathbb Q_\ell,A^\dagger)-h^0(\mathbb Q_\ell,A^\dagger)
                 =\dim A+h^0(\mathbb Q_\ell,A)=\dim A
```
by the local Euler characteristic and Tate duality. The real contribution is $`-\dim (A^\dagger)^{c=1}=-\dim A^{c=-1}`$, giving (9).

Now $`\dim V^{c=1}=1`$, and $`\dim W^{c=1}=(\ell-1)/2`$ by counting even powers of the negative eigenvector in degree $`\ell-2`$. From §§2 and 4 and (8)–(9) we get
```math
\begin{aligned}
    t+1&\le u+v=u+t-\theta,\\
    t'+(\ell-1)/2&\le u'+v'=u'+t'+\theta .
 \end{aligned}
```
The sum is equality by (4). Thus both inequalities are equalities, proving the two surjections, (2), and $`\theta=u-1`$. Finally
```math
\dim\operatorname{Sel}_\ell(E)=t+r_\ell,\qquad
      \dim G/\ell G=2,\qquad t=u+v-1.
```
This proves (1). If a rational point maps nontrivially at $`\ell`$, the local Kummer line is generated by this image and $`r_\ell=1`$. In this case the relaxed group coincides with the usual Selmer group by (9) and $`V^\dagger\simeq V`$.

## 6. A uniform arithmetic criterion

The two nonnegative defects can be kept separate. Use (2) to map the two-dimensional rational Kummer subgroup $`P=G/\ell G`$ to $`\ker(\rho:C_X\to C_Y)`$. Write $`d`$ for its image dimension and $`P_U`$ for its intersection with the unit kernel. Then $`\dim P_U=2-d`$, and
```math
\boxed{\displaystyle
   \dim\mathcal X[\ell]+1-r_\ell
     =\underbrace{u-(2-d)}_{\text{extra unit classes}}
        +\underbrace{v-d}_{\text{extra ideal classes}}.}            \tag{10}
```
Thus it suffices at every odd prime to prove that the two rational Kummer classes exhaust the unit kernel after taking their unit combinations, and that their ideal images exhaust the kernel of incidence on the class groups. Under nonzero rational localization this pair of conditions is also necessary for vanishing. The unit index alone gives no such implication in general.

An equivalent sufficient rank certificate uses the map on units modulo $`\ell`$. If
```math
\operatorname{rank}(\rho:\bar U_X\to\bar U_Y)
                          \ge(\ell+1)/2-2+d,
                  \qquad \dim\ker(\rho:C_X\to C_Y)\le d,
```
then (10) forces $`\mathcal X[\ell]=0`$. These checks concern fields of degree $`\ell^2-1`$ and one correspondence of degree $`\ell`$ over each field. For example a sufficient condition when $`d=0`$ is that $`C_X=0`$ and the rank on units is at least $`(\ell-3)/2`$. The all-prime lower bound $`|C_Y|/|C_X|\ge1/\ell`$ follows unconditionally from (1). There is no assertion here that either rank certificate holds uniformly, or that the real leading coefficient has been evaluated.

## 7. Checks

The [companion program](../checks/incidence-character-pencil-modular-incidence-check.py) verifies both weight-restricted incidence compositions modulo $`\ell^3`$, the two ranks and polynomial kernels modulo $`\ell`$, the transvection test and the complex-conjugation dimension for every odd prime through 31. It also checks the simultaneous inequalities in (8)–(9) at each possible unit index in that range. The checks concern finite linear algebra. They do not compute the corresponding unit and ideal class groups.

OpenAI Codex and Cinna Davis. See [sources and assumptions](../SOURCES.md) and the [project citation](../../README.md).
