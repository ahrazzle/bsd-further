# Excluding the last five primes in two residue classes

For the dyadic ring class tower of $`E:y^2+y=x^3+x^2-2x`$ over $`\mathbb Q(i)`$, the five primes in [`dyadic-siblings.md`](dyadic-siblings.md) satisfy
```math
\boxed{\quad a\ge6\quad\Longrightarrow\quad
                           \gcd(J_a,71\cdot73\cdot89\cdot103\cdot137)=1.\quad} \tag{1}
```
This particular nondivisibility uses [`dyadic-graph.md`](dyadic-graph.md) and its inputs alone. In combination with [`dyadic-uniform.md`](dyadic-uniform.md) and [`dyadic-siblings.md`](dyadic-siblings.md) it gives
```math
\boxed{\quad a\ge6,\quad \ell\mid J_a\ \Longrightarrow\
                        \ell>47,\qquad\ell\equiv\pm1\bmod16.\quad}     \tag{2}
```
Here $`J_a`$ is the odd lattice index of [`dyadic-reflection.md`](dyadic-reflection.md) and $`\ell`$ is prime. The conclusion holds as well for prime divisors of $`s_a`$ and $`J_a/s_a`$, since $`s_a\mid J_a`$.

The check uses [`dyadic-fricke.py`](../checks/dyadic-fricke.py) together with [`dyadic-graph.py`](../checks/dyadic-graph.py) and [`dyadic-linear.cc`](../checks/dyadic-linear.cc). Use Python 3.10 or later and C++17, with assertions enabled in both. For instance

```sh
g++ -std=c++17 -O3 -Wall -Wextra dyadic-linear.cc -o dyadic-linear
python3 -B dyadic-fricke.py ./dyadic-linear
```

Prime arguments after the executable restrict to selected rows. The computation is sequential. Here are the details of the two changes to the graph calculation.

## 1. Imposing both involutions

Use the specialization $`f`$ of [`dyadic-graph.md`](dyadic-graph.md) §1 over $`\mathbb F_\ell`$. Besides $`T_2 f=T_3 f=-2f`$ and $`f(Fv)=\delta f(v)`$ for Frobenius $`F`$, we have
```math
f(Wv)=-f(v)
```
for Fricke $`W=w_{389}`$. Indeed $`\phi w_{389}=-\phi`$ for the normalized modular map. The sign follows from the differential, and the cusp contribution vanishes since the cusp difference has finite order and $`E(\mathbb Q)`$ is torsion free. These two involutions commute on supersingular pairs.

On the root $`C:y^2=x^3-x`$ take the line $`z=0`$ in the coordinates of [`dyadic-graph.md`](dyadic-graph.md) §3. The degree-$`389`$ endomorphism $`17-10i`$ kills this line and has dual kernel $`z=\infty`$. Its matrix in the chosen $`2`$-adic basis is
```math
R=\begin{pmatrix}17&10\\-10&17\end{pmatrix}.
```
In general the algorithm stores a vertex, its Fricke partner, and the Tate matrix $`R`$ of the corresponding isogeny. The vertex and partner retain actual lines on chosen representatives to compute the next quotient. If $`M`$ is the degree-two matrix on the source for a kernel $`l`$, take on the partner the degree-two matrix $`L`$ for the kernel $`Rl\bmod2`$. Transport the two level lines over those arrows independently. The resulting vertices are Fricke partners and their matrix is
```math
R'=L R M^{-1}=L R\operatorname{adj}(M)/2.
```
Indeed the diagram commutes by the quotient property, and prime-to-two torsion is transported isomorphically. The two transported level lines are respectively the kernel and the dual kernel. This proves the update without enumerating degree-$`389`$ maps on all the representatives.

Compute along a breadth-first search using one choice of actual lines per visited vertex. Alternative choices agree on the target class under Fricke, which is checked for every return to a known vertex. All vertices are reached. The script verifies the involution and commutation identities. For the arithmetic let $`b_*`$ be the largest representative depth in [`dyadic-graph.py`](../checks/dyadic-graph.py). Each arrow matrix is known modulo $`2^{43-2b_*}`$ by the precision calculation in [`dyadic-graph.md`](dyadic-graph.md) §3. Each update loses at most one bit, and the script checks the remaining precision before every step.

Take one variable for each orbit under $`F,W`$ having consistent signs. Inconsistent signs force zero since $`\ell`$ is odd. On this space use the same cyclic matrix certificate as [`dyadic-graph.md`](dyadic-graph.md) §4 with the restricted operators $`T_2+2I,\ T_3+2I`$. The kernel in both eigenspaces has dimension one. As a check the lifted vector is nonzero and satisfies all four identities on the full graph. Hence it agrees with the specialization up to a nonzero scalar.

## 2. An infinite path of good states

For all five primes $`k=v_2(\ell^2-1)=4`$, so the short descendant test of [`dyadic-graph.md`](dyadic-graph.md) §2 uses sixteen leaves per state and applies at parent depth $`n=a-4\ge2`$. Start with the prescribed CM direction at depth one. Always choose the first permitted step in the list $`(1,0),(1,1),(0,1)`$ giving a good state, retaining the actual level line and the excluded direction as in that test. At each visited state such a choice exists, and a state repeats. Every state from depth two through the repeat passes all eight frame tests. Thus one can continue periodically, and every depth $`n\ge2`$ admits a good state. The argument only needs existence of one such state per depth.

The table records the greatest transport depth for $`W`$, the dimension of the space with both signs imposed, the first depth on the repeating cycle, and the period.

| $`\ell`$ | $`r`$ | $`\delta`$ | depth for $`W`$ | dimension | cycle starts | period |
|---:|---:|---:|---:|---:|---:|---:|
|71|151|−|16|1266|714|628|
|73|67|+|15|507|4|130|
|89|1259|−|19|10319|540|2538|
|103|1451|−|21|11883|470|130|
|137|251|−|18|2091|11|1170|

This proves (1) for every $`a\ge6`$. The exclusions used for (2) leave prime factors congruent to $`1`$ or $`-1`$ modulo $`16`$ open.
