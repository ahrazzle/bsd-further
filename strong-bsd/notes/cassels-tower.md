# The trace kernel and its pairing over a quadratic extension

Proof attempt, pending independent review. Use standard Kummer exactness, local Tate and Poitou–Tate duality, and the Cassels–Tate pairing with its kernel theorem and isogeny adjunction. No rank conjecture or finiteness of Sha is assumed. The point of §§3–4 is that even the pairing **on the kernel of trace** one layer higher can be computed on the ground field.

## 1. Notation and norm indices

Let $`K/F`$ be any quadratic extension of number fields with involution $`\sigma`$, $`A/F`$ an elliptic curve, $`B`$ its twist, and $`M=A[2]=B[2]`$. Use
```math
t=\dim M(F),\quad t_K=\dim M(K),\quad
 \ell=2t-t_K,\qquad
 \Delta=\sum_v\dim A(F_v)/N A(K\otimes_F F_v).
```
The sum includes the real places. The norm is the sum at a split place. All dimensions of groups killed by two are binary. Use the normalized counts $`\bar S_n`$ from [`cassels-same-twist.md`](cassels-same-twist.md) §1. In the notation of that note write
```math
V_i^+=V_i(A/F),\quad V_i^-=V_i(B/F),\quad W_i=V_i(A/K),
 \quad D_i=V_i^+\oplus V_i^-,\quad U_i=V_i^+\cap V_i^- .
```
Let $`d_i,u_i,c_i`$ denote the dimensions of $`D_i,U_i,C_i`$, where $`C_i`$ is the radical on the diagonal $`U_i`$ of the sum form $`b_i=B_{i,A}\oplus B_{i,B}`$ on $`D_i`$. Write $`H_i=(\operatorname{diag}U_i)^\perp`$ inside $`D_i`$ for this form. For a pair $`w=(y,z)`$ put $`\rho w=\operatorname{res}_{K/F}(y+z)`$. Write $`B_i^K`$ for the pairing on $`W_i`$. As usual these pairings are computed by dividing the first Sha component by $`2^{i-1}`$ and pairing against the second, with values in $`\tfrac12\mathbb Z/\mathbb Z`$.

Let $`D=A\times B`$, $`R=\operatorname{Res}_{K/F} A_K`$, and $`f:D\to R,\ g:R\to D`$ be the dual isogenies of [`cassels-same-twist.md`](cassels-same-twist.md) §2. Their composite in either order is 2. Over a field $`F'`$ equal to $`F`$ or a completion, let $`\mathcal L^\pm`$ be the rational Kummer images at two for $`A,B`$. The Kummer image for $`f`$ is their intersection by exactness. It also equals the Kummer image on $`A`$ of the norm subgroup. Indeed for $`P\in R(F')`$ and $`fQ=P`$, the first projection of $`2Q=gP`$ is the norm and the cocycle of $`Q`$ is diagonal. This also shows that the *global rational* intersection consists of traces of rational Kummer classes over $`K`$. The Kummer image for $`g`$ is the sum, by applying $`f`$ to a pair of halves.

The local images $`\mathcal L^\pm_v`$ are self-annihilating for the same local pairing, including at the places over two and at infinity. At a real place use Tate cohomology. Put $`\mathcal I_v=\mathcal L^+_v\cap\mathcal L^-_v`$ and $`\mathcal J_v=\mathcal L^+_v+\mathcal L^-_v`$. They are mutual annihilators and
```math
\dim(\mathcal J_v/\mathcal I_v)
 =2\dim(\mathcal L_v^+/\mathcal I_v)
 =2\dim A(F_v)/N A(K\otimes_F F_v).
```
Only finitely many quotients are nonzero by good unramifiedness away from two. The localization image of $`\operatorname{Sel}_g(R)`$ in their direct sum is self-annihilating by Poitou–Tate for the two nested conditions. Its kernel is $`\operatorname{Sel}_f(D)=U_1`$. In particular
```math
\#\operatorname{Sel}_g(R)=2^\Delta |U_1|.
```

## 2. The count and the trace

For every $`n\ge1`$, with $`i=1+v_2(n)`$, the two identities are
```math
\boxed{\displaystyle
 \frac{\bar S_{2n}(A/K)}{\bar S_n(A/F)\bar S_n(B/F)}
        =2^{\Delta-2t+u_i+c_i},
 \qquad \operatorname{cor} W_i=C_i .}                              \tag{1}
```

Here are details to track the possible new torsion. On the two-primary Sha groups $`P`$ of $`D`$ and $`L`$ of $`R`$ let $`N_0=\ker(f:P\to L)`$. Write $`\pi_D,\pi_R`$ for projections from two-Selmer groups. The map $`U_1\to N_0`$, $`x\mapsto\pi_D(x,x)`$, is onto by the $`f`$-Kummer sequence. Its kernel is the global rational intersection of §1. This kernel has size $`a=[R(F):fD(F)]`$. With $`b=[D(F):gR(F)]`$ we have $`ab=2^{\operatorname{rank}D(F)+2t}`$, since $`R(F)[g]\subset fD(F)`$ even if $`M(K)`$ has extra points. Thus $`|N_0|=|U_1|/a,\ |\ker g|=2^\Delta |U_1|/b`$ on Sha.

As in [`cassels-same-twist.md`](cassels-same-twist.md) §3, $`gL=N_0^\perp`$ by adjunction and surjectivity on divisible parts. Put $`h=2^{i-1}`$. The preimages in $`U_1`$ of $`N_0\cap hP,\ N_0\cap hN_0^\perp`$ are respectively $`U_i,C_i`$. Indeed a division by $`h`$ can be adjusted by $`P[h]`$ to kill $`N_0`$ exactly when it already kills $`N_0\cap hP`$. This uses the annihilator law on the finite quotient and divisibility on the rest. The latter test is precisely orthogonality on the diagonal at layer $`i`$. Counting the image under $`g`$ of $`L[2h]`$, as in (4) there, gives
```math
|L[2h]|/|P[h]|=2^\Delta |U_i|\,|C_i|/(ab).
```
The odd parts split and the ranks supply $`2^{\operatorname{rank}D(F)}`$, giving (1).

For trace, if $`x\in C_i`$ then $`\pi_D(x,x)=h g z`$ for some $`z\in L`$. Applying $`f`$ gives $`2h z=0`$. Lift $`z`$ to a $`2h`$-Selmer class over $`K`$, reduce to two and take its trace. The resulting class agrees with $`x`$ modulo the global rational intersection, since both components of $`g`$ at two are corestriction under the common identification. That intersection is covered by traces of rational Kummer classes at every level by §1. Conversely any such trace has both lifts on the ground field and its diagonal projection lies in $`N_0\cap hN_0^\perp`$. This proves the second part of (1).

Since $`\log_2(\bar S_{2^i}/\bar S_{2^{i-1}})=\dim V_i-\dim E(F)[2]`$ on any one curve over its own field, successive quotients give
```math
\begin{split}
 \dim W_1 &=\Delta-\ell+u_1+c_1,\\
 \dim W_{i+1} &= d_i-\ell-u_i-c_i+u_{i+1}+c_{i+1}\quad(i\ge1).
 \end{split}                                                       \tag{2}
```
The quotient relation follows directly from the size of the kernel of multiplication by $`2^{i-1}`$ on $`\mathrm{Ш}[2^i]`$, with the rational Kummer classes included.

## 3. All classes killed by trace

At the first layer the kernel of $`\operatorname{cor}:W_1\to C_1`$ is $`\operatorname{res}\operatorname{Sel}_g(R)`$. Indeed each local sum restricts into the Kummer image over $`K`$, and the trace of a restriction is zero. The restriction kernel in $`H^1(F,M)`$ has dimension $`\ell`$ by inflation–restriction, since
```math
H^1(\langle\sigma\rangle,M(K))=M(F)/(1+\sigma)M(K).
```
Every such inflated cocycle is the sum of the two Kummer classes of the **same** point $`T\in M(F)`$ on $`A,B`$. Use the same geometric half for both. Changing the action by a minus sign changes the cocycle by $`T`$ exactly on the nontrivial coset. Thus the full restriction kernel lies in the global sum of Kummer images. The dimensions now agree by (2).

For the next layers the assertion is
```math
\boxed{\displaystyle
             0\longrightarrow \rho H_i
               \longrightarrow W_{i+1}
               \xrightarrow{\operatorname{cor}} C_{i+1}
               \longrightarrow 0 \qquad(i\ge1).}                 \tag{3}
```
Here $`\rho H_i`$ is an actual subspace of $`H^1(K,M)`$.

Take $`w\in H_i`$. Choose $`a_0\in P[2h]`$ with $`h a_0=\pi_D w`$. Orthogonality to the diagonal says $`a_0`$ kills $`N_0\cap hP`$, so we can adjust by $`P[h]`$ to make $`a_0=gz`$. It follows that
```math
\pi_R(\rho w)=f\pi_D w=2h z .
```
Hence $`\rho w\in W_{i+1}`$ by the Sha preimage formula, and it has zero trace. The dimension of $`H_i`$ is $`d_i-u_i+u_{i+1}`$, since the radical on $`D_i`$ is $`D_{i+1}`$. The kernel on $`H_i`$ of addition has dimension $`c_i`$. The further loss under restriction is the full $`\ell`$, as the rational torsion pairs just used belong to every $`H_i`$. This leaves $`d_i-u_i+u_{i+1}-c_i-\ell`$, exactly the dimension required by (1)–(2).

## 4. The pairing and the involution

For $`w,w'\in H_i`$ the calculation of $`z`$ above and adjunction give
```math
\boxed{\displaystyle
 B^K_{i+1}(\rho w,\rho w')
    =\langle z,f\pi_D w'\rangle
    =\langle g z,\pi_D w'\rangle=b_i(w,w').}                       \tag{4}
```
In particular its radical on the trace kernel is $`\rho D_{i+1}`$. Indeed the radical of the restriction to $`H_i`$ upstairs is
$`D_{i+1}+\operatorname{diag} C_i`$, by taking the double orthogonal. Addition kills the diagonal. For $`v=(v_+,v_-)\in D_{i+1}`$ and arbitrary $`x\in W_{i+1}`$ there is also the cross term
```math
B^K_{i+1}(\rho v,x)=b_{i+1}(v,(\operatorname{cor}x,\operatorname{cor}x)).
```
Use an actual division of $`\pi_D v`$ by $`2^i`$ and apply $`f`$ before pairing. The formula is well defined even if $`\rho v=0`$.

At every layer the number of size-two Jordan blocks of $`\sigma`$ on $`W_i`$ equals
```math
c_i-\dim\big(C_i\cap\ker(\operatorname{res})\big),       \tag{5}
```
since $`1+\sigma=\operatorname{res}\operatorname{cor}`$. Subtract twice this number from (2) for the number of size-one blocks. If some odd place of good reduction ramifies in $`K`$, then $`M(K)=M(F)`$ by unramifiedness of the division field there. Every nonzero inflated class restricts nontrivially on inertia at this place while $`C_i\subset V_1^+`$ is unramified. In this case (5) is simply $`c_i`$. Nothing in (1)–(4) needs this last condition.

## 5. First layer on the relaxed group

For $`z,z'\in\operatorname{Sel}_g(R)`$ choose local decompositions $`z_v=z_v^++z_v^-`$ in the two ground field Kummer images. Then
```math
B^K_1(\operatorname{res}z,\operatorname{res}z')
             =\sum_v\operatorname{inv}_v(z_v^-\cup_{e_2} z'_v).
                                                                    \tag{6}
```
A change in $`z_v^-`$ belongs to $`\mathcal I_v`$ and pairs trivially with $`\mathcal J_v`$. The sum has only finitely many possible terms. Using the other projection gives the same answer by reciprocity.

Here the additional standard input is the cohomological Cassels–Tate formula for a lift through an isogeny. Recall its special case when a global lift already exists. If $`\alpha\in\mathrm{Ш}(R)`$ lifts through $`f`$ to $`a\in H^1(F,D)`$, at each place lift $`a_v`$ to $`H^1(F,D[f])`$ using its vanishing after applying $`f`$. Pair these lifts locally against a dual $`f^\vee`$-Selmer representative of $`\beta`$ and sum. This gives $`\langle\alpha,\beta\rangle_R`$ up to sign. In the cochain formula the global obstruction is zero since the lift is a cocycle, and the local differences from trivializations are exactly these kernel classes, up to the local Kummer image. The sign is immaterial at two.

Apply this to $`\alpha=\pi_R(\operatorname{res}z)`$. The diagonal inclusion $`M=R[g]\to R[2]`$ induces restriction by Shapiro. The pointwise map $`D[2]\to R[g]`$ induced by $`f`$ is addition. Thus a global lift is provided by $`(z,0)`$ on $`D[2]`$, mapped into $`H^1(F,D)`$. Locally subtract $`(z_v^+,z_v^-)`$, which maps to zero there, leaving $`(z_v^-,z_v^-)`$. The isogeny pairing of this diagonal kernel with $`R[g]`$ is the Weil pairing on $`M`$, by lifting the second argument to $`(T,0)`$ and using the product two-Weil pairing on $`D[2]`$. The dual representative is $`z'`$. This yields (6), using compatibility of the product polarization and Cassels–Tate under restriction of scalars.

There is a direct dimension check. In $`\bigoplus_v\mathcal J_v/\mathcal I_v`$ write $`P_+,P_-`$ for the two complementary subspaces from the local Kummer images and $`Z`$ for the localization image of $`\operatorname{Sel}_g(R)`$. Each is its own annihilator. If the right side of (6) vanishes against all $`z'`$, the $`P_-`$ projection of the image of $`z`$ belongs to $`Z`$, hence so does its $`P_+`$ projection. The two intersections lift precisely to $`V_1^-,V_1^+`$, respectively, and the common localization kernel is $`U_1`$. Conversely either ground field Selmer space pairs to zero in (6). Therefore the radical on the trace kernel is $`\rho D_1`$, just as in §4. The rank is $`\Delta+2u_1-d_1`$. In particular (6) gives a nondegenerate alternating form on
$`\operatorname{Sel}_g(R)/(V_1^++V_1^-)`$.

## 6. What is left outside the kernel

Write $`K_i^0=\ker(\operatorname{cor}: W_i\to C_i)`$ and take orthogonals in $`W_i`$. For all $`i\ge1`$ one has
```math
\boxed{\displaystyle
 \operatorname{cor}((K_i^0)^\perp)=U_{i+1},\quad
 ((K_i^0)^\perp/\rho D_i,B_i^K)
     \ \xrightarrow[\operatorname{cor}]{\ \simeq\ }\
       (U_{i+1}, b_{i+1}|_{\operatorname{diag}U_{i+1}}).}           \tag{7}
```
Indeed the cross term of §4 also holds at $`i=1`$, by the same adjunction. Orthogonality to $`\rho D_i`$ therefore forces the diagonal trace into $`D_{i+1}`$.

Conversely fix $`c\in U_{i+1}`$, and take $`d\in P`$ with $`2^i d=\pi_D(c,c)`$. Then $`f d\in L[2^i]`$. Lift it to a $`2^i`$-Selmer class and reduce to $`x\in W_i`$. Its trace agrees with $`c`$ modulo the rational intersection because $`2^{i-1}g f d=\pi_D(c,c)`$. Correct by a rational Kummer class over $`K`$ as in §2. The result has trace $`c`$, and for **every** $`y\in W_i`$,
```math
B_i^K(x,y)=\langle f d,\pi_R y\rangle_R
                  =\langle d,\pi_D(\operatorname{cor}y,
                                             \operatorname{cor}y)\rangle_D .
```
This annihilates $`K_i^0`$, and for trace $`c'\in U_{i+1}`$ gives exactly the diagonal form in (7). The kernel in (7) before quotienting is $`\rho D_i`$ by §§4–5.

For specificity this determines the individual layer with its trace, named kernel and involution, up to isometry fixing that kernel and inducing the identity on the trace image. Choose a nondegenerate complement $`L_0`$ to $`\rho D_i`$ in $`K_i^0`$. Lift $`U_{i+1}`$ into $`(K_i^0)^\perp`$ and lift a complement $`T`$ of $`U_{i+1}`$ in $`C_i`$ orthogonally to $`L_0`$. The pairing of $`\rho D_i`$ against $`T`$ is onto $`T^*`$ on varying the first entry, by the cross term and the definition of $`U_{i+1}`$. Adjust the lifts of $`U_{i+1}`$ by $`\rho D_i`$ to kill their products with the chosen lifts of $`T`$. Then adjust the lifts of $`T`$ by $`\rho D_i`$ to kill their mutual products, one triangle at a time, possible by alternation. The remaining entries are (4) or (6), the cross term, and (7). The involution follows from restriction after trace. This assertion concerns an individual layer. It does not identify embeddings into ambient cohomology for two *different* extensions, or provide their joint distribution.

## 7. Finite checks

Run [`python3 -B cassels-tower-check.py`](../checks/cassels-tower-check.py). In the global model $`P`$ consists of paired cyclic factors of equal exponent within each pair. Increase all exponents by one to form a symplectic group $`P'`$. In its two-torsion choose a diagonal subspace $`T`$ projecting injectively on both sides, and take $`L=T^\perp/T`$. The maps $`f,g`$ are doubling coordinates from $`P`$ into $`P'`$ followed by projection, and reducing coordinates from $`P'`$ to $`P`$ on the indicated quotient. This gives a dual pair with both composites 2. The model has no rational classes, $`\Delta=d_1-2u_1`$, and zero first-layer form on the trace kernel.

The test lists all two-torsion classes of $`L`$ and solves the division conditions in the quotient directly. It checks (2)–(4), the cross term and (7) over 160 groups and 793 layers, including 1,088,400 kernel pairs, 1,529,692 cross pairs and 1,088,560 quotient pairs of which 40,896 have nonzero pairing. A separate 160 triples of maximal totally singular spaces test the projection form and radical in §5. All passed. The arithmetic identifications, including (6), the rational torsion corrections and any distribution in a family, are outside these tests.
