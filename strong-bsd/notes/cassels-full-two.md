# Paired primes for a curve with full rational two-torsion

Proof attempt, extending [`cassels-congruent-tower.md`](cassels-congruent-tower.md) beyond the congruent family. The lowest $`h`$ exact elementary divisor multiplicities over a multiquadratic field of degree $`2^h`$ can be forced even when the original curve has rank at least two. Larger factors are determined by a shift from the rational twists. There are no analytic assumptions. The simultaneous preservation of the later-twist intersections needs independent review.

## 1. Setup

Let $`E/\mathbb Q`$ have full rational two-torsion $`M`$. Fix a basis of $`M`$ and write the action on $`E[4]`$ as $`1+2H(g)`$, where $`H(g)`$ is a binary endomorphism of $`M`$. This is intrinsic: on $`T\in M`$ apply $`g-1`$ to any half of $`T`$. The image $`W`$ is an additive subspace of $`\operatorname{End}(M)`$. Put $`V=\operatorname{Sel}_2(E/\mathbb Q)`$, $`m=\dim V`$. Use the following condition:
```math
\begin{gathered}
     W^\times=\{H\in W:\det H=1\}\ne\varnothing,\\
     \text{no nonzero }z\in V\text{ vanishes on all }
                  g\in G_{\mathbb Q}\text{ with }H(g)\in W^\times.
 \end{gathered}                                                     \tag{1}
```
Here $`z`$ is an actual homomorphism to $`M`$ since the action at two is trivial. This is a finite test. An invisible class must factor through $`W`$, by comparing lifts of the same invertible matrix. In particular (1) holds if $`W^\times`$ spans $`W`$, as it does for the full binary matrix space. For the latter assertion the identity and two elementary shears yield both off-diagonal units in the span, then an invertible matrix with diagonal $`1,0`$ gives a diagonal unit.

Let $`S`$ contain the bad primes, 2 and infinity. Form successive blocks $`n_i`$ of distinct odd primes outside $`S`$ as in §2. Set $`F_i=\mathbb Q(\sqrt{n_1},\ldots,\sqrt{n_i})`$, $`k_i=\omega(n_i)`$ for $`i>0`$, and $`k_0=m+2`$. Let $`a_j(B/L)`$ count the cyclic factors of exact order $`2^j`$ in the finite quotient of the two-primary Sha group by divisibles. For $`d`$ a product of any subset of the blocks write $`E_d`$ for the rational twist by $`d`$. The claims are
```math
\boxed{\begin{aligned}
  \dim\operatorname{Sel}_2(E_d/\mathbb Q)&=m,\\
  a_j(E/F_h)&=2^h(k_{h-j+1}-k_{h-j})+2^{j+1}
                                         &&(1\le j\le h),\\
  a_{h+j}(E/F_h)&=\sum_d a_j(E_d/\mathbb Q) &&(j\ge1).
 \end{aligned}}                                                     \tag{2}
```
All $`2^h`$ products occur in the last sum. The actual rank over $`F_h`$ is the sum of the rational twist ranks. The formula does not presume those ranks are determined by the two-Selmer dimension.

## 2. Choice at each stage

Use the space $`\mathcal A_l`$ of squareclasses of $`F_l`$ unramified outside places over $`S`$, allowing arbitrary local behavior over $`S`$. This is the finite space of classes with even valuations off $`S`$. Identify $`H^1(F_l,M)`$ with pairs of squareclasses using a fixed basis of $`M`$. In block $`i`$, with $`F=F_{i-1}`$, choose successive pairs $`p,p'`$ as follows.

1. Both primes split completely in $`F`$ and have the same invertible $`H_p=H(\mathrm{Frob}_p)`$.
2. The pair product is locally square at $`S`$. For each prime $`r`$ in each preceding pair in the entire list, require $`[r/p]=[r/p']`$ and $`[p/r]=[p'/r]`$ in Legendre bits. Match the evaluations of $`\mathcal A_l`$ for $`0\le l\le i-2`$ at suitable places above the primes, as in §2 of the congruent tower note.
3. Require the product of the primes in all **preceding pairs in the current block** to be a square modulo $`p`$ and $`p'`$. Take the empty product to be 1. There is no restriction on the individual symbols in that product.
4. The first entries of the pairs, with all places above them, must detect every nonzero member of $`\operatorname{Sel}_2(E/F)`$ by nonzero localization. One may add arbitrary further pairs obeying the first three rules.

To justify detection, $`F`$ and $`\mathbb Q(E[4])`$ are disjoint: each nontrivial quadratic subfield of $`F`$ ramifies outside $`S`$, and the division field is unramified there. Suppose a Selmer homomorphism over $`F`$ vanishes on every element of $`G_F`$ with invertible $`H`$. It then factors through $`W`$ and is the restriction of the same function of $`H`$ over $`\mathbb Q`$. This rational class is unramified off $`S`$ and locally Kummer on $`S`$ by complete splitting there. Thus it belongs to $`V`$, contradicting (1) unless it is zero. For each required nonzero evaluation one can take a rational prime splitting in $`F`$ by Chebotarev in a finite Galois closure over $`\mathbb Q`$, choosing the place giving the requested Frobenius element. The governing extensions here are unramified outside $`S`$ and the primes in earlier blocks. Rule 3 is consequently compatible, since the square root of a nonempty product of earlier pairs in this **same** block ramifies at fresh primes. One can choose first entries greedily until the common kernel is zero.

After choosing $`p`$, take $`p'`$ with matching Frobenius in the finite compositum of the indicated Galois fields, the fields for the $`\mathcal A_l`$, and the cyclotomic fields for the finite primes in $`S`$, modulus 8, and all preceding primes. This ensures both directions of the symbols by reciprocity, and the square conditions on $`S`$. Each step admits infinitely many choices. In particular the lower bounds on the first $`h`$ multiplicities can be prescribed in advance by increasing the successive even $`k_i`$.

## 3. The local equations

At a good odd prime $`p`$ the original Kummer image is the unramified condition. Suppose $`p\mid d`$. At a split place over $`p`$ of an earlier field, the Kummer image for $`E_d`$ is a graph over the tame inertia value in $`M`$. Indeed take the Kummer class of $`T\in M`$, choosing a geometric half in $`E[4]`$. Its twisted value at $`g`$ is $`H(g)T+\chi_d(g)T`$ in bit notation. Inertia therefore gives $`T`$, and these classes fill the local Kummer group of dimension two. Evaluate the unramified part at a lift of Frobenius on which the character of $`p`$ itself vanishes. This yields $`(H_p+[(d/p)/p]I)T`$, with numerator $`d/p`$ and denominator $`p`$ in the Legendre bit.

For each $`p\mid d`$ let $`v_p\in M`$ be the valuation vector of a class, written as a pair of squareclasses. Removing the rational factors $`p^{v_p}`$ coordinatewise gives the residual class $`z_0`$. At these primes its Frobenius evaluations $`u_p`$ have to satisfy
```math
H_p v_p+\sum_{\substack{q\mid d\\q\ne p}}
                                      [q/p](v_q+v_p)=u_p .          \tag{3}
```
We use this equation for a product of whole blocks, possibly omitting some intermediate ones. Its matrix $`J`$ is invertible, and its restriction to the space of vectors constant on each pair is invertible there too.

To see this, remove the last pair $`p,p'`$ of the chosen list. Contributions of all preceding primes to the diagonal sum of bits at $`p`$ vanish in aggregate: each preceding whole block is a square there by complete splitting, and the rest sum to zero by rule 3. The same holds at $`p'`$. On the subspace where the last two coordinates are equal, their contributions at earlier primes cancel by rule 2, as do the two new diagonal bits there. On the kernel of the map to the shorter list the operator is $`H_p`$. On the quotient by this subspace of equal coordinates it acts on the difference by
```math
H_p+([p/p']+[p'/p])I=H_p+\operatorname{tr}(H_p)I .
```
Indeed the Weil pairing gives $`\det(1+2H_p)\equiv p\bmod4`$, so the trace is $`[-1/p]`$, and $`p,p'`$ agree modulo four. The displayed matrix is the adjugate of $`H_p`$ in dimension two and hence invertible. Induction **removes a suffix of whole pairs within the current block**, leaving the other included blocks intact until that block is exhausted. Thus the use of rule 3 is valid at every removal. This proves full invertibility. Pairwise constant vectors are carried to pairwise constant vectors by matching of all earlier columns, cancellation of all later pairs and equality of the two $`H`$'s. Injectivity on this subspace proves the second assertion.

## 4. Preservation and transfer

Over $`\mathbb Q`$, any Selmer class on $`E_d`$ after removal of its factors on $`d`$ as above belongs to $`\mathcal A_0^2`$. The right side of (3) is pairwise constant. For the first block as well, rational classes supported on $`S`$ evaluate equally by the congruences in rule 2, which may always be enforced by taking the same residue classes modulo 8 and all finite odd primes in $`S`$. Thus the solution is unique and constant on the pairs. The rational factors removed are squares on $`S`$; the twisted curve there also has the original condition. Elsewhere $`z_0`$ is unramified. Hence $`z_0\in V`$, and conversely every $`z_0\in V`$ gives a unique such Selmer class by solving (3). This proves the first equality in (2).

For $`F=F_{i-1}`$ and $`d`$ a product of blocks strictly after $`i`$, the common Selmer space on $`E_d,E_{dn_i}`$ over $`F`$ is zero. The proof of §4 of the congruent tower note applies with (3) here. In detail, a nonzero invariant vector would have constant valuation vectors at the places over each $`p\mid d`$ since these primes split in $`F`$. Remove their rational factors to obtain $`z_0\in\mathcal A_{i-1}^2`$. The matching at selected places of $`F`$ in rule 2 now gives pairwise constant evaluations of $`z_0`$ for the primes of $`d`$. By (3) the removed factors are products of pairs. They are squares on $`S`$ and at the primes of $`n_i`$. This puts $`z_0`$ in $`\operatorname{Sel}_2(E/F)`$. It vanishes at all places over $`n_i`$ by transversality for the common vector there. Rule 4 then forces $`z_0=0`$, and (3) kills the valuation vectors. A nonzero intersection must contain an invariant vector since the Galois group is a two-group. This proves the assertion.

Use logarithms to base two of the normalized Selmer counts $`s_{i,d}(a)`$ at $`2^a`$ over $`F_i`$ for the curve $`E_d`$. The norm dimensions and torsion correction are as in (5) of the congruent tower note. Hence
```math
s_{i,d}(a+1)=2^i k_i-4+
             s_{i-1,d}(a)+s_{i-1,dn_i}(a).
```
At the top the first $`h`$ differences at levels $`j=1,\ldots,h`$ are $`2^h k_{h-j+1}-2^{j+1}`$. The subsequent differences are sums over all rational constituents of the differences at levels $`j-h`$, beginning with $`2^h(m-2)`$ since the rational two-torsion dimensions are two. Drops of the differences count exactly the finite-quotient multiplicities, proving (2). This argument makes no assumption on the higher rational twist Selmer groups.

## 5. A rank-two rational base

Take $`E:y^2=x(x-10)(x-17)`$, $`S=\{\infty,2,5,7,17\}`$. In the usual Kummer coordinates $`(x,x-10)`$ the classes of the two torsion points at 0 and 10 and the points $`(1,12),(8,12)`$ are
```math
(170,-10),\quad (10,-70),\quad(1,-1),\quad(2,-2).
```
The first two classes have coordinate characters spanning the four independent squareclasses $`-1,10,7,17`$, so $`W`$ is the entire matrix space. The four pairs are linearly independent. At infinity their images span dimension one, at 2 dimension three, and at the other three places dimension two each. Thus these images give the entire local Kummer groups by the local dimension formula. Elsewhere the condition is unramified. Enumerating the pairs on $`-1,2,5,7,17`$ with these local tests leaves exactly their span. Consequently $`m=4`$, the rank is two and $`\mathrm{Ш}(E/\mathbb Q)[2^\infty]=0`$.

Consider the two choices of first block
```math
d_1=(3\cdot227)(73\cdot97)=4822161,\qquad
          d_2=d_1(31\cdot2791)=417218191881 .
```
The program [`cassels-full-two.py`](../checks/cassels-full-two.py) checks these descents, the symbol conditions for the pairs and invertibility by evaluation on the two torsion generators. The first entries 3 and 73 leave successively four classes and one, counting zero. It also computes the two-twist Selmer groups by **direct** local equations, using the full torsion image at the new primes and the unchanged conditions on $`S`$. For $`d_1,d_2`$ both twist Selmer groups have order 16 and both intersections with $`V`$ are trivial. The two relaxed groups have orders 256 and 4096. In particular (2) gives respectively zero and four cyclic factors of exact order two over the quadratic fields. The calculation in [`cassels-full-pair.md`](cassels-full-pair.md) determines the higher factors in these examples.
