# A single possible prime in the classes 15 and 17 modulo 32

Use the notation of [`dyadic-fifth.md`](dyadic-fifth.md). At every $`a\ge6`$ the positive integer
```math
W_a=\left(\prod_{\substack{\ell\mid J_a\\
                  v_2(\ell^2-1)=5}}\ell^{v_\ell(J_a)}\right)^{4/m},
                    \qquad m=2^{a-3},
```
is either $`1`$ or a prime. In the prime case the entire part in those classes is
```math
\prod_{\substack{\ell\mid J_a\\\ell\equiv15,17\bmod32}}
                 \ell^{v_\ell(J_a)}=W_a^{2^{a-5}}.                 \tag{1}
```
Equivalently, at most one factor of the real trace order at those primes contributes to the lattice index, and its length if present is exactly one. Indeed each factor has residue degree $`2^{a-5}`$ by [`dyadic-marked.md`](dyadic-marked.md) §1. For $`s_a\mid J_a`$ the alternating pairing in [`dyadic-reflection.md`](dyadic-reflection.md) gives that $`v_\ell(s_a)`$ is also a multiple of $`2^{a-5}`$ in these classes. Hence the power in (1) belongs entirely to $`s_a`$ or entirely to $`J_a/s_a`$. This argument does not decide between those possibilities.

## 1. Finite graph criterion

Every composite possibility of [`dyadic-fifth.md`](dyadic-fifth.md) occurs at $`a\ge57`$ and has least factor $`239,241`$ or $`271`$. We prove by direct computation that these three primes do not divide $`J_a`$ for $`a\ge37`$.

Use [`dyadic-marked.md`](dyadic-marked.md) §§1–3 with $`e=4,\ b=16`$. For each row in the table take the supersingular graph at $`r`$, with cyclic level $`389`$, and mark an additional point of exact order $`16`$. A step is a degree-two quotient under which the point keeps this order. If the two initial paths prescribed by $`s=0,2`$ in §3 there, each with marked point $`(-s,1)\bmod16`$ at the root, can reach every target at depth $`n=a-4`$, the same holds with every odd multiple of these initial points. Indeed scaling commutes with all the steps and permutes the marked targets. The full labeling argument there proves
```math
\ell\mid J_a\quad\Longrightarrow\quad
                           E(\mathbb F_{r^2})[\ell]=0 .
```
The spectral estimate (2) of [`dyadic-marked.md`](dyadic-marked.md) was needed only to deduce the stated reachability. Here we verify it directly. In each row $`\ell`$ divides $`r+1-a_r`$ or $`r+1+a_r`$, contradicting the conclusion.

| $`\ell`$ | $`r`$ | $`a_r`$ | unmarked curve representatives | maximum representative depth | full depths from $`s=0,2`$ |
|---:|---:|---:|---:|---:|---:|
|239|3911|88|327|12|32, 32|
|241|1667|19|140|10|31, 31|
|271|4903|−26|409|12|33, 32|

Once all targets occur at one depth they occur at every later depth. Indeed every triple has an incoming marked step by the dual-kernel construction of [`dyadic-marked.md`](dyadic-marked.md) §2. Thus depth $`n\ge33`$ suffices for all three rows. This proves the claimed nondivisibilities and excludes every composite candidate, giving (1).

## 2. Certificate

Use [`dyadic-reach.py`](../checks/dyadic-reach.py) with [`dyadic-graph.py`](../checks/dyadic-graph.py) alongside, Python 3.10 or later and a C++17 compiler supporting 128-bit unsigned integers. Run with assertions enabled, for instance

```bash
g++ -std=c++17 -O3 -Wall -Wextra dyadic-reach.cc -o dyadic-reach
python3 -B dyadic-reach.py ./dyadic-reach
```

Extra prime arguments after the executable select rows. The program checks the traces by direct point counts. It uses the quaternionic formulas of [`dyadic-graph.md`](dyadic-graph.md) §3, including the mass and tangent checks. Only isomorphisms and degree-two arrows are required here. The two optimizations for enumeration are as follows.

* To enumerate norm $`d`$ in the quaternion coordinates there, group the possible pairs $`C,D`$ by $`C^2+D^2`$. For each nonnegative $`A`$ the possible $`B`$ must satisfy $`B^2\equiv4d-A^2\bmod r`$. Since $`r\equiv3\bmod4`$, taking the $`(r+1)/4`$-th power and both signs gives the roots when the right side is a square. Test the square, enumerate nonnegative lifts in range, and use the grouped pairs before applying the original parity and sign conditions.
* For target depth $`c`$, the two columns of the Tate numerator matrix must be in the target line modulo $`2^c`$. Divide out the common power $`2^t`$ of its entries, stopping at $`t=c`$. If $`t<c`$ a primitive column of the result determines the target line modulo $`2^{c-t}`$. Index each candidate by that line and its modulus, with a single bucket if $`t=c`$. A query takes all buckets compatible with the target line, then applies the original exact tests in [`dyadic-graph.py`](../checks/dyadic-graph.py). Thus the index only removes incompatible candidates.

For each initial path the Python program follows $`(1,s)`$ to depth four, transporting the level line and marked point. On a tangent arrow $`M`$ the residual cyclic kernel column changes by $`v\mapsto Mv/2`$ as in [`dyadic-graph.md`](dyadic-graph.md), whereas the marked point changes by $`P\mapsto MP\bmod16`$. The tangent precision is at least $`43-2\cdot12=19`$ bits, sufficient for the four steps and subsequent marked updates.

The C++ calculation retains actual level lines on each representative, with a set of possible points modulo the scalar signs. There are $`(16^2-8^2)/2=96`$ such point classes. For every arrow it permutes the $`390`$ level lines by the induced projective action and maps each input point by its Tate matrix modulo $`16`$, dropping nonprimitive images. Exactly $`32`$ point classes drop out per degree-two arrow, those whose order-two multiple is killed. The code represents sets by bit masks and tabulates the action on twelve groups of eight bits by union of singleton images.

At each depth also close under all automorphisms of each representative, acting on both markings. This permits every choice of representative isomorphism and preserves the represented triples. Conversely every outgoing quotient appears because one map per kernel is available and all other identifications differ by automorphisms. The next layer is computed from an empty array by taking the union of the resulting images. In particular, a state reached at an earlier layer is counted again only when reached at exactly the new depth. The reported full depths are tested by equality with the entire 96-bit mask for every representative and every level line.

The companion calculation is in [`dyadic-reach.cc`](../checks/dyadic-reach.cc).
