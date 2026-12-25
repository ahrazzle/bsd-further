# Reproducing the calculations

Run the commands in this directory. The main checks use Python 3, a C++20 compiler named `g++`, FLINT with Arb, and GMP with its C++ bindings. The recorded run used GCC 16.2.1, FLINT 3.6.0 and GMP 6.3.0.

## Finite congruences

```sh
python3 verify.py
```

The [verifier](verify.py) compiles [the single-prime program](moment-check.cc) and [the two-prime program](mixed-check.cc) in a temporary directory with the undefined-behavior sanitizer. It compares the outputs with all 108 rows of [finite-tests.tsv](finite-tests.tsv) and 528 rows of [mixed-tests.tsv](mixed-tests.tsv). A discrepancy or a failing program gives a nonzero exit status.

For a single prime, the columns after the order are the relation matrix in column order, the integer translates and the residue matrix in row order. For a pair, compare the last two entries modulo the third. See the [single-prime argument](../notes/finite-tests.md) and the [mixed terms](../notes/mixed-tests.md) for the normalizations. The underlying [Manin paths](fricke-check.cc) and [rational point arithmetic](rational-check.cc) are included directly by the C++ programs.

## Quadratic characters and two-Selmer groups

```sh
(
  set -eu
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/quadratic-check" && rmdir "$tmp"' EXIT
  g++ -O2 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all \
      quadratic-check.cc -lflint -lgmpxx -lgmp -o "$tmp/quadratic-check"
  "$tmp/quadratic-check"
)
python3 -B selmer-recovery-check.py
```

[The curve computation](quadratic-check.cc) uses the same interval-certified Manin edges as the [earlier check](moment-check.cc). It computes quadratic character sums and checks the predicted parity against finite-field halves and rational point denominators. The [results table](../notes/shifted-moments.md) gives the counts by curve and number of prime factors.

[The Python check](selmer-recovery-check.py) requires Python 3.10 or later with assertions enabled. It exhausts ambient dimensions one through four for the [binary reconstruction and distance bounds](../notes/selmer-recovery.md) and tests larger examples with a fixed seed. It uses a finite linear algebra model. Constructing the governing fields and finding primes with the prescribed Frobenius elements are separate steps in the proposed arithmetic argument.

## Interval estimates

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -f "$work/radii" && rmdir "$work"' EXIT
  g++ -std=c++20 -O2 -fsanitize=undefined -fno-sanitize-recover=all \
    descent-radii.cc -lflint -lgmpxx -lgmp -o "$work/radii"
  "$work/radii"
)
```

[The calculation](descent-radii.cc) prints enclosures for the periods, regulators, leading coefficients and both ratios. For 389 and 5077 it reports `both absolute errors below 10^-90`. The interpretation requires the point bases and bounds discussed in [the descent note](../notes/descent-radii.md).

## Pairings, descents and periods

Run the examples from this directory. The Python scripts use the standard library and require assertions to be enabled. Several of them import a neighboring script. The C++ models test finite algebra. The proof that a chosen model describes a Selmer complex is a separate question.

```bash
set -e
build=$(mktemp -d)
for name in higher patch quadratic uniform
do
    g++ -std=c++20 -O3 -Wall -Wextra "cassels-$name-check.cc" -o "$build/$name"
    "$build/$name"
done
for name in biquadratic-check tower-check congruent congruent-tower congruent-five full-two full-pair period-field odd
do
    python3 -B "cassels-$name.py"
done
python3 -B quadratic-third-check.py
gp -fq -s 200000000 cassels-three.gp
```

The last program should print `Both certificates passed`. It checks the two octic fields, the cubic identities, valuations and local tests used in [the three-descent](../notes/cassels-three.md). It makes no assertion about the order of the full three-primary group.

The following commands continue in the same shell. They use FLINT with Arb, GMP and MPFR. They regenerate the period table in the temporary directory and compare it with the retained table before the longer integer path sums. Run the last command from this directory so it can open [the table](cassels-period-table.txt).

```bash
for name in congruent-analytic full-analytic
do
    g++ -std=c++20 -O3 -Wall -Wextra "cassels-$name.cc" -o "$build/$name" -lflint -lgmp -lmpfr
done
"$build/congruent-analytic"
"$build/full-analytic" --table "$build/edges.txt"
cmp "$build/edges.txt" cassels-period-table.txt
g++ -std=c++20 -O3 -Wall -Wextra cassels-period-path.cc -o "$build/paths"
"$build/paths" 4822161 86367369 15121
```

See the [period argument and its hypotheses](../cassels.md) for the meaning of the final three integers. The path count for 86367369 exceeds 1.8 billion on the half list. The original table contains 13,824 entries.

## Three-descent and the conductor-27 test

Run from this directory in Bash. The GP scripts use PARI/GP 2.19.1. Each GP command starts a fresh session and several read a neighboring script. The [finite comparison](three-bound-check.py) accepts a period-path log as an optional argument. For that check, save the output of the preceding three-argument command in the section on pairings.

```bash
set -e
python3 -B three-bound-check.py
python3 -B cassels-companion.py
python3 -B cassels-four.py
for name in lines units incidence nine base-three
do
    gp -fq -s 240000000 "cassels-$name.gp"
done
gp -fq -s 240000000 cassels-class.gp
```

The units and order-nine programs use the proposed class data to find products of generators and then check fractional ideal equalities by prime factorization. The last command separately checks the common quartic field and gives **conditional** data on the two larger octic fields. It does not certify either octic class number. In the smaller line field for the rational base, `bnfcertify(bn,1)` establishes an upper bound on the class group by proving it is a quotient of the proposed group.

```bash
build=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -O3 companion-three.cc -o "$build/odd" -lflint -lgmp -lmpfr
"$build/odd"
```

The [imaginary period program](companion-three.cc) checks 13,824 intervals, the path from zero to one third and 5,697,288 edges after pairing opposite numerators. The output vector shifted by one begins `0 648 4848 18216 31472`. See [the proof attempt](../notes/companion-three.md) for why the last number being a unit at three matters. The computation alone cannot bound a Selmer group.

The [real calculation](../notes/cassels-companion-analytic.md) gives separate commands for the point lattice, the prime traces and the second derivative. The intermediate prime file has 3,113,842 lines and takes about 42 MiB. Its expected SHA-256 digest is in that note.

## Tame characters and determinants

Run in this directory with Python 3 and the standard library. The [augmentation calculation](tame-augmentation.py) checks exact orders and the ranks of two interpolation matrices over the field of three elements. The [binary forms](tame-plane.py) use the same [period table](cassels-period-table.txt) with independent backward paths. The [Smith tests](tame-towers.py) work modulo explicit powers of the coefficient prime. The last test in that script sums the paths at conductor 501877.

```bash
set -e
python3 -B tame-augmentation.py
python3 -B tame-plane.py
python3 -B tame-towers.py
python3 -B tame-bockstein.py
```

The [height calculation](tame-bockstein.py) uses [the 9,591 witnesses](prime-selmer.csv). It compares rational denominators and the finite section formula for the eight rows with auxiliary prime at most 103. It then checks the leading scalar at every row. For a quicker test pass `--limit 500 --direct 0` to the height calculation and `--skip-paths` to the Smith tests. The full checks use the cohomological comparisons as proposed mathematical inputs.

### Higher powers of 11 and the ordinary coefficient

Use Python 3.11 or newer with assertions enabled, cypari2 and a C++17 compiler supporting 128-bit integers. The [strict point lattice](../notes/tame-border.md), [two finite Tate pairings](../notes/tame-blocks.md), [higher moments](../notes/tame-precision.md) and [ordinary computation](../notes/tame-ordinary.md) all use the connected real period convention. From this directory run the following in Bash.

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build"/tame-{border,precision,ordinary} && rmdir "$build"' EXIT
  for name in border precision ordinary
  do
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
      -fsanitize=undefined -fno-sanitize-recover=all \
      "tame-$name.cc" -o "$build/tame-$name"
  done
  python3 -B tame-border.py --program "$build/tame-border"
  python3 -B tame-blocks.py
  python3 -B tame-precision.py --program "$build/tame-precision"
  python3 -B tame-sigma.py --pari
  python3 -B tame-splitting.py
  python3 -B tame-ordinary.py --program "$build/tame-ordinary" --depth 4
  # Optional, can take hours
  # python3 -B tame-precision.py --program "$build/tame-precision" --first 8 --last 9
)
```

Omit the `--program` arguments for quick checks against the recorded values. The [ordinary data](tame-ordinary.txt) contain 180 moments, checked also by independent direct sums. The standard-library [height calculation](tame-sigma.py) can run without `--pari`. The [separate coefficient check](tame-splitting.py) computes the ordinary slope without a Frobenius matrix. The optional PARI comparison tests the short equation and ten coordinate changes, including the discrepancy seen with PARI 2.19.1 and explained in [the height note](../notes/tame-sigma.md).

## Norms and the degree-nine field of conductor 19

From this directory, run Python 3.10 or later with assertions enabled. The first program recomputes both half sums for the twist by 4937 from [the real period table](cassels-period-table.txt). The second checks the local data, recorded signed sums, determinants and valuations for [the auxiliary CM extensions](../notes/tame-hilbert.md).

```sh
python3 -B tame-norm-example.py
python3 -B tame-hilbert.py
```

For all twelve path sums use C++20 and FLINT 3 with GMP and MPFR. The full run takes several minutes on one CPU. The [program](tame-hilbert.cc) uses [the imaginary-period algorithm](companion-three.cc) and [the real-period algorithm](prime-selmer.cc). For example, in Bash use a new build directory.

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build/hilbert" && rmdir "$build"' EXIT
  g++ -std=c++20 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
    tame-hilbert.cc -o "$build/hilbert" -lflint -lgmp -lmpfr
  python3 -B tame-hilbert.py --program "$build/hilbert"
)
```

The calculation determines the valuation of the complex quotient after the common periods cancel. It does not check the interpolation of the two integral functions or the Selmer argument.

## Rank-zero twists and a ramified cubic

Run in this directory with Python 3.10 or later and assertions enabled. The [triples](tame-triples.py) test the local binary descent and all seven nonempty products of three explicit discriminants. The [cubic](tame-ramified.py) uses [the period table](cassels-period-table.txt) and [backward paths](prime-selmer.py).

```sh
python3 -B tame-triples.py
python3 -B tame-ramified.py
```

The two half sums for the twist by 793 are 64 at conductor 793 and $`126+132\zeta_3+126\zeta_3^2`$ at conductor 15067. The code verifies these sums and the finite reduction and signature data. [The proposed order of Sha over the cubic field](../notes/tame-ramified.md) also uses the rational rank-zero formula, local duality and the integral Selmer comparison.

## Actions in towers ramified at one prime

From this directory run the following with Python 3.10 or later and assertions enabled.

```sh
python3 -B tame-symmetric.py
python3 -B tame-13790-action.py
python3 -B tame-excess.py
```

The first checks the [cochain calculation](../notes/tame-symmetric.md), matrix counts and finite models of [the growth formula](../notes/tame-single.md). The second uses both coefficient rows of the interval program below to recover [the two actions at conductor 13790](../notes/tame-13790-action.md). To recompute the rows, replace the final invocation of the compiled program below by `python3 -B tame-13790-action.py --program "$build/lift13790"`. The last script uses [the integral table](cassels-period-table.txt) to check the [fourth-order examples](../notes/tame-excess.md) at 7019 and 122453. Its output includes 99 modulo 121 and 1111 modulo 1331 for the action parameter. The scripts do not verify the cohomological or analytic comparisons.

## Prescribed cyclic towers and a nontrivial rational group

From this directory, use Python 3.10 or later with assertions enabled.

```sh
python3 -B tame-transfer.py
python3 -B tame-prescribed.py
python3 -B tame-lifting.py
```

The first program uses [the real period table](cassels-period-table.txt) for the cyclotomic coefficient and calibration in [the transfer argument](../notes/tame-transfer.md). The others run seeded finite matrix tests for [the prescribed towers](../notes/tame-prescribed.md) and [the extension with old elementary divisors](../notes/tame-lifting.md). The scripts test the algebra of the proposed models. Prime selection, Selmer duality and the characteristic divisibility are separate arguments.

For [the rank-zero example at conductor 13790](../notes/tame-13790.md), build with C++20 on a platform with 64-bit `long`. Use FLINT 3, GMP and MPFR. In Bash run

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build/lift13790" && rmdir "$build"' EXIT
  g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic \
    -fsanitize=undefined -fno-sanitize-recover=all \
    tame-13790.cc -o "$build/lift13790" -lflint -lgmp -lmpfr
  "$build/lift13790"
)
```

This should print 484 for twice the real central ratio, 3900 for the calibration and final quadratic coefficients 6, 6 and 3 modulo 11 for denominators 121, 23 and 727. The calculation includes point counts and interval evaluation of the real symbols.

## Two cyclic cubic fields and their compositum

Run `python3 -B tame-cubic.py` from this directory using Python 3.11 or later with cypari2 and PARI. The [driver](tame-cubic.py) uses the modular symbols from [the plane calculation](tame-plane.py) and the following three GP files.

* [The cubic tests](tame-cubic.gp) certify the four class numbers and find new two-Selmer dimensions 2, 0, 0, 0.
* [The second descent](tame-cubic-four.gp) checks the sextic basis, the 34-by-34 matrix of rank 25, the conic witnesses, the fractional ideal equalities and two rows of pairing signs. Its last sign is negative.
* [The conic reconstruction](tame-cubic-search.gp) gives the same three large tangent points using smaller witnesses from the cubic field.

The [comparison](../notes/tame-cubic.md) distinguishes the unconditional finite checks from the theorem inputs and the proposed odd-primary argument. The compositum ratio is 1,296.

## Auxiliary primes and cyclic extensions

Run from this directory. The [finite field examples](prime-selmer-fields.py) need only Python 3, the neighboring [checker](prime-selmer.py) and the [period table](cassels-period-table.txt). They use backward paths, exact determinants and arithmetic in the 29th cyclotomic field. The last line gives unit rank 7 and descent rank 18.

```bash
set -e
python3 -B prime-selmer-fields.py
build=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra prime-selmer.cc -o "$build/prime"
"$build/prime" 500 > "$build/start.csv"
python3 -B prime-selmer.py --limit 500 --sample 500 "$build/start.csv"
```

The [complete table](prime-selmer.csv) contains 9,591 rows and has SHA-256 `2a1191d13ae89da885923d4713dd42538211128c1947508964e73b3f79976288`. The short check below uses cypari2 for all traces and recomputes every symbol sum through 500 with a different path algorithm. Omit `--pari` to run the remaining checks with the standard library.

```bash
sha256sum prime-selmer.csv
python3 -B prime-selmer.py --pari --sample 500
```

For the complete search use the executable from the first block. It evaluates 2,978,661,915 paths, counting each pair of opposite numerators once. The executable also accepts two bounds for a subrange.

```bash
"$build/prime" 100000 > "$build/full.csv"
cmp prime-selmer.csv "$build/full.csv"
```

For the real cyclotomic tower, the C++ programs include [the conductor-27 calculation](companion-three.cc). Use FLINT with Arb, GMP, MPFR and PARI/GP for the separate point computation. The two determinant scripts check finite data and evaluate the proposed growth identities through layer 100.

```bash
set -e
build=$(mktemp -d)
for suffix in '' -four -cubic
do
    g++ -std=c++20 -O3 -Wall -Wextra "cassels-cyclotomic$suffix.cc" \
        -o "$build/levels$suffix" -lflint -lgmp -lmpfr
    "$build/levels$suffix" > "$build/output$suffix"
done
python3 -B cassels-cyclotomic.py "$build/output"
python3 -B cassels-cyclotomic-groups.py "$build/output"
python3 -B cassels-cyclotomic-four.py "$build/output-four"
python3 -B cassels-cyclotomic-cubic.py
python3 -B cassels-cyclotomic-two.py
gp -fq cassels-cyclotomic-cubic.gp
cat "$build/output-cubic"
```

The [cubic calculation](../notes/cassels-cyclotomic-cubic.md) checks a normalized interval for the twist by −3. The interval does not certify exact equality. The [all-layer claim](../notes/cassels-cyclotomic-four.md) requires the separate integral proof.

## The dyadic tower at conductor 389

From this directory, use Python 3.10 or later with assertions enabled.

```sh
python3 -B dyadic-depth.py
python3 -B dyadic-control.py
python3 -B dyadic-derivative.py
python3 -B dyadic-quartic.py
```

The first three check the interval bounds, small layers and a finite adjacency relation for [the tower](../notes/dyadic-tower.md). The fourth checks the height inequalities, small-coordinate exclusion, explicit point and tail estimates in [the quartic calculation](../notes/dyadic-quartic.md). To recompute the truncated derivative, use C++20 with FLINT 3, GMP and MPFR. In Bash run

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build/quartic" && rmdir "$build"' EXIT
  g++ -std=c++20 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
    dyadic-quartic.cc -o "$build/quartic" -lflint -lmpfr -lgmp
  "$build/quartic"
)
```

The sum uses 5,795 traces and 9,278 nonzero terms. Its enclosure lies strictly between 19 and 20. The calculations do not verify the Selmer arguments or the height formula for character sums.

### The next two fields

For the [octic bound](../notes/dyadic-octic.md) and the [degree-sixteen formula](../notes/dyadic-sixteen.md) run

```sh
python3 -B dyadic-octic.py
python3 -B dyadic-sixteen.py
python3 -B dyadic-saturation.py
```

The octic check eliminates 1,205,128 pairs. The next program bounds the duplication error by subdivision, eliminates 1,205 numerators against 12 denominators and bounds two derivative tails. Both use integer and rational arithmetic. The [saturation calculation](../notes/dyadic-saturation.md) checks the field, point, Gram determinant and all 60 residue conditions on the possible index. Its use of the short-point bound is explained in the note.

For the two primitive derivative means use the same libraries as for the quartic calculation. The mean at a prime can vanish when some multiples contribute. The programs check every relevant multiple before skipping a large prime.

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build/octic" "$build/sixteen" && rmdir "$build"' EXIT
  for layer in octic sixteen
  do
    g++ -std=c++20 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
      "dyadic-$layer.cc" -o "$build/$layer" -lflint -lmpfr -lgmp
    "$build/$layer"
  done
)
```

The partial means lie in the intervals $`(15,16)`$ and $`(21,22)`$. The programs check finite arithmetic and bounds. They do not check the Gross–Zagier input or the Selmer theorems.

### Rank seventeen

The [degree-32 field](../notes/dyadic-rank-seventeen.md) uses an explicit point, eight height intervals, [447 residue fields](dyadic-rank-seventeen.txt) and a primitive derivative mean. Use Python 3.10 or newer with assertions enabled, a C++20 compiler and FLINT 3 with GMP and MPFR. The programs reuse the octic, quartic and degree-sixteen calculations in this directory.

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build/mean" && rmdir "$build"' EXIT
  python3 -B dyadic-rank-seventeen.py
  g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic \
    -fsanitize=undefined -fno-sanitize-recover=all \
    dyadic-rank-seventeen.cc -o "$build/mean" -lflint -lmpfr -lgmp
  "$build/mean"
)
```

The first program checks the field and point equations, the covolume interval, all 3,531 tests at 445 possible prime factors of the odd index and the two derivative tail bounds. It certifies each finite point count directly or by point orders and the Hasse interval. The second program encloses the partial mean strictly between 26 and 27 using 5,416 traces and 12,497 nonzero terms. The analytic and Selmer inputs remain separate.

### The supersingular graph and the height bounds

Run from this directory with Python 3.10 or later and a C++17 compiler. Keep assertions enabled. For example, in Bash use

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build/dyadic-linear" && rmdir "$build"' EXIT
  g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
    -fsanitize=undefined -fno-sanitize-recover=all \
    dyadic-linear.cc -o "$build/dyadic-linear"
  python3 -B dyadic-graph.py "$build/dyadic-linear"
  python3 -B dyadic-uniform.py
)
```

The [graph calculation](../notes/dyadic-graph.md) should finish with `remaining {}`. Integers after the helper path restrict the test to selected primes in its table. The helper searches for a cyclic vector with a fixed seed and verifies the recurrence and its degree. The Python script checks all the original Hecke rows, the stopping criterion and the extra reductions at 11, 17 and 19. The final program verifies the numerical bounds in the [height argument](../notes/dyadic-uniform.md) with rational arithmetic. The [specialization and mixing arguments](../notes/dyadic-nonvanishing.md) and the [height lower bounds](../notes/dyadic-minimum.md) also require mathematical inputs beyond these checks.

### Two more residue classes at conductor 389

The [two-direction calculation](../notes/dyadic-pell.md) includes 711 finite order witnesses. The [short derivative bound](../notes/dyadic-short.md) and [two additional levels](../notes/dyadic-bridge.md) use C++17 and signed 128-bit integers. The [modular equation](../notes/dyadic-siblings.md) uses `dyadic-uniform.py`. The [last five primes](../notes/dyadic-fricke.md) require `dyadic-graph.py` and the existing linear algebra helper.

Use Bash, Python 3.10 or later, and a compiler supporting the stated integer type. Keep assertions enabled. The last command can take several minutes.

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build"/dyadic-{short,bridge,linear} && rmdir "$build"' EXIT
  python3 -B dyadic-pell.py
  for name in short bridge linear
  do
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
      -fsanitize=undefined -fno-sanitize-recover=all \
      "dyadic-$name.cc" -o "$build/dyadic-$name"
  done
  "$build/dyadic-short"
  "$build/dyadic-bridge"
  python3 -B dyadic-siblings.py
  python3 -B dyadic-fricke.py "$build/dyadic-linear"
)
```

The final program should give periods 628, 130, 2,538, 130 and 1,170 at primes 71, 73, 89, 103 and 137 respectively. It also accepts a subset of these primes after the helper path. These checks concern the odd part of the new point index. The relative formula uses additional arithmetic inputs recorded in the notes.

### Marked isogenies, CM specialization and four dyadic depths

Use the programs in this directory with assertions enabled. The Python checks use Python 3.10 or later and the standard library. The graph code needs a C++17 compiler with support for 128-bit integers. The two Euler product bounds in [the finite list](../notes/dyadic-fifth.md) are also asserted in `dyadic-bridge.cc`.

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build"/dyadic-{bridge,linear,reach,osculation,frames} && rmdir "$build"' EXIT
  for name in bridge linear reach osculation frames
  do
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
      -fsanitize=undefined -fno-sanitize-recover=all \
      "dyadic-$name.cc" -o "$build/dyadic-$name"
  done
  "$build/dyadic-bridge"
  python3 -B dyadic-thirty-two.py "$build/dyadic-linear"
  python3 -B dyadic-fifth.py
  for name in reach osculation frames
  do
    python3 -B "dyadic-$name.py" "$build/dyadic-$name"
  done
  python3 -B dyadic-units.py
)
```

| Calculation | Expected evidence |
| --- | --- |
| [The two primes 79 and 113](../notes/dyadic-thirty-two.md) | Cycles of lengths 380 and 501 |
| [Simultaneous bound](../notes/dyadic-marked.md) and [candidate products](../notes/dyadic-fifth.md) | Finite order witnesses and eight composite possibilities |
| [Reachability with a point of order 16](../notes/dyadic-reach.md) | The marked steps reach every target by depth 33 in the three cases |
| [Common zeros](../notes/dyadic-osculation.md) and [additional frames](../notes/dyadic-frames.md) | Modular series rank checks at 108 and 171 primes respectively |
| [Four depths at once](../notes/dyadic-units.md) | Vertices of the unit regions and positivity of the quadratic forms |

The [split](../notes/dyadic-ordinary.md) and [inert](../notes/dyadic-deformations.md) specialization arguments also need the mathematical inputs specified there.

### Degree 64 and the seventh layer

Use Python 3.10 or newer with assertions enabled, cypari2, a C++20 compiler and FLINT 3 with GMP and MPFR. Keep the earlier dyadic programs in this directory. The pipeline supplies prime traces from PARI for the interval program to verify.

```bash
(
  set -eo pipefail
  build=$(mktemp -d)
  trap 'rm -f "$build"/dyadic-{seventh,rank-thirty-three} && rmdir "$build"' EXIT
  for name in seventh rank-thirty-three
  do
    g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic \
      -fsanitize=undefined -fno-sanitize-recover=all \
      "dyadic-$name.cc" -o "$build/dyadic-$name" -lflint -lgmp -lmpfr
  done
  python3 -B dyadic-seventh.py | "$build/dyadic-seventh"
  python3 -B dyadic-green.py
  python3 -B dyadic-packing.py
  python3 -B dyadic-rank-thirty-three.py
  "$build/dyadic-rank-thirty-three"
)
```

The [moments](../notes/dyadic-seventh.md) use 281,402 supplied traces. The program checks bounds of 29.74, 24.33 and 18.31 for the three grouped means. The [archimedean bound](../notes/dyadic-green.md) and [four Poisson sums](../notes/dyadic-packing.md) restrict the prime divisors of the index. The [point calculation](../notes/dyadic-rank-thirty-three.md) checks a field tower, the coordinates of sixteen points, four CM arguments and the abscissa comparison using 32,768 Fourier coefficients.

### Local divisibility in degree 64

Keep the programs for the preceding layers in this directory. Use Python 3.10 or later with assertions enabled, cypari2 for the trace supply and a little-endian C++20 compiler with 128-bit integer support. From Bash, the following checks the [packing bound](../notes/dyadic-ternary.md), all 16 factors at 127, the matrix and an initial range of the [local test](../notes/dyadic-sieve-local.md).

```bash
(
  set -eo pipefail
  build=$(mktemp -d)
  trap 'rm -f "$build/verify" && rmdir "$build"' EXIT
  python3 -B dyadic-ternary.py
  python3 -B dyadic-sieve-127.py
  python3 -B dyadic-sieve-local.py --matrix | cmp - dyadic-sieve-matrix.inc
  g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic \
    -fsanitize=undefined -fno-sanitize-recover=all \
    dyadic-sieve-local.cc -o "$build/verify"
  python3 -B dyadic-sieve-local.py 2 500000 | "$build/verify" 2 500000
)
```

Expect 323 accepted polynomial subintervals, 16 nonzero projections at 4507, and 2,859 candidates with 36 direct counts, one alternate addition and one referral to the separate check. No prime in that range is unresolved. For a full run, omit both pairs of range arguments or use matching, disjoint half-open intervals covering $`[2,3\,633\,047\,000)`$. The full check is substantial. A production build can omit the sanitizer flags and add `-fopenmp` with `OMP_NUM_THREADS` set to the intended thread count. The verifier returns status 2 for any unresolved case. An input or arithmetic error also prevents success.

### Full degree-64 replay

The [saturation argument](../notes/dyadic-sieve-replay.md) uses 37 disjoint half-open intervals. With Python 3.10 or later, assertions enabled and cypari2 available, the following runs the independent prime count, [integral basis check](../notes/dyadic-rank-thirty-three-basis.md) and [separate division-polynomial calculation](../notes/dyadic-sieve-division.md). The first command only needs the standard library.

```bash
(
  set -e
  python3 -B dyadic-sieve-replay.py
  python3 -B dyadic-rank-thirty-three-basis.py
  python3 -B dyadic-sieve-division.py
  python3 -B dyadic-sieve-127.py
)
```

To repeat **all local rank tests** from fresh traces, run the longer calculation below as well. Use a little-endian machine and a compiler supporting 128-bit integers. The optional OpenMP flags select two workers. For a single range, append `--block 36` to the last command, replacing 36 with any index from 0 through 36. Block 36 is the shortest and has 93,611 primes.

```bash
(
  set -eo pipefail
  build=$(mktemp -d)
  trap 'rm -f "$build/verify" && rmdir "$build"' EXIT
  python3 -B dyadic-sieve-local.py --matrix | cmp - dyadic-sieve-matrix.inc
  g++ -std=c++20 -O3 -march=native -Wall -Wextra -fopenmp \
      dyadic-sieve-local.cc -o "$build/verify"
  export OMP_NUM_THREADS=2
  python3 -B dyadic-sieve-replay.py --probe "$build/verify"
  python3 -B dyadic-sieve-replay.py --replay "$build/verify"
)
```

The [table](dyadic-sieve-ranges.tsv) gives the candidate count and four counters per interval, followed by SHA-256 digests of the input and output. The 36 direct trace counts are included among the 10,833,484 primes. Expect six alternate additions, one referral to the separate check at 127 and zero unresolved cases. The replay regenerates the streams one block at a time, so it does not require any stored trace files. Use `--receipts DIRECTORY` instead of `--replay VERIFIER` to check existing pairs of `traces-START.bin` and `local-INDEX.out` files, with `START` equal to 100,000,000 times the zero-based index even in the first block. This last option only compares saved data.

### Four rational twists at conductor 389

Run these checks in this directory with Python 3.10 or later, using the standard library and leaving assertions enabled.

```bash
python3 -B -Werror dyadic-norm-seven.py
python3 -B -Werror dyadic-base-direct.py
```

The [quartic test](../notes/dyadic-norm-seven.md) checks local signs at two, four roots at 331 and 416 eligible primes through 10,000. The proposed density is a separate claim. The [four-twist calculation](../notes/dyadic-base-direct.md) encloses two periods, two heights, two central values and two first derivatives. These checks leave the proposed pairing, CM trace and descent arguments for review.

An optional floating-point check with PARI/GP 2.19.1 computes the periods and L-values independently and compares them with the Python intervals. It also checks each conductor, root number and Tamagawa product.

```bash
gp -q -f -s 100M dyadic-base-direct.gp
```

### Real reflection and the quartics

Run both commands with assertions enabled in Python 3.10 or later. They use the standard library.

```bash
python3 -B dyadic-real-quartic.py
python3 -B dyadic-even-reflection.py
```

The [quartic check](../notes/dyadic-real-quartic.md) verifies the three points, the discriminants, the local witnesses at real and dyadic places, the slopes and their norm data. The odd parts modulo four are 1, 1, 3 at two and 3, 3, 1 from the odd primes. The [integral module check](../notes/dyadic-even-reflection.md) varies the rational terms in the norm relation in four models through layer seven. It tests both signs of the lattice, the surviving norm classes and the transition maps. The proof for arbitrary layers is in the note.

### Two congruence classes in the dyadic tower

Use Python 3.10 or later and a C++17 compiler with assertions enabled. Run in this directory. The earlier frame calculation uses the same executable.

```bash
(
  set -eu
  build=$(mktemp -d)
  trap 'rm -f "$build/frames" && rmdir "$build"' EXIT
  g++ -std=c++17 -O2 -Wall -Wextra dyadic-frames.cc -o "$build/frames"
  python3 -B dyadic-combined.py "$build/frames"
  python3 -B dyadic-forward.py
  python3 -B dyadic-rigidity.py
)
```

The [height bounds](../notes/dyadic-combined.md) use two sets of 144 vertices, a norm search and frame ranks at 42 primes with both cusp choices. The [walk estimate](../notes/dyadic-forward.md) checks four polynomial inequalities by exact subdivision. It also checks the six remaining norm cases at level 43. The [derivative criterion](../notes/dyadic-rigidity.md) has separate checks of the trace multipliers and two relative density bounds. The scripts do not supply a nonvanishing witness for the criterion.

### Ordinary reduction and the eighth layer

Run here with Python 3.10 or later and assertions enabled. The two ordinary checks use the standard library. The moment calculation needs `cypari2` for the trace supply, a C++20 compiler, FLINT 3, GMP and MPFR.

```bash
(
  set -euo pipefail
  python3 -B dyadic-functions.py
  python3 -B dyadic-specialize.py
  build=$(mktemp -d)
  trap 'rm -f "$build/eighth" && rmdir "$build"' EXIT
  g++ -std=c++20 -O3 -Wall -Wextra dyadic-eighth.cc \
      -lflint -lgmp -lmpfr -o "$build/eighth"
  python3 -B dyadic-seventh.py | "$build/eighth"
  python3 -B dyadic-eighth-bounds.py
)
```

The [modular map](../notes/dyadic-functions.md) checks ranks 99, 229, 309 and 349 at 6089. The [ordinary specializations](../notes/dyadic-specialize.md) repeat those checks at four more primes and verify the nonzero classes over degree-sixteen extensions. The [moment calculation](../notes/dyadic-eighth.md) certifies 281,402 supplied traces, using 12 direct counts, and tests four strict upper bounds on character products. The last script uses rational arithmetic on the stated tail and covolume bounds.

### Height bounds at layers 9 through 42

Run in this directory with Python 3.10 or later and assertions enabled. The [program](dyadic-effective.py) uses the standard library and the earlier [forward estimate](dyadic-forward.py), [combined bound](dyadic-combined.py), [unit calculation](dyadic-units.py), [frames](dyadic-frames.py), [osculation](dyadic-osculation.py) and [uniform estimate](dyadic-uniform.py).

```sh
python3 -B dyadic-effective.py
```

The 34 bounds are printed in tenths. The two final lists give the last layer remaining for 15 primes congruent to 15 modulo 32 and ten primes congruent to 17 modulo 32. The [argument](../notes/dyadic-effective.md) explains the rounding and the tests for excluding primes. The finite checks use the proposed [transfer identity](../notes/dyadic-transfer.md), [square-frequency calculation](../notes/dyadic-square.md), [operator identity](../notes/dyadic-quadratic.md) and [zero-frequency estimate](../notes/dyadic-scattering.md). These analytic inputs still need review.

## The curve of conductor 1088

[The reading guide](../1088.md) separates the interval certificate, finite-field arithmetic, conditional arguments and models. Use Python 3.10 or later with assertions enabled. All seven Python programs in this section use the standard library. Keep `heegner-1088.py` next to `ordinary-moment.py`, which loads its data.

```sh
(
  set -eu
  for name in heegner-1088 ordinary-moment tangent-check real-1088 \
              mixed-1088 three-tangents projective-1088
  do
    python3 -B "$name.py"
  done
)
```

| Program | Interpretation |
| --- | --- |
| [`heegner-1088.py`](heegner-1088.py) | Checks the reductions, the expansion through index 1152, the 70 vertices and a first moment of 4 modulo five. |
| [`ordinary-moment.py`](ordinary-moment.py) | Uses the same vertices with the genuine logarithmic weight. The first coefficient is 2 and the exceptional coefficients are 0, 0, 1 modulo five. |
| [`tangent-check.py`](tangent-check.py) | Finite matrix tests and a Fricke sign check. |
| [`real-1088.py`](real-1088.py) | Rational intervals for the lattice, real period and analytic coefficient. |
| [`mixed-1088.py`](mixed-1088.py) | Reduction and mixed-height calculations at five auxiliary primes. |
| [`three-tangents.py`](three-tangents.py) | The relation at 3191 and 480 invertible matrix identities. The prescribed three primes and their global point table are not computed. |
| [`projective-1088.py`](projective-1088.py) | Gaussian integer identities and two finite cyclic lattice models. |

For the newspace calculation run `gp -fq three-tangents.gp` with PARI/GP. [The script](three-tangents.gp) checks a 32-dimensional newspace, a five-dimensional eigenspace for the Hecke operator at three and the one-dimensional joint eigenspace at three and seven.

## Heegner traces at conductor 1088

Run in this directory with Python assertions enabled. [The mixed index program](mixed-index-1088.py) uses the standard library to test lattice models. The other Python calculations require cypari2 with PARI. The C++ programs require 64-bit long, FLINT with Arb, GMP and MPFR. The [quintic](tame-quintic.py), [cubic](cubic-trace.py) and [septic](septic-trace.py) checks read the respective interval sources [tame-log.cc](tame-log.cc), [cubic-log.cc](cubic-log.cc) and [septic-log.cc](septic-log.cc). Keep them together with [descent-radii.cc](descent-radii.cc) and [fricke-check.cc](fricke-check.cc).

```sh
(
  set -eu
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/trace-test" && rmdir "$tmp"' EXIT
  for name in mixed-index-1088 tame-quintic cubic-trace septic-trace
  do
    python3 -B "$name.py"
  done
  for name in tame cubic septic
  do
    g++ -std=c++20 -O2 "$name-log.cc" -o "$tmp/trace-test" -lflint -lgmpxx -lgmp -lmpfr
    "$tmp/trace-test"
  done
)
```

The programs verify the specified lattice, arithmetic, reduction and interval data. The [reading guide](../1088.md#three-fields-and-two-twists) separates the proposed leading formulas from the bounds in the degree-35 case.

## Quadratic signs at conductor 1088

Use Python 3.10 or later with assertions enabled. [The modular-symbol test](tor-examples.py) also needs cypari2 and PARI. The [coefficient test](tor-coefficients.py) uses the standard library.

```sh
python3 -B tor-examples.py
python3 -B tor-coefficients.py
```

The first program computes the four local kernels in [the example](../notes/tor-examples.md), checks the raw and corrected character sums, and tests the [quartic symbol](../notes/tor-colors.md) on 28 inert products. It uses PARI's plus symbol at level 1088 with the connected period. The second program tests the [coefficient calculation](../notes/tor-coefficients.md) through precision eight on 61 lists of primes. It uses point counts, quadratic symbols and the stated representatives of the possible central values. These are finite checks of the two different parts of the argument.

## Three twists at conductor 767228811

[The rank-two calculation](../notes/selmer-triangle.md) uses two levels of checks. From this directory run `python3 -B triangle-arithmetic.py` for the short test. It uses only the standard library in Python 3.10 or later, with assertions enabled. It verifies the cubic relation, the local bits, the auxiliary point, the small height search and rational error bounds for the two recorded integer sums. It uses the recorded bounds for the real period.

For the second arithmetic proof, run the following finite checks with Python 3.10 or later.

```sh
python3 -B triangle-small.py
python3 -B triangle-descent.py
python3 -B triangle-pairing.py
```

[The short induction](triangle-small.py) expresses each degree-one prime above seven in terms of smaller primes, through the Minkowski bound. [The ideal calculation](triangle-descent.py) bounds the class group modulo doubles by 1,789 independent relations among 1,792 generators. [The pairing check](triangle-pairing.py) tests independence at seven and the additive reductions of fourteen translated sections. These are the finite parts of the [cubic descent](../notes/triangle-descent.md) and [pairing computation](../notes/triangle-pairing.md).

To generate the sums and the real interval, use cypari2 with PARI, a 64-bit GNU C++20 compiler with 128-bit integers, FLINT 3 and GMP. The prime traces require the most time. The auxiliary binary file takes about 62 MiB and the main array takes about 1.12 GiB. The following commands use a new temporary directory and leave the output there.

```sh
(
  set -eu
  work=$(mktemp -d)
  printf 'Output directory %s\n' "$work"
  g++ -std=c++20 -O2 -Wall -Wextra triangle-check.cc \
    -lflint -lgmpxx -lgmp -o "$work/triangle"
  python3 -B triangle-traces.py > "$work/traces.bin"
  "$work/triangle" < "$work/traces.bin" > "$work/result.txt"
  cat "$work/result.txt"
  python3 -B triangle-arithmetic.py "$work/result.txt"
)
```

[The trace generator](triangle-traces.py) writes signed four-byte little-endian coefficients in increasing prime order. [The interval program](triangle-check.cc) checks initial point counts, Hasse bounds and bad-prime signs and fills the remaining coefficients by the Hecke recurrence. For the leading coefficient alone add `--leading-only` to the executable. That mode reads only the prefix through 1,060,000 and omits the two twist sums. [The rational check](triangle-arithmetic.py) with a result file requires both regenerated totals and compares them with the recorded values.

The full calculation trusts the PARI traces, the stated interval arithmetic and the mathematical bounds in the note. The interpretation via twist central values also requires the cited rank-zero inputs. The direct arithmetic route uses the cubic descent and the Cassels–Tate comparison.

## Hyperplanes on Selmer coverings

Use Python 3.10 or later from this directory, with assertions enabled. The programs use the standard library. The first imports the plane cubic weights and the third uses the section routines from the second program.

```sh
(
  set -e
  for test in covers contact dual diagonal
  do
    python3 -B "incidence-character-$test.py"
  done
)
```

| Calculation | Finite checks |
| --- | --- |
| [Residual quadratic](../notes/incidence-character-covers.md) | 101 quintic sections, translated quadratic forms and finite group scales |
| [Contact and Fourier sums](../notes/incidence-character-contact.md) | Jets on 88,841 projective sections and 2,883 triples of complete transforms |
| [Normalization](../notes/incidence-character-dual.md) | All directions in degree five over the field of three elements, and 25,960 additional cyclic group cases |
| [Simultaneous limit](../notes/incidence-character-diagonal.md) | Coordinate bounds, finite orthogonality and integer rounding |

These programs test identities used in the proofs. They do not compute arbitrary Selmer groups or verify the equality with the period.

### Contact pencils and the discriminant height

Use Python 3.10 or later with the standard library and assertions enabled.

```bash
(
  set -e
  for test in mahler discriminant-height pencil-exact pencil-growth \
              pencil-saddle pencil-nonsplit
  do
    python3 -B "incidence-character-$test-check.py"
  done
)
```

| Calculation | Finite evidence |
| --- | --- |
| [Shapes of the pencils](../notes/incidence-character-mahler.md) | 14,700 split sections, local lattice changes and component signatures |
| [Discriminant height](../notes/incidence-character-discriminant-height.md) | 100 quintics including repeated roots, 5,772 sample fibers and twelve comparisons of truncated Gaussian sums |
| [Changing the Fourier coefficient at the origin](../notes/incidence-character-pencil-exact.md) and [growth thresholds](../notes/incidence-character-pencil-growth.md) | Finite transforms, endpoint derivatives, content formulas and rational multipliers |
| [Asymptotics for the simultaneous table](../notes/incidence-character-pencil-saddle.md) | Four exceptional pairs, symbolic expansions and numerical comparisons at depth 384 |
| [Nonsplit values](../notes/incidence-character-pencil-nonsplit.md) | Local recurrences, 480 root count and scalar checks, and 166 discriminants tested with an integer cutoff of 8,192 |

The finite tests illustrate the formulas. They do not establish the asymptotic estimates or the equality with the period.

### Local heights and Selmer classes

Use Python 3.10 or later with assertions enabled. The pair comparison uses `cypari2` for reduction data, root numbers and torsion. The other four tests use the standard library.

```bash
(
  set -e
  for test in weight pair energy coherent heat
  do
    python3 -B "incidence-character-pencil-$test-check.py"
  done
)
```

| Calculation | Finite evidence |
| --- | --- |
| [Bounded weights](../notes/incidence-character-pencil-weight.md) | Degree-five fibers, branch counts and a numerical local integral |
| [Two twists](../notes/incidence-character-pencil-pair.md) | Central-value intervals, normalized Euler coefficients and sign labels |
| [Logarithmic energy](../notes/incidence-character-pencil-energy.md) | Projective directions, reduction disks and finite Kummer sums |
| [Coherent classes](../notes/incidence-character-pencil-coherent.md) | Matrix groups at 4, 8 and 16, orbit counts at 2 and sample products through 5,000 |
| [The inverse kernel](../notes/incidence-character-pencil-heat.md) | Formal group identities and a numerical test on the log-sine kernel |

The calculations illustrate separate local and global limits. They do not establish the conjectured equality.

### Denominators and the difference of two torsor sums

Use Python 3.10 or later with the standard library and assertions enabled.

```bash
(
  set -e
  for test in divisor-law divisor-index divisor-heat divisor-duality \
              modular-fibers modular-denominators modular-transfer modular-coset
  do
    python3 -B "incidence-character-pencil-$test-check.py"
  done
)
```

| Calculation | Scope |
| --- | --- |
| [Jordan divisors](../notes/incidence-character-pencil-divisor-law.md), [indices](../notes/incidence-character-pencil-divisor-index.md) and [conditioning](../notes/incidence-character-pencil-divisor-heat.md) | Denominator divisibility, covariance, rational reduction and discrete expectations |
| [Local duality](../notes/incidence-character-pencil-divisor-duality.md) | Composite moduli and group models for two possible localization images |
| [Real fibers](../notes/incidence-character-pencil-modular-fibers.md) | A rational coefficient certificate and numerical integration on the two branches |
| [Integral weights](../notes/incidence-character-pencil-modular-denominators.md) and [congruence sums](../notes/incidence-character-pencil-modular-transfer.md) | Rational identities on points, torsion translations, class sums and numerical theta comparisons |
| [Denominator formulas](../notes/incidence-character-pencil-modular-coset.md) | The four translates under duplication and fiber multiplicities for several moduli |

The infinite comparisons still need a separate arithmetic argument. The finite group tests do not compute all locally admissible global torsors.

### Rational test in positive rank

Run both scripts here with Python 3.10 or later, assertions enabled and the standard library.

```bash
python3 -B rational-torsor-scale.py
python3 -B rational-torsor-mean.py
```

The [rational averages](../notes/rational-torsor-scale.md) have 112 exact comparisons between direct and grouped evaluations and a separate Dirichlet polynomial model. The [point-pair test](../notes/rational-torsor-mean.md) checks normalization in ranks 1 through 17, 627 finite localization examples, and a ratio of two denominators on 100 points. It compares two ways of summing 10,000 ordered pairs at each of two levels using test multiplicities. The displayed sample values do not estimate the global torsor counts or the target constant.

### Prime divisors and simultaneous reductions on the conductor 19040 curve

Run with the standard library of Python 3.10 or later and assertions enabled.

```bash
(
  set -e
  for test in density support projections selectors
  do
    python3 -B "incidence-character-pencil-modular-$test-check.py"
  done
)
```

The [prime density](../notes/incidence-character-pencil-modular-density.md) and [composite moduli](../notes/incidence-character-pencil-modular-support.md) checks bound finite matrix averages and test rational points in finite groups. In particular 37 and 43 can each divide a denominator, though their product cannot. The [character calculation](../notes/incidence-character-pencil-modular-projections.md) checks conditional determinant averages and the maxima over all fifteen nontrivial characters modulo two. The [subgroup calculation](../notes/incidence-character-pencil-modular-selectors.md) tests single primes at levels two and five and pairs at level two. The density limits and the selection theorem for general levels require the proofs in the notes.

### Two inert primes at conductor 389

From this directory run the following command with Python 3.10 or later and assertions enabled.

```sh
python3 -B ambiguous-descent.py
```

The program verifies 12, 7 and 37 basis tables in the [finite inversion](../notes/ambiguous-descent.md) for three products of cyclic groups. It checks every functional and includes the trivial subgroup. The [choice of lines](../notes/ambiguous-volume.md), [finite input](../notes/ambiguous-kummer.md) and [Selmer bounds](../notes/ambiguous-selmer.md) require separate arithmetic arguments.

### Prime tests and the two incidence fields

Run in this directory with Python 3.10 or later and assertions enabled. All six programs use the standard library.

```sh
(
  set -eu
  for test in rational divisors completions uniform class-field incidence
  do
    python3 -B "incidence-character-pencil-modular-$test-check.py"
  done
)
```

| Calculation | Scope of the test |
| --- | --- |
| [Sparse coefficients](../notes/incidence-character-pencil-modular-rational.md) | Finite normalizations and numerical Taylor comparisons. |
| [Completing point differences](../notes/incidence-character-pencil-modular-divisors.md) | Local separation and multiplicities in finite models. |
| [Prime averages](../notes/incidence-character-pencil-modular-completions.md) | Character sums, orbit averages and primitive rows. |
| [Growing levels](../notes/incidence-character-pencil-modular-uniform.md) | Stabilizers at levels 3, 5, 9 and 15 and 81 tests of the product estimate. |
| [Dual rows](../notes/incidence-character-pencil-modular-class-field.md) | A degree-eight field and local primitivity at odd primes through 5,000. |
| [Point and row incidence](../notes/incidence-character-pencil-modular-incidence.md) | The two compositions, ranks and local polynomial tests at the ten odd primes through 31. |

The finite calculations leave the analytic estimates and the passage to Selmer groups for review. In particular, the wider range of growing levels assumes the stated hypothesis on Dedekind zeta functions.

## Plane cubic congruences

Use Python 3.10 or later from this directory, with assertions enabled. All six programs use the standard library.

```sh
(
  set -e
  for test in lines-check lines-finite-check divisibility-check geometric reciprocal single-prime-check
  do
    python3 -B "incidence-character-$test.py"
  done
)
```

| Calculation | Finite checks |
| --- | --- |
| [The line series](../notes/incidence-character-lines.md) | Local projections, projective lifts and 160 complete Fourier sums |
| [The finite transform](../notes/incidence-character-lines-finite.md) | Direct and inverse transforms, the origin and primitive vectors |
| [Divisor switching](../notes/incidence-character-divisibility.md) | Ramanujan sums and the local coefficient formulas |
| [Two rational counts](../notes/incidence-character-geometric.md) | Mellin moments, dilations, multiplicativity and projected counts |
| [Inverting the origin count](../notes/incidence-character-reciprocal.md) | Integer rounding, bad-prime projective counts and all 40 good moduli through 121 |
| [A prime discrepancy](../notes/incidence-character-single-prime.md) | Finite Fourier coefficients, integral factorizations on rational lines and subgroup tests |

The reciprocal program imports routines from the geometric program. It counts all residue triples directly at the tested good moduli. These are checks on the finite identities used in the limits. The global estimates and the remaining equality with Sha require separate arguments.

## Incidence weights

Use Python 3 with assertions enabled. The four-coordinate and spectral mean tests also need NumPy. The table distinguishes exact checks from numerical diagnostics. The [complex boundary argument](../notes/incidence-boundary.md) uses the local diagonal formula as a hypothesis. Its finite certificate checks a zero of the limiting series.

| Calculation | Program | Test |
| --- | --- | --- |
| [Four](../notes/incidence-four.md) | [`incidence-four-check.py`](incidence-four-check.py) | The braid identity and both ramified examples modulo 3 |
| [Zero](../notes/incidence-zero.md) | [`incidence-zero-check.py`](incidence-zero-check.py) | The Taylor logarithm through degree 70, with integer arithmetic |
| [Diagonal](../notes/incidence-diagonal.md) | [`incidence-diagonal-check.py`](incidence-diagonal-check.py) | Two rational coefficient recurrences through degree eight |
| [Boundary](../notes/incidence-boundary.md) | [`incidence-boundary-check.py`](incidence-boundary-check.py) | The simple zero test with rational Taylor bounds |
| [Lifted form](../notes/incidence-lifted-form.md) | [`incidence-lifted-check.py`](incidence-lifted-check.py) | Laurent coefficients of the positive form |
| [Spectral mean](../notes/incidence-spectral-mean.md) | [`incidence-mean-check.py`](incidence-mean-check.py) | Floating point diagnostics at two cutoffs |
| [Rational mean](../notes/incidence-rational-mean.md) | [`incidence-rational-check.py`](incidence-rational-check.py) | The two split fibers and their divisor weights |
| [Mean poles](../notes/incidence-mean-poles.md) | [`incidence-mean-poles-check.py`](incidence-mean-poles-check.py) | Separation of the four local zeros by rational inequalities |

```sh
(
  set -eu
  for test in four zero diagonal boundary lifted mean rational mean-poles
  do
    python3 -B "incidence-$test-check.py"
  done
)
```

## Counting points and quadratic phases

Run these checks with Python 3.10 or later, assertions enabled, from this directory.

```sh
(
  set -e
  for name in circle-389 circle-local circle-sieve circle-density circle-intercept spectrum-interval
  do
    python3 -B "$name.py"
  done
)
```

[The real calculation](circle-389.py) uses integer enclosures for the completed function near its center and rational Bernstein coefficients for the real modular arc. [The local calculation](circle-local.py) checks complete sums and successive lattice minima. [The sieve](circle-sieve.py) tests local projections and shifts. Keep [the integral slope test](circle-intercept.py) next to [the order coefficients](circle-density.py). The latter includes floating-point reflection tests alongside exact identities. [The spectrum check](spectrum-interval.py) tests rational matrices and the endpoint formulas. For the two limits, their different normalizations and the open question see [the notes](../INDEX.md#counting-points-and-quadratic-phases).

## Quadratic twists and point lattices

The [twist calculations](../INDEX.md#angular-measures-and-quadratic-characters) and [field comparisons](../INDEX.md#point-lattices-over-multiquadratic-fields) use the Python standard library. Run in this directory with assertions enabled.

```sh
(
  set -e
  for name in height selmer-mass discriminant height-law second-order twisted-volume \
    character-zero character-law character-transfer character-genus character-ratios \
    character-central character-cancellation character-derivative character-overlap \
    character-lattice character-twelve character-quartic
  do
    python3 -B "incidence-$name-check.py"
  done
)
```

[The twelfth cyclotomic field check](incidence-character-twelve-check.py) includes the four projections, point searches for saturation and integer bounds on the derivatives. [The four-prime check](incidence-character-quartic-check.py) tests both possible values of a quadratic symbol in the descent and the local sign counts at small primes. The numerical samples in this series illustrate the limiting expressions. They cannot certify a limit, an assumed prime estimate or the rank-one leading formula.

### Rank-two twists, square factors and the modular degree

Run these checks in this directory with Python 3.10 or later and assertions enabled. They use the standard library. The interval calculation of the [modular degree ratio](../notes/incidence-character-degree.md) additionally needs a C++17 compiler and FLINT 3, GMP and MPFR.

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -f "$build/degree" && rmdir "$build"' EXIT
  g++ -std=c++17 -O2 -Wall -Wextra -Wpedantic \
    -fsanitize=undefined -fno-sanitize-recover=all \
    incidence-character-degree-check.cc -o "$build/degree" -lflint -lmpfr -lgmp
  "$build/degree"
  for test in squareparts even even-moments even-inverse even-shift \
              even-jets even-edge mixed square-mean square-field high-factors
  do
    python3 -B "incidence-character-$test-check.py"
  done
)
```

| Calculation | Finite evidence |
| --- | --- |
| [Modular degree ratio](../notes/incidence-character-degree.md) and [square factors](../notes/incidence-character-squareparts.md) | Interval within 1/16 of 3,072 and four primitive duplications on a sample tuple |
| [Prescribed point and second height](../notes/incidence-character-even.md) | Descent rows, two prime tuples and conic formulas on 624 pairs |
| [Positive moments](../notes/incidence-character-even-moments.md) and [reciprocals](../notes/incidence-character-even-inverse.md) | Local models and sieve identities, including 32 forms and 120 pairs at ten primes |
| [Shifts](../notes/incidence-character-even-shift.md), [Taylor coefficients](../notes/incidence-character-even-jets.md) and [Fourier transforms](../notes/incidence-character-even-edge.md) | Finite products, coefficient probabilities, derivative identities and normalizations |
| [Two factors over a quadratic field](../notes/incidence-character-mixed.md) | The twist by 101 has central value between 2.81 and 3.17, and 360 finite Gauss identities hold |
| [Integer square mean](../notes/incidence-character-square-mean.md) and [two-primary groups](../notes/incidence-character-square-field.md) | Torsion reductions, local factors, 243 weighted identities and 1,210 module examples |
| [Large factors of cubic values](../notes/incidence-character-high-factors.md) | 16,492 least-common-multiple identities, 25 Fourier evaluations and 297 higher powers |

The scripts check individual identities and finite examples. The asymptotic estimates and their analytic inputs require separate review.

### Periods and the Eisenstein integral

Run `python3 -B marked-eisenstein.py` from this directory with cypari2 installed and assertions enabled. The [normalization argument](../notes/marked-eisenstein.md) uses the area ratio 3,072 and the factor 8 for the twist by −3. The script computes the area from 56 closed polygons and checks the twist by an edge between cusps. It uses PARI to generate the integer Hecke coefficients. The [independent interval computation](../notes/incidence-character-degree.md) also tests the area ratio.

### Coefficients of the Green series

Run `python3 -B marked-kernel.py` with assertions enabled. The script uses only the standard library. It tests 897 entries of the inert-prime table, 45 finite systems at split primes, the coefficient examples and the theta products in [the criterion for separate convergence](../notes/marked-kernel.md). The six transfers at inert primes and 30 changes at split primes use direct convolutions through index 768. The finite examples do not test the analytic convergence estimates in [the prime summation argument](../notes/marked-three.md).

### Integral Cartan comparison

Use `python3 -B marked-cartan-integral.py` with assertions enabled and the standard library. The [comparison](../notes/marked-cartan-integral.md) concerns the kernels of the last traces at depth at least two. The script checks 7,306 residual orbits, 6,148 commutators and the permutation identity on 1,080 group elements, including all elements at levels 4, 8 and 9 modulo scalar units. It does not check the geometric inputs to the separate [height formula](../notes/marked-telescope.md).

### Discriminant minus 59 at conductor 19040

Use Python 3.10 or newer with assertions enabled, cypari2 and a C++20 compiler. Run from this directory in Bash.

```bash
(
  set -eo pipefail
  build=$(mktemp -d)
  trap 'rm -f "$build/coefficients" && rmdir "$build"' EXIT
  g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic \
    -fsanitize=undefined -fno-sanitize-recover=all \
    marked-coefficients.cc -o "$build/coefficients"
  python3 -B - <<'PY' | "$build/coefficients"
from cypari2 import Pari
p = Pari()
p("default(nbthreads,1)")
p.allocatemem(64 << 20,512 << 20,silent=True)
e = p.ellinit([0,-27,0,170,0])
for a in p.ellan(e,12*19040):
    print(int(a))
PY
  python3 -B marked-59.py
  python3 -B marked-59-norm.py
  python3 -B marked-59-euler.py
)
```

The first calculation checks the Hecke coefficients in [the period calculation](../notes/marked-eisenstein.md) and [the twist calculation](../notes/marked-59.md) against 20,301 direct prime counts and the Hecke recursion. The normalized twist value is 32 and the Fourier test scalar is −1,554,432. The [torsion norm](../notes/marked-59-norm.md) tests include the case of 308 points over the field with 331 elements. Its small real diagnostics use floating point. The [integral Frobenius matrices](../notes/marked-59-euler.md) give two lattices of determinant 90,832,896. The divisor convolution is checked through 4,096. These calculations leave the independent evaluation of the Laurent coefficient open.

### Rational point weights, twists and genus characters

Run in this directory with assertions enabled. The first program uses the Python standard library. The other three use cypari2 and import the preceding arithmetic routines by filename.

```bash
(
  set -e
  for test in poisson calibration descent genus
  do
    python3 -B "marked-59-$test.py"
  done
)
```

| Calculation | Finite verification |
| --- | --- |
| [Poisson summation and the rational series](../notes/marked-59-poisson.md) | Three periodic character tables, 100 rational inputs and two convolutions through 384 on that sample |
| [Twists and a single Frobenius class](../notes/marked-59-calibration.md) | Tate data, integer interval estimates for the modular series, height bounds, rational point searches and free bases over the real quadratic field |
| [Descent over the real quadratic field](../notes/marked-59-descent.md) | The third trace comparison, seven rational squareclass searches and two searches over the field of discriminant 40 |
| [A genus-character trace](../notes/marked-59-genus.md) | The class number 252, two analytic comparisons, local images and the conic tangents for the nonzero pairing on the twist by 569 |

The finite checks require the arguments in the notes for the infinite series, the conversion of intervals to exact formulas, the odd-prime descent and the interpretation of the pairings. The formulas are proposed research results and have no Lean verification here.

The [rank-four field calculation](../notes/marked-59-four.md) also uses cypari2. Run `python3 -B marked-59-four.py` for the 64 tests on the full lattice, explicit restriction kernels and independent Tate reduction over all seven field and curve pairs. The four rational rank-one results are inputs to this calculation.

### Order five and the quintic field of discriminant 14161

The [order-five calculation](../notes/marked-59-five.md) checks the field, lattices, reductions and period integrals. The [relative calculation](../notes/marked-59-five-relative.md) includes a derivative and a central value. The [genus trace](../notes/marked-59-five-genus.md) groups 152 classes into 38 orbits for 21 Fourier evaluations. The descent arguments and the passage from the computed integrals to the proposed leading-term formulas still require mathematical review.

Run in Bash from this directory with assertions enabled. The recorded checks used Python 3.11.17, cypari2 2.2.0, PARI 2.15.4, GCC 16 and FLINT 3.6.0 with GMP and MPFR. Keep [the descent program](marked-59-descent.py) and [its calibration](marked-59-calibration.py) here. The coefficient streams must reach the C++ programs in full.

```bash
(
  set -euo pipefail
  work=$(mktemp -d)
  python3 -B marked-59-five.py
  python3 -B marked-59-five-relative.py
  python3 -B marked-59-five-genus.py
  for name in marked-59-five marked-59-five-genus
  do
    g++ -std=c++20 -O2 -fsanitize=undefined -fno-sanitize-recover=all \
        "$name.cc" -o "$work/$name" -lflint -lgmpxx -lgmp -lmpfr
  done
  python3 -B marked-59-five.py --coefficients | "$work/marked-59-five"
  python3 -B marked-59-five-genus.py --stream | "$work/marked-59-five-genus"
)
```

## Other programs

| Argument | Programs and inputs |
| --- | --- |
| [Twists, prime sums and heights](../notes/numerics.md) | Section 9 gives commands for rebuilding the CSV files from the [retained numerical inputs](../numerics/). Use a working copy of that directory since these programs overwrite their tables. The run used Python 3.14, cypari2 2.2.9, PARI 2.19.1 and mpmath 1.4.1. Regenerating the prime arrays is optional. |
| [Pfaffian valuations](../notes/leading-unit.md) | [Matching costs and finite kernel projections](determinant-check.py). These checks concern the finite algebra used in section 8. |
| [Prescribed Selmer pairings](../notes/cassels-signs.md) | [Finite models](cassels-signs-check.cc) for conjugation, alternating matrices and the [transfer argument](../notes/cassels-transfer.md). |
| [Local normalization](../notes/incidence-verification.md) | [Exact coefficient test](incidence-check.py) for an unramified family, through bidegree (6, 6). |
| [Local incidence](../notes/incidence-audit.md) | [Coefficient checks](../numerics/incidence-audit/coeff.py) and [sample values](../numerics/incidence-audit/nums.py) for comparison with [the recorded output](../numerics/incidence-audit/numbers). |
| [Moving Kummer condition](../notes/selmer-sign-trace.md) | [Finite algebra](selmer-sign-check.cc) and [critical scale](kummer-critical-check.cc). Both use Boost headers. The Gaussian test uses a rounded Gram matrix. |
| [Spectral modes](../notes/modes-audit.md) | [Polynomial identities](modes_alg.py), [spectral checks](modes_check.py) and [prime sums](p2check.py). Some scripts use NumPy. |
| [Heights](../notes/heights-lattice.md) and [finite groups](../notes/lattice-audit.md) | [Height estimate](check61.py), [smoothed prime product](check11.py), [Frobenius calculation](frobplane.py) and [group structures](lattice-check.cc). Run the first two from this directory so they can read [curves.json](../numerics/curves.json). |
| [Cross-checks](../notes/LEDGER.md) | [Prime sums](chk1.py), [heat kernel](chk2.py) and [local constants](chk3.py). The last script omits a discarded test labeled (c) in the original review. |
| Other numerical experiments | [Periods](period-check.cc), [split quartics](quartic-check.cc), [saturation](saturated-check.cc) and [the trace](trace-check.cc). The trace program uses MPFR and GMP. The [character experiments](characters/) include two programs that use GSL and one that uses GMP. |

The numerical experiments have different purposes. Integer comparisons can test identities at individual primes. Floating-point convergence tests describe the examined range. Neither decides the leading-term formula in general.
