# Sources and assumptions

The calculations use the [OpenAI Math snapshot at `da599f2cecbc41da346df8a6f7af76ef37f27771`](https://github.com/openai/math/tree/da599f2cecbc41da346df8a6f7af76ef37f27771). The statements below are **hypotheses in these notes**. We have not independently verified the preprints. The [weak BSD formalization](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md) concerns the rank equality.

## Manuscripts

| Short name in the notes | Use |
| --- | --- |
| [Rank, III, Dec-rank, `bsd-rank.txt`](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) | Equality of the rational rank and the order of vanishing. Some arguments use the section constructions in the manuscript. |
| [Finiteness, II, Dec-Sha, `sha-finite.txt`](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/paper.pdf) | Finiteness of the Tate–Shafarevich group. |
| [Elliptic RH, I, Dec-RH, `rh-sym.txt`](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) | Location of zeros of the elliptic L-function and its symmetric powers. Statements about other L-functions need their own hypotheses. |
| [Low Selmer corank, Oct-low, `exact-low.txt`](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf) | Exact formula under the low-corank hypothesis. The [determinant notes](notes/odd-prime.md) examine proposed extensions beyond that hypothesis. |
| [Goldfeld density and the 2-converse](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026/paper.pdf) | Density results for quadratic twists. See [the construction over number fields](notes/descent.md) for the use of signed squarefree parameters. |
| [Pointwise 2-converse, October 7](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/paper.pdf) | Quadratic-character height convention in the [tower comparison](notes/tower-real.md). Its application to higher-order characters is a separate hypothesis. |
| [Arithmetic tensor geometry](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) and [simultaneous adelic comparison](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) | Background for the geometric constructions. |
| [Tate conjecture for divisors in positive characteristic](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf) | Comparison with the function-field setting. |

Numbering is local to each note. A link to a TeX source uses the line numbers of that source at the pinned commit. A reference to a `.txt` file gives line numbers in a layout-preserving text extraction of the corresponding PDF. To reproduce one, run `pdftotext -layout paper.pdf paper.txt` using the PDF linked in the table. Text extraction can vary by Poppler version. Section numbers and TeX labels help locate the same argument across versions.

## Integral bound and reciprocity

[Kazuya Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295 (2004), 117–290](https://www.numdam.org/article/AST_2004__295__117_0.pdf) is the source for the [odd-prime bound](notes/three-bound.md) and [conductor-27 test](notes/companion-three.md). The page numbers in the notes use the printed pagination. In particular see the period normalization on pp. 149 and 161, the dual exponential on pp. 187–188, the zeta map on p. 221, the integral inequality for the kernel of localization on p. 226, and duality and specialization on pp. 239–243. These applications of the article are research arguments subject to review.

## Heegner trace formulas

The split character identity uses [Cai, Shu and Tian, *Explicit Gross–Zagier and Waldspurger Formulae*, version 2](https://arxiv.org/pdf/1408.1733v2), Theorems 1.1 and 1.5, Special case 1. See also the [published article](https://doi.org/10.2140/ant.2014.8.2523). The [normalization calculation](notes/tame-quintic.md) specifies the unnormalized character sums and the conversion to the absolute Poincaré height. The [three field examples](1088.md#three-fields-and-two-twists) use this identity for their analytic comparisons. Checking the normalizations and the finite data leaves the descent arguments to be reviewed independently.

## Computational data

The minimal models and points in [gens.txt](numerics/gens.txt) and [pair.txt](numerics/pair.txt) are selected records from [John Cremona’s ecdata table](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allgens/allgens.00000-09999). The identifiers use Cremona’s labeling. The [numerical note](notes/numerics.md) distinguishes the input points from the height calculations and the [descent argument](notes/descent-radii.md).

## Attribution and review

This collection is part of Cinna Davis’s AI-assisted work on BSD. OpenAI and the original contributors wrote the upstream formalization. The research drafts and internal reviews used Codex and Claude, including Claude Fable. Their conclusions have different levels of support. The [index](INDEX.md) links each group of arguments, the internal checks and the earlier calculations separately. A claim described as proved in an internal review still depends on the hypotheses identified there.

If you use a result or computation, please credit its author or coauthors by name. Cite https://itsdavis.com/ and the exact note, data file or commit from https://github.com/1337isnot1337/bsd-further. Credit the sources used for that calculation.
