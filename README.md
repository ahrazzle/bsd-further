# bsd-further

Our rewrite of OpenAI’s Lean proof of the weak Birch and Swinnerton-Dyer conjecture over ℚ uses **769 fewer project modules (5.23%)** and 224,772 fewer lines (10.76%). We aim to shorten the proof by 90% through simpler arguments.

[Try a first issue](https://github.com/1337isnot1337/bsd-further/issues?q=is%3Aissue%20state%3Aopen%20label%3A%22good%20first%20issue%22) · [Build one module](CONTRIBUTING.md#check-one-change) · [See open PRs](https://github.com/1337isnot1337/bsd-further/pulls)

**The full proof builds. The independent comparator has not been run.** A complete Lake build of the theorem passed at ad82c53e, and its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. See [the checks and their scope](STATUS.md).

For an elliptic curve over the rationals, the target is that the order of vanishing of its Hasse–Weil L-function at 1 equals the rank of its rational points. The [theorem](OAI/NumberTheory/BSD/WeakBSD.lean) keeps the original name, statement and [comparator challenge](ComparatorChallenges/BSD.lean).

| Reachable Lean source | Modules | Lines |
| --- | ---: | ---: |
| OpenAI Math result 386 | 14,694 | 2,088,968 |
| bsd-further | 13,925 | 1,864,196 |

We count every local module the theorem imports, directly or indirectly. The line count includes comments and blank lines. Mathlib and the test suite are excluded. Moving code between files or reformatting it can change either count without simplifying a proof. So can deleting declarations the theorem never used: ad82c53e removed 45,222 such lines and changed no argument. The examples below show which arguments changed.

## Shorter arguments

* [Euclidean distances](OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Square.lean). The old proof built a plane before starting induction on dimension. The [induction step](OAI/NumberTheory/HeckeWeil/Flats/Induction.lean) works in dimension one. A pigeonhole argument gives a segment of positive length, and limits of rescaled segments give a line. Starting there removes 77 modules.
* [Euler factors](OAI/NumberTheory/BSD/AtlasEuler.lean). The modular form already supplies the local polynomials. Comparing coefficients at prime powers and using multiplicativity gives the full L-series identity.
* [Prime densities](OAI/NumberTheory/BSD/RADCOM/ST/ChebotProof.lean). The modularity argument counts primes for certain cyclic subgroups. Adding a cyclotomic coordinate modulo a power of two leaves at most one uncontrolled lift in each fiber. The fibers grow without bound, so that exception disappears from the density estimate.

## Reproduce the count

With Lean 4.34.1 installed, run the following from the repository root. The counter uses Lean’s import parser and needs no Mathlib build.

```sh
lean --run checks/Closure.lean
```

The [original subset](https://github.com/1337isnot1337/bsd-further/tree/8ba50cc1611ea809033a20e2b382a9972ad6be52) comes from [OpenAI Math result 386](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md). OpenAI and the original contributors wrote the upstream formalization. OpenAI Codex worked to shorten the proof. The Lean source is distributed under [Apache 2.0](LICENSE).

## Strong BSD

Another goal is to prove the strong Birch and Swinnerton-Dyer conjecture over ℚ, which also predicts the first nonzero Taylor coefficient of the L-function at 1. Our [research notes and computations](strong-bsd/) describe the partial results and the gap in rank two and higher.

<details>
<summary>Citation</summary>

If you use the reductions or research notes, please credit OpenAI Codex and Cinna Davis. Cite https://itsdavis.com/ and the specific revision, note or computation from https://github.com/1337isnot1337/bsd-further. For the weak BSD proof, credit OpenAI and the original contributors at https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md. For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
