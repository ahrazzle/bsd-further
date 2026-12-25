# Help shorten the weak BSD proof

A useful pull request can be as small as one lemma. A shorter argument, a failed build with a reproducible error, or a check of a proof someone else changed all help.

## Pick a starting point

* **New to this proof?** Browse [open first issues](https://github.com/1337isnot1337/bsd-further/issues?q=is%3Aissue%20state%3Aopen%20label%3A%22good%20first%20issue%22). Look for a file that imports only Mathlib so you can build it on its own.
* **Want a bigger problem?** See [open requests for help](https://github.com/1337isnot1337/bsd-further/issues?q=is%3Aissue%20state%3Aopen%20label%3A%22help%20wanted%22). Check the latest comments for work in progress.
* **Found a different shortcut?** Check the [open PRs](https://github.com/1337isnot1337/bsd-further/pulls) and [issues](https://github.com/1337isnot1337/bsd-further/issues) for the lemma name. A comment or a draft PR helps others see what you're trying. A proof sketch is welcome even if you don't write Lean.

## Check one change

Fork the repository and make a branch from the latest `main`. From the root of your checkout, [Elan](https://github.com/leanprover/elan) selects the Lean version pinned in `lean-toolchain`.

To inspect the size of the proof you only need Lean. The second command lists the local files reachable from the theorem.

```sh
lean --run checks/Closure.lean
lean --run checks/Closure.lean --list
```

For a proof change, fetch the Mathlib cache once. Then build just the module you're editing. To try the example from [PR #5](https://github.com/1337isnot1337/bsd-further/pull/5), run

```sh
lake exe cache get
lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial
```

When Lake compiles a module, it reports warnings from the Mathlib syntax linters
enabled in [lakefile.lean](lakefile.lean). Fix warnings on the lines you change and
check for them during review. For example, use `fun` in place of `λ`. These warnings
appear during a build. The Style PR check runs the separate text linters.

A module name is the path with slashes replaced by dots and the `.lean` suffix removed. If you change a statement or an import, try a direct caller too. You can find those with

```sh
git grep -F 'import OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial' -- OAI
```

For a larger change, [the verification notes](STATUS.md#reproduction) list focused checks, the full build and the independent comparator. A focused check is enough to open a PR. Say which commands passed, which failed and what you couldn't run. If you found a failure, include your commit, the command and the first error.

### Check what a caller can see

A file can stay reachable while a theorem goes out of scope. For example,
[PR #335](https://github.com/1337isnot1337/bsd-further/pull/335) restored
`Energy.gradedEI` by importing its defining module directly in
[`Join.Part24`](OAI/NumberTheory/BSD/RADCOM/Join/Part24.lean).
An ordinary import in an intermediate `module` does not re-export the theorem.

If you change a proof supplied to `Join.Part24` or the imports that bring it
into scope, build the caller. Then check the weak BSD statement and axioms.
These builds can take time, so say how far you got.

```sh
lake build OAI.NumberTheory.BSD.RADCOM.Join.Part24
lake build OAI.NumberTheory.BSD.WeakBSD
lake env lean checks/Proof.lean
```

The imports job checks reachability. The `--wiring` mode of
[`check_join.sh`](tools/check_join.sh) compares how the two proofs use
abstract inputs. Neither check asks Lean to resolve the actual names in `Join.Part24`.

## What makes a useful reduction?

Explain the step that became unnecessary. For example, [starting induction on a line](OAI/NumberTheory/HeckeWeil/Flats/Proof.lean) let us remove a separate construction of a plane. A clearer proof can be worthwhile even when no files disappear.

Two small changes by [aggie7375](https://github.com/aggie7375) show what that looks like. [PR #5](https://github.com/1337isnot1337/bsd-further/pull/5) picks a minimal set of primes, then removes one prime to bound the sum. [PR #6](https://github.com/1337isnot1337/bsd-further/pull/6) keeps two errors over a common denominator so the finite inequality follows in one step.

Keep the theorem, the comparator challenge and the pinned dependencies intact. Preserve upstream notices and mark changes to upstream files. You can copy the first comment from [the induction example](OAI/NumberTheory/HeckeWeil/Flats/Proof.lean). Avoid proof holes, new axioms and new unproved hypotheses. The [endpoint check](checks/Proof.lean) allows only `propext`, `Classical.choice` and `Quot.sound`.

## Open the PR

Describe the old and new arguments and link any related issue. Keep unrelated formatting changes separate. You can leave the shared README counts and history to the maintainer.

## Lean layout

Use spaces around infix operators and after commas. Give a long result type
its own continuation line when that helps the reader follow the hypotheses.
Keep related steps together and preserve comments that explain the argument.

Use the Lean formatter only where it parses the file cleanly. Review its diff
and rebuild the affected declarations. Leave unsupported syntax alone.
If a proof needs a repair after formatting, revert that hunk and handle the
proof change separately.

## Pull request checks

Fix failing checks before merging. Reviewers also read the proof and any new helpers together.
A green check cannot tell whether a reader can follow the argument.

* **Formatting** uses Mathlib's [pre-commit](https://pre-commit.com) hooks.
  Run `pre-commit run --all-files` to remove trailing whitespace, use LF line endings
  and put a single newline at the end of each nonempty text file. Review the edits before committing.
  The [Lean editor formatter](https://github.com/leanprover/lean4/pull/15218)
  is absent from our pinned Lean 4.34.1. Keep unrelated layout changes out of proof PRs.
* **Style** runs Mathlib's text linters on every tracked Lean file under `OAI/`.
  Run `scripts/lint-style.sh` to check spacing before semicolons, Unicode characters
  and module names. Use `scripts/lint-style.sh --fix` for automatic fixes, then rerun
  the check. If the mathematics calls for a symbol outside the Unicode allowlist,
  explain why in the PR and limit the [exception](scripts/nolints-style.txt) to that
  symbol and file.
* **Lean imports** compares reachable modules, lines and bytes. It flags missing imports,
  unreachable tracked modules and changes to the comparator challenge. After committing,
  run `scripts/check-imports.sh` or use `scripts/check-imports.sh main` to compare
  with a local base. Only a Lean build checks the proofs.

## Reviewing technical debt

The **Lean imports** job lists new and removed source markers in its summary.
It follows the [Riemann hypothesis project’s approach](https://github.com/leanprover-community/riemann-hypothesis/pull/1508).
Review the reason for each new exception or compatibility setting. If you raise a
resource limit, explain why and keep it local when possible. For a new tactic,
show a caller where it makes the mathematical step easier to follow.

Run `python3 scripts/technical_debt.py` for totals at `HEAD`. To compare commits,
run `python3 scripts/technical_debt.py "$(git merge-base main HEAD)"`. The script
checks Lean sources under `OAI/`, the options in `lakefile.lean` and the style
exception list. It counts additions and removals by file, so a move can appear
on both sides. It also shows when a tracked `set_option` gains or loses `in`.
For example, removing `in` can let a higher heartbeat limit affect later
declarations. The scan can miss changes in surrounding sections, indirect
settings and custom syntax. Review the diff. These counts have no pass threshold.
