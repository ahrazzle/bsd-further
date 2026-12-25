# Working on bsd-further

## Simplify the mathematics

Make the argument easier to understand and check. A longer proof can be better.
Our [project-wide aim](README.md#measuring-progress) is to reduce the size of the proof
by 90% (stretch goal). Individual changes have no line or module quota.

- Identify the mathematical step you can remove, weaken or explain more clearly.
  For example, [starting induction in dimension one](OAI/NumberTheory/HeckeWeil/Flats/Proof.lean)
  let us avoid constructing a plane.
- Keep useful intermediate claims, descriptive names and comments that explain why a step works.
  Prefer a named lemma when it helps a reader follow or reuse an argument.
- Avoid code golf. Do not pack tactics together, erase explanations or merge files just to lower a count.
  If you move a proof into a helper or tactic, review the helper and its callers together.
- Report maintenance and build speedups separately from mathematical simplifications.
  A passing linter cannot tell whether a proof is clear.

## Check a change

Read [CONTRIBUTING.md](CONTRIBUTING.md) and check for overlapping pull requests.
Preserve the weak BSD statement, comparator challenge, pinned dependencies and upstream notices.
Mark modified upstream files. Do not add proof holes, new axioms or unproved assumptions.
The [endpoint check](checks/Proof.lean) permits only `propext`, `Classical.choice` and `Quot.sound`.

Build the affected Lean modules. When you change an interface or import, check callers too.
Run `scripts/check-imports.sh` on the committed changes to verify reachability.
The import check does not check proof terms. An import change can hide a theorem
even if its file stays reachable. When a change affects a proof used in `Join.Part24`
or its visibility, [check the caller and endpoint](CONTRIBUTING.md#check-what-a-caller-can-see).
Report any gap in coverage. The `--wiring` check uses abstract inputs.

In the PR, explain the old argument and the new idea in ordinary mathematical language.
Say what the new proof still needs, including any work transferred to another module.
List the checks you ran and any gaps. Distinguish a focused build from a full theorem
build and an independent comparison. See [STATUS.md](STATUS.md) for the verification steps.

## Review a pull request

Run `pre-commit run --all-files` and `scripts/lint-style.sh` as described in
[CONTRIBUTING.md](CONTRIBUTING.md#pull-request-checks). Resolve failing formatting,
style and import checks before merging. Review any new lint exception and its reason.
Follow the [Lean layout guidance](CONTRIBUTING.md#lean-layout) for new code.
If formatting changes a proof, restore the original and review the proof separately.
These checks run on pull requests. Direct pushes remain available.

Read the [technical debt summary](CONTRIBUTING.md#reviewing-technical-debt).
Explain new exceptions, compatibility settings, resource limits and custom tactics.
Keep a useful lemma or clearer proof even when a count increases.

For a proof change, trace the new argument through its helpers. Can you explain which
hypothesis, case or construction it saves, or why the proof is easier to follow?
Ask for a clearer proof if a smaller diff hides the same work in dense tactic chains.

## After a merge, update the credits and counts

Whoever merges a pull request updates these records in the same session, without being asked.
One update can cover several merges. Contributors can leave it to the person who merges.

- **Credits.** Describe each change to the Lean files under
  [Credits for individual improvements](STATUS.md#credits-for-individual-improvements).
  Link the PR, name its author and the coauthors in its commits, and say which step changed.
  Check the description against the merged diff.
- **Counts.** Run `lean --run checks/Closure.lean` on the merged `main`. If the module or
  line count changed, add a row to the [measurements](STATUS.md#measurements) and update
  the revision, numbers and percentages in the [README](README.md#measuring-progress).
- **Contributors.** Add the author of a first pull request to the
  [contributor list](README.md#contributors).

Open the update as its own PR and merge it once the checks pass. PRs that change no
Lean file need no credit entry. Before you finish, confirm that every other PR you merged
is linked in STATUS.md.
