import Lake
open Lake DSL

/-- Mathlib's standard syntax linters, as Mathlib recommends for downstream projects.
The linters the existing proof does not pass yet are turned off. Each comment gives the number
of warnings on main at 26fab385, so a later change can fix them and turn the linter on. -/
abbrev mathlibLinters : Array LeanOption := #[
  ⟨`linter.mathlibStandardSet, true⟩,
  ⟨`linter.style.whitespace, false⟩, -- 9,299 in 2,628 files: spacing in declaration headers
  ⟨`linter.style.header, false⟩, -- 7,263 files: upstream files have no Mathlib copyright header
  ⟨`linter.style.longLine, false⟩, -- 3,141 lines over 100 characters in 2,271 files
  ⟨`linter.style.openClassical, false⟩, -- 2,266 in 2,214 files
  ⟨`linter.style.emptyLine, false⟩, -- 1,978 in 1,227 files
  ⟨`linter.style.missingEnd, false⟩, -- 1,792 files
  ⟨`linter.flexible, false⟩, -- 1,791 in 771 files
  ⟨`linter.unusedFintypeInType, false⟩, -- 863 in 360 files
  ⟨`linter.style.setOption, false⟩, -- 844 files: 762 reuseSubInstances, 82 unscoped heartbeats
  ⟨`linter.style.multiGoal, false⟩, -- 373 in 216 files
  ⟨`linter.unusedDecidableInType, false⟩, -- 177 in 55 files
  ⟨`linter.style.show, false⟩, -- 89 in 62 files
  ⟨`linter.style.maxHeartbeats, false⟩ -- 38 in 28 files: no comment on the heartbeat increase
]

package «bsd-further» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  -- `lake build` reports the linters' warnings. The `weak.` prefix makes Lean ignore an option
  -- in a file that does not import Mathlib. Unlike `leanOptions`, `weakLeanArgs` stay out of
  -- Lake's build trace, so changing the linters rebuilds nothing; the editor does not see them.
  weakLeanArgs := mathlibLinters.map fun o => s!"-Dweak.{o.name}={o.value.asCliFlagValue}"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI

private def radcomOptions : Array LeanOption := #[
  ⟨`backward.isDefEq.respectTransparency, false⟩,
  ⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩
]

lean_lib OAI.NumberTheory.BSD.RADCOM where
  leanOptions := radcomOptions

lean_lib ComparatorChallenges where globs := #[`ComparatorChallenges.+]

@[default_target]
lean_lib WeakBSD where
  roots := #[`OAI.NumberTheory.BSD.WeakBSD]
