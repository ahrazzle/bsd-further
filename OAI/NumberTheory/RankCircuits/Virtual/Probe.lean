/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Bit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip

abbrev Test := ATest
variable {K α β : Type} [Field K] {v : K →+* L} {t : Test S L α}
  {z : Sig S L α} {f : β → α}
/-- Compilation job: target word at a center; avoid these slots. -/
structure Job (S : Scene) (v : K →+* L) (α : Type) where
  word : Word S L α
  center : ℝ
  avoid : Set (Row S L)
  fin : avoid.Finite
  seed : Tape S L α

abbrev retarget (t : Test S L α) (h d : ℝ) := { t with h, d }

omit [NormedField L] in
lemma pull_pull {γ : Type} (t : Test S L α) (f : β → α) (g : γ → β) :
    (t.pull f).pull g = t.pull (f ∘ g) := by
  simp only [ATest.pull,Word.map_map]

omit [NormedField L] in
lemma pull_id (t : Test S L α) : t.pull id = t := by simp [ATest.pull]

abbrev target (t : Test S L α) := rod (S.core (t.center + t.d)) t.h
abbrev finalTape (t : Test S L α) (z : Sig S L α) : Tape S L α := {Extra.tap z (target t)}

abbrev depth (t : Test S L α) (a b : ℝ) := fun r => (t.h-a)+(t.d-b)*r

abbrev Pass (N : ℝ → Word S L α → ℝ) (t : Test S L α) :=
  Meets (N t.center) t.word t.F t.U (fun r => t.h+t.d*r)

abbrev Near (N : ℝ → Word S L α → ℝ) (t : Test S L α) (a b) :=
  Meets (N t.center) t.word t.F t.U (depth t a b)

abbrev Accept (t : Test S L α) (a b : ℝ) := ∀ k ∈ t.U, 0 ≤ a + b*k.fst

end OAI.NumberTheory.RankCircuits.Virtual
