/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.BasisStage
public import OAI.NumberTheory.BSD.RADCOM.C12.Oven

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12
open scoped Quaternion

variable {T : Tower} {D : Coh} {a : ℕ} {Z : Type 1}
variable [One Z]
variable (H : Oven T D PUnit) (V : Oven T D Z) (s : Z → ℍ)

/-- Phase values at unit norm span all quaternions additively. -/
structure Span : Prop where
  one : s 1 = 1
  sum (q : ℍ) : ∃ n, ∃ z : Fin n → Z, (∀ i, ‖s (z i)‖ = 1) ∧ ∑ i, s (z i) = q

structure Launch [D.C.Linear KB] {I : Type} [Fintype I] (c : BasisStage T D a I Z) : Prop where
  good : c.Good s
  hor (i q) : H.Kept (fun _ => c.F i (.hor q))
  vert (i q) : V.Kept (fun z => c.F i (.vert q z))

end OAI.NumberTheory.BSD.RADCOM.C12
