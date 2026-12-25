/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Defs

/-!
# Transfer from marker-only slice to mixed module
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet
open scoped Quaternion

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Rectangle] {d : ℕ} (M : Marks d) (ta tw : ℚ)

/-- A marker domain, above cutoffs. -/
abbrev tail : Set (HMat ℕ) := mixedDom M.markers ∅ (M.tail ta tw)

/--
Cut compares on diagonal marker widths to a given cut tensored
with a fixed spectator, under a given isomorphism.
-/
structure From (A : Pen T C) (S : C.Ob) (e : HMat ℕ → C.Arr) (X X₀ : HMat ℕ → C.Cut) : Prop where
  lex : A.LexCut X
  diag {a w : Fin d → ℚ}
    : (∀ i, ta < a i) → (∀ i, tw < w i)
      → let b := M.diag a w
        (e b).map (X b) = (X₀ b) * S.full

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
