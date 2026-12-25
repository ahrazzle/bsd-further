/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs

/-!
# Consequences of the tensor hypothesis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {W : Coh}
variable {d : ℕ} (M : Marks d) (A H B : Pen T W.C)

/-- Tensor consequences on the original ambient. -/
structure TensorFacts (ta tw : ℚ) (Q : HMat ℕ) : Prop where
  raw {ν ε P} : Good M A H B ta tw ν ε P → RawGood M B ta tw Q ν ε P
  len {X X'} : Lift A H B X X' → ∀ ⦃x⦄, x ∈ A.dom → len (X' x) = len (X x)
  meet {X X' Y Y'}
    : Lift A H B X X' → Lift A H B Y Y' → A.gen.FlatCut (X ⊓ Y) → Lift A H B (X ⊓ Y) (X' ⊓ Y')

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
