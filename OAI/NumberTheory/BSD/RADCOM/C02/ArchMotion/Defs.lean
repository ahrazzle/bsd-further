/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Filter

variable
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : Deck E} {J : Type}

def Mobile (C : ℝ) (t : ℕ+) (l r : J → D.S.Site) {A : Type} (N : Layout J A) : Prop :=
  ∀ j,
    Real.log (Nat.card (N.Leg j)) ≤ C
      ∨ (l j ∈ Set.range D.a.site ∧ r j ∈ Set.range D.a.site
        ∧ Real.log (Nat.card (N.Leg j)) ≤ C * (1 + Real.log t))

end OAI.NumberTheory.BSD.RADCOM.TPM
