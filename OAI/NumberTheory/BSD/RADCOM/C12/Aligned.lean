/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.C13.Reference

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {T : Tower} {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
variable {a : ℕ} {P : GoodSet} {G : QGroup}

/-- Every extension of the prescribed lanes keeps their calibration and renewal
and satisfies the energy law on pure auxiliary frames. -/
def AlignedSeed (A : Lane a → Pen T D.C) (Y : Tests T D.C)
    (i : V.Map D) (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) : Prop :=
  Seed A ∧ ∀ (M : Mix T D a) [M.Laws] [M.Linear],
    (∀ l, M.pen ⟨∅, {l}⟩ = A l) → M.AuxEnergy ∧ M.Calibrated Y ∧ M.Aligned i old new

end OAI.NumberTheory.BSD.RADCOM.Mix
