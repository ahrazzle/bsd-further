/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Duel
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Sight

/-!
# Coupled views by conditioning at a base duel (definitions)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory TopologicalSpace

variable {W : Coh} {G : Type} [MeasurableSpace G] {o : Root W G} [Group G]

def Shore.domain (s : Shore o) : Domain s.B where
  Sees P x := W.Bundle P ∧ (s.pad P).Inv x

namespace Duel
variable (d : Duel o) (F : ℕ → Set G)

/-- Cap for measured cuts. -/
def cap : ℕ → W.G.Cut := fun n => d.V.cut (F n)

def leftSight : Sight d.l.B where
  toDomain := d.l.domain
  view P x n := x * (gen d.r.B).full ⊓ (gen P).full * d.cap F n

def rightSight : Sight d.r.B where
  toDomain := d.r.domain
  view P y n := gcyl d.r.B P d.l.B y ⊓ (gen P).full * d.cap F n

end Duel

end OAI.NumberTheory.BSD.RADCOM.Split
