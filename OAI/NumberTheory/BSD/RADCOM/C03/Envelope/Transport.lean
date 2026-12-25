/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope

open Sheet

/-- A relation over a fixed generic functor, closed under unit, tensor
and biproduct. Must cover all source bundles up to isomorphism. -/
structure Logbook (W V : Coh) (g : W.G.Map V.G)
    (R : W.C.Ob → V.C.Ob → Prop) : Prop where
  left {A B} : R A B → W.Bundle A
  right {A B} : R A B → V.Bundle B
  eta {A B} : R A B → V.η.ob B = g.ob (W.η.ob A)
  one : R 1 1
  mul {A B A' B'} : R A B → R A' B' → R (A * A') (B * B')
  plus {A B A' B'} : R A B → R A' B' → R (A ⊞ A') (B ⊞ B')
  covers {A} : W.Bundle A → ∃ A' B, R A' B ∧ ∃ f, (f :ₒ A ⟶ A') ∧ f.Iso

end OAI.NumberTheory.BSD.RADCOM.Envelope
