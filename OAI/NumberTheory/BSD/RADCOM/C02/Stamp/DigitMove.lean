/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Pi

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open OAI.NumberTheory.HeckeWeil.T

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

def cutLoss {τ : Type} (L : Layout τ) (b J : ℝ) : ℝ := 288 * Nat.card L.idx * b ^ 2 / J

end OAI.NumberTheory.BSD.RADCOM.Stamp
