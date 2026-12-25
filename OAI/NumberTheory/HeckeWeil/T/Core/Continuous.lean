/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Direct
public import OAI.NumberTheory.HeckeWeil.T.Width.Hub

/-!
# Exponential rescaling and continuity of mass
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (soft logBot expBot scaleBot)
open Filter Topology
open scoped Classical OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Exponential at temperature w. -/
def normOut (w : ℝ) (x : WithBot ℝ) : ℝ := expBot (scaleBot w⁻¹ x)

lemma normOut_add (w : ℝ) (x y : WithBot ℝ) :
    normOut w (x + y) = normOut w x * normOut w y := by
  simp [normOut, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_add]

lemma normOut_nonneg (w) (x) : 0 ≤ normOut w x := OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _

lemma normOut_strictMono {w} (h : 0 < w) : StrictMono (normOut w) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.comp (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_strictMono (inv_pos.mpr h))

lemma normOut_soft {w} (h : 0 < w) {I : Type*} [Fintype I] (f : I → WithBot ℝ) :
    normOut w (soft w f) = ∑ i, normOut w (f i) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h.ne' _

variable {K X : Type} [Field K]

lemma Tariff.continuous_charge (C : Tariff K) : Continuous C.charge :=
  (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot C.pos).comp OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_logBot

variable [Finite X] [TopologicalSpace K]

variable {C : Tariff K}

lemma Tariff.continuous_mass (hc : Continuous C.scalar) :
    Continuous (C.mass (X := X)) := by
  let := Fintype.ofFinite X
  rw [funext (C.mass_eq (X := X))]
  exact (OAI.NumberTheory.ExtendedRiemannHypothesis.continuous_soft C.c_nonneg).comp (continuous_pi fun x =>
    hc.comp (continuous_apply x))

end OAI.NumberTheory.HeckeWeil.T
