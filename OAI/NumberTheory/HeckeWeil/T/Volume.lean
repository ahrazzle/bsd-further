/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Convex
public import OAI.NumberTheory.HeckeWeil.T.Volume.Sum

/-!
# Volume rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open scoped Classical

open OAI.NumberTheory.Transcendence Tensor
open Filter Topology

namespace Law

variable {K : Type} [Field K] {C : Tariff K} (L : Law Site C)

/-- Invariance under translation at a nonarchimedean place. -/
lemma good_of_nonarch (hc : ¬ C.arch) : L.Good := by
  refine ⟨?_⟩
  intro X _ V s hv hs T e
  simp only [Law.score, Price.scoreReal, Price.score_transl _ hc hv hs]

variable {R : Type} [Finite R] {g : Gen K R}

lemma vol_limit (r : ℝ) (hg : g.Full) :
    Tendsto (fun J => L.hubReal r g J - (J + C.c) * Real.log (Nat.card R))
      atTop (𝓝 (L.vol r g)) :=
  L.net_lim r hg

lemma vol_le_hub (r : ℝ) (hg : g.Full) (J : ℝ) :
    L.vol r g ≤ L.hubReal r g J - (J + C.c) * Real.log (Nat.card R) :=
  L.net_ge r hg J

end Law

end OAI.NumberTheory.HeckeWeil.T
