/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Deck
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Filter MeasureTheory Gauss Topology

/-- A scalar observation on a sequence of decks. -/
abbrev View (D : ℕ → Deck) := (i : ℕ) → (D i).α → ℝ

/-- Uniform control of the expected excess over a large threshold. -/
def TailBound {D : ℕ → Deck} (l : Ultrafilter ℕ) (f : View D) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ᶠ i in (l : Filter ℕ), (D i).avg (fun a ↦ max (|f i a| - R) 0) ≤ ε

/--
Each point of the cloud gives an ultrafilter on draws.
Observations with controlled tails transfer their averages to pointwise limits.
Every L¹-infinitesimal converges to zero at every point.
-/
structure Cloud (l : Ultrafilter ℕ) (D : ℕ → Deck) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- Choose draw number k, from stage `index k`. -/
  index : ℕ → ℕ
  draw : (k : ℕ) → (D (index k)).α
  u : Ω → Ultrafilter ℕ
  index_tendsto (x) : Tendsto index (u x) (l : Filter ℕ)
  transfer {f : View D} (hf : TailBound l f) {F : Ω → ℝ}
    : (∀ x, Tendsto (fun k ↦ f (index k) (draw k)) (u x) (𝓝 (F x)))
      → Measurable F ∧ Integrable F μ ∧ Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (avg μ F))
  infinitesimal (f : View D)
    : Tendsto (fun i ↦ (D i).avg (fun a ↦ |f i a|)) l (𝓝 0) →
      TailBound l f ∧ ∀ x, Tendsto (fun k ↦ f (index k) (draw k)) (u x) (𝓝 0)

attribute [instance] Cloud.meas Cloud.prob

end OAI.NumberTheory.BSD.RADCOM.C05
