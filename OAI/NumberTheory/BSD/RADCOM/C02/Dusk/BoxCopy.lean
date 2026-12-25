/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Axes
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Branch
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Shell

/-! # Box copy bill -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace

section
variable
  {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
variable (p : Nat.Primes) (K : Type) [Field K] [NumberField K]

/-- Record-only weight. -/
def gamma (M q : ℕ) := Module.finrank ℚ K * Real.log M / Real.log p.val - q

def bill (M q : ℕ) (Ω : Set E) (v : E) (g b : E → ℝ) :=
  ∫ u in Ω, gamma p K M q * (⟪v,u⟫ - (g u)⁺)⁺ +
    q * (⟪v,u⟫ - (max (g u) (b u))⁺)⁺ ∂Λ _

end
