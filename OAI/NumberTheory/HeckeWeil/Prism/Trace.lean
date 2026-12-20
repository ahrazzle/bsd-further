/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Mux
public import OAI.NumberTheory.HeckeWeil.Prism.Bell

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter

variable {K L : Type} [Field K] {T : Tariff K}

/-- Hub context with optional row score. -/
def podium (K : Type) [Field K] (J : ℝ) (u : L → ℝ) :
    Feat ((L → K) →ₗ[K] K) :=
  .atom (hub J) u LinearMap.proj

namespace Feature

/-- Hub price. -/
def ask (F : Feat (L → K)) (P : Price Site T) (J : ℝ) : ℝ :=
  (F.run P (podium K J 0)).toReal

/-- Volume (leading term removed). -/
def vol (F : Feat (L → K)) (P : Price Site T) : ℝ :=
  limUnder atTop fun J => F.ask P J - J * Real.log (Nat.card L)

/-- Switch volume in excess of first volume. -/
def gap (F G : Feat (L → K)) (P : Price Site T) (r : ℝ) (σ : ℝ) : ℝ :=
  (⨆ t : {t : Finset Site // ∀ a ∈ t, ‖a‖ ≤ r},
      (F.mux (G.shift (-σ)) t.val).vol P) - F.vol P

end Feature

end OAI.NumberTheory.HeckeWeil.Prism
