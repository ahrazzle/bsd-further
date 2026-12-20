/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Scene
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adding ballast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Scene

abbrev WeightSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A product-compatible map after adding ballast dimensions. -/
structure Ballast (S T : Scene) (k : ℕ) where
  y : S.Y → WeightSpace k → T.Y
  isApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : S.Apt E) : T.IsApt (fun v : WithLp 2 (E × WeightSpace k) => y (a.y v.fst) v.snd)

namespace Ballast

variable {S T : Scene} {k : ℕ} (b : Ballast S T k)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end OAI.NumberTheory.RankCircuits.Scene.Ballast
