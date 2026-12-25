/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Score.Map

/-!
# Pulling back a score
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}

lemma sc_pull {C' : Tariff K} (Q : Price E C') {f : E → E}
    (h : ∀ {Y : Type} [Finite Y] (L : Layout E Y) (T), P.val (L.map f) T = Q.val L T)
    (hs : V.Score s) (T : X → K) :
    P.score (V.map f) s T = Q.score V s T := by
  have eq (n) (m : Marginal V n) :
      P.book.vval ((V.pow n).map f) (m.cut T) = Q.book.vval (V.pow n) (m.cut T) := by
    rw [P.rules.vval_map]
    exact h _ _
  apply le_antisymm
  · refine P.le_of_cuts hs fun n hn m => ?_
    rw [pow_map, eq]
    exact Q.cut_le hn hs m T
  · refine Q.le_of_cuts hs fun n hn m => ?_
    rw [← eq]
    exact P.cut_le_map hn hs f T m

end Price

end OAI.NumberTheory.HeckeWeil.T
