/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Mass

/-!
# Exact price with height obstruction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith

variable
  {E K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K] [NumberField K]

open scoped Classical in
/-- A decomposition of the tensor with a budget for adding up the pieces. -/
def Anchor.Bid {X : Type} [Finite X] {t : ℝ} (H : ExactPrice E K) (v : Place K)
    (ht : 0 < t) (L : Layout E X)
    (T : X → K) (b : ℝ) : Prop :=
  ∃ (s : Finset E), s.Nonempty ∧ L.supp ⊆ s ∧
    ∃ (I : Type) (_ : Fintype I) (U : I → X → K), (∑ i, U i) = T ∧
      ∀ i, H.val L (U i) + (placeTariff v ht).mass (U i) ≤
        ↑(H.real L T + b - (width s + if v.IsInf then t else 0) * Real.log (Nat.card I))

/-- Finite bids on a nonzero integral tensor have nonnegative weighted cost. -/
structure Anchor (H : ExactPrice E K) : Prop where
  balance {t : ℝ} (ht : 0 < t) {X : Type} [Finite X] (L : Layout E X) {T : X → K}
    (nz : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s)
    (b : Place K → ℝ) (hb : ∀ v ∈ s, Anchor.Bid H v ht L T (b v)) :
    0 ≤ ∑ v ∈ s, v.weight * b v

end OAI.NumberTheory.HeckeWeil.T
