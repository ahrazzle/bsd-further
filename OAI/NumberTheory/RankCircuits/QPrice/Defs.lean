/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Generalized price. Scalar charge scaled by `k`. -/
structure QPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool) (k : ℝ)
    extends PriceCore S v na k where
  binary (s : Finset S) (hs : s.Nonempty)
    : ∃ c : ℝ, ∀ {X : Type} [Finite X] (L : Layout S X),
      L.supp ⊆ s → ∀ T U, val L (T + U) ≤ max (val L T) (val L U) + ↑c

namespace QPrice

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)

/-- Width per nat on a nonempty set. The value on ∅ here is a convention. -/
def width (s : Finset S) : ℝ :=
  p.real (Layout.shared (Subtype.val : s → S) Bool) (shared s Bool K) / Real.log 2

open scoped Classical in
/--
Two-endpoint wire width. Not a metric distance (even self-width
can be positive).
-/
def dist (a b : S) := p.width {a,b}

lemma dist_eq [DecidableEq S] (a b : S) : p.dist a b = p.width {a,b} := by
  unfold dist
  congr
  exact Subsingleton.elim ..

end QPrice
end OAI.NumberTheory.RankCircuits
