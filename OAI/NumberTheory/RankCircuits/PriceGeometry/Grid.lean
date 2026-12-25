/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Grid interpolation

Joint convexity by inserting one synchronization at a time. Inspired by
coupling arguments in `OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing`
and `OAI.NumberTheory.ExtendedRiemannHypothesis/Price/Joint`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Geo
open scoped Classical

inductive Knot
  | L
  | R
  | M
deriving DecidableEq, Fintype

open Knot

def coord (t : ℝ) : Knot → ℝ
  | L => 0
  | R => 1
  | M => t

lemma coord_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : Knot) : coord t k ∈ Set.Icc 0 1 := by
  cases k <;> simp [coord, ht]

abbrev Grid (J : Type) := J → Knot

variable {J : Type} {t : ℝ}

def shave (t : ℝ) (f : Grid J → ℝ) (j : J) (c : ℝ) (k : Knot) (z : Grid J) : ℝ :=
  min (f z) (f (Function.update z j k) + (coord t (z j) - coord t k) * c)

private def pt (s : Finset J) (k : Knot) (j : J) : Knot := if j ∈ s then k else M

private def avg (t : ℝ) (s : Finset J) (f : Grid J → ℝ) := (1 - t) * f (pt s L) + t * f (pt s R)

private lemma choose_shave (ht : t ∈ Set.Ioo 0 1) (s : Finset J) (j : J) (hj : j ∉ s)
    (f : Grid J → ℝ) :
    ∃ c, avg t s (shave t f j c L) ≤ (avg t s f + avg t (insert j s) f) / 2 ∧
      avg t s (shave t f j c R) ≤ (avg t s f + avg t (insert j s) f) / 2 := by
  have a := ht.1
  have b := sub_pos.mpr ht.2
  let h := (avg t s f - avg t (insert j s) f) / 2
  let c := ((1-t) * (f (pt s L) - f (pt (insert j s) L)) - h) / ((1-t)*t)
  have eqn : c * ((1-t)*t) = _ := div_mul_cancel₀ _ (mul_pos b a).ne'
  dsimp only [h, avg] at eqn
  have l k : shave t f j c k (pt s k) ≤ f (pt (insert j s) k) + (t-coord t k)*c := by
    have e : Function.update (pt s k) j k = pt (insert j s) k := by
      funext i
      by_cases hi : i = j <;> simp [pt, hi]
    rw [shave, e, show coord t (pt s k j) = t by simp [pt,hj,coord]]
    exact min_le_right ..
  have r k z : shave t f j c k z ≤ f z := min_le_left ..
  refine ⟨c, ?_, ?_⟩
  · unfold avg
    have l' := l L
    rw [coord] at l'
    linarith only [eqn, mul_le_mul_of_nonneg_left l' b.le,
      mul_le_mul_of_nonneg_left (r L (pt s R)) a.le]
  · unfold avg
    have l' := l R
    rw [coord] at l'
    linarith only [eqn, mul_le_mul_of_nonneg_left l' a.le,
      mul_le_mul_of_nonneg_left (r R (pt s L)) b.le]

end OAI.NumberTheory.RankCircuits.Geo
