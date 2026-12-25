/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrices for frames, and perturbation law interface
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Frames
public section

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

variable {m : ℕ}

theorem mat_norm_sq (H : Mat m) : ‖H‖ ^ 2 = ∑ i, ∑ j, H i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

theorem mat_one_sq : ‖(1 : Mat m)‖ ^ 2 = (m : ℝ) := by
  rw [mat_norm_sq]
  simp [Matrix.one_apply]

theorem mat_vec_sq (u v : Half m) : ‖Matrix.vecMulVec u v‖ ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  rw [mat_norm_sq, dotProduct, dotProduct, Finset.sum_mul]
  simp only [Matrix.vecMulVec_apply, mul_pow, Finset.mul_sum]
  simp only [sq]

namespace MatMeasure

scoped instance : MeasurableSpace (Mat m) := borel _

end MatMeasure

open scoped MatMeasure

/-- Perturbation law in dimension n^16. -/
structure Dial where
  n : ℕ
  pos : 0 < n
  δ : ℝ
  nn : 0 ≤ δ
  μ : Measure (Mat (n ^ 16))
  [prob : IsProbabilityMeasure μ]
  [nice : Nice μ]
  mean_le
    {f : Mat (n ^ 16) → ℝ} {M : ℝ} (hf : Pleasant f)
    (h : ∀ A, (A - 1).PosSemidef → ‖A‖ ^ 2 ≤ 16 * ((n ^ 16 : ℕ) : ℝ) → f A ≤ M)
    : avg μ f ≤ M
  shift
    {H : Mat (n ^ 16)} (hs : H.IsSymm) (hH : ‖H‖ ≤ 1 / (n : ℝ) ^ 14)
    {f : Mat (n ^ 16) → ℝ} {M : ℝ} (hf : Pleasant f) (hb : ∀ A, |f A| ≤ M)
    : |avg μ (fun A ↦ f (A + H)) - avg μ f| ≤ δ * M

attribute [instance] Dial.prob Dial.nice

end
end OAI.NumberTheory.BSD.RADCOM.Frames
