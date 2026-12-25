/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Real

/-- The quadratic lower bound for `2 * cosh x`, from `y ≤ sinh y` at `y = |x| / 2`. -/
theorem two_add_sq_le_exp_add_exp_neg (x : ℝ) : 2 + x^2 ≤ exp x + exp (-x) := by
  have e : (|x|/2)^2 ≤ sinh (|x|/2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (self_le_sinh_iff.mpr (by positivity)) _
  have h := cosh_two_mul (|x|/2)
  rw [show 2*(|x|/2) = |x| by ring, cosh_abs, cosh_eq, cosh_sq'] at h
  rw [div_pow, sq_abs] at e
  linarith

end OAI.NumberTheory.BSD.RADCOM
