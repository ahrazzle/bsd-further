/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor
variable {K : Type} [Field K]
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem two_add (a b : ℝ) : (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..

theorem two_mono {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- Integral throughout. -/
def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)

omit [Fintype X] [Fintype Y] in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)

lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))

open NumberField in
theorem clear [NumberField K] (v : X → K) : ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_, fun x => ?_⟩
  · intro hb
    exact (nonZeroDivisors.ne_zero b.property) (Subtype.ext hb)
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y, hy⟩ := h x
    rw [← hy]
    exact y.property

omit [Fintype X] in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) : IntegralEntries (tpow v n) :=
  fun _ => IsIntegral.prod _ (fun _ _ => h _)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
