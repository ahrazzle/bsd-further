/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Hinge profiles under Gaussian scores. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Normal
open ProbabilityTheory MeasureTheory

def owe (σ a : ℝ) := ∫ x, max (σ*x+a) 0 ∂gaussianReal 0 1

def tail (σ a : ℝ) := Real.sqrt (∫ x, (max (σ*x+a) 0)^2 ∂gaussianReal 0 1)

local notation "μ" => gaussianReal 0 1

variable (σ a τ b : ℝ)

theorem owe_nonneg : 0 ≤ owe σ a := integral_nonneg fun _ => le_max_right ..

theorem tail_nonneg : 0 ≤ tail σ a := Real.sqrt_nonneg _

theorem tail_sq : tail σ a ^ 2 = ∫ x, (max (σ*x+a) 0)^2 ∂μ :=
  Real.sq_sqrt <| integral_nonneg fun _ => sq_nonneg _

theorem owe_zero : owe 0 a = max a 0 := by simp [owe]

theorem tail_zero : tail 0 a = max a 0 := by simp [tail, Real.sqrt_sq (le_max_right a 0)]

private theorem x_mem : MemLp (fun x => x) 2 μ := by
  change MemLp id 2 μ
  simpa [id] using memLp_id_gaussianReal («μ» := 0) (v := 1) 2

theorem hinge_mem : MemLp (fun x => max (σ * x + a) 0) 2 μ :=
  ((x_mem.const_mul σ).add (memLp_const a)).sup (memLp_const 0)

private theorem hinge_add (x : ℝ)
    : max ((σ + τ) * x + (a + b)) 0 ≤ max (σ * x + a) 0 + max (τ * x + b) 0 := by
  exact max_le (by linarith [le_max_left (σ*x+a) 0, le_max_left (τ*x+b) 0])
    (add_nonneg (le_max_right ..) (le_max_right ..))

/-- `tail` is the `L²` norm of the hinge, so it inherits the triangle inequality. -/
private theorem tail_eq : tail σ a = lpNorm (fun x => max (σ * x + a) 0) 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hinge_mem σ a).aestronglyMeasurable]
  simp [tail, Real.sqrt_eq_rpow]

theorem owe_le_tail : owe σ a ≤ tail σ a := by
  have h := variance_nonneg (fun x => max (σ * x + a) 0) μ
  rw [variance_eq_sub (hinge_mem σ a)] at h
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp h)

theorem hinge_integrable : Integrable (fun x => max (σ * x + a) 0) μ :=
  (hinge_mem σ a).integrable (by norm_num)

theorem owe_add : owe (σ + τ) (a + b) ≤ owe σ a + owe τ b := by
  unfold owe
  rw [← integral_add (hinge_integrable ..) (hinge_integrable ..)]
  exact integral_mono (hinge_integrable ..) ((hinge_integrable ..).add (hinge_integrable ..))
    (hinge_add σ a τ b)

theorem tail_add : tail (σ + τ) (a + b) ≤ tail σ a + tail τ b := by
  rw [tail_eq, tail_eq, tail_eq]
  refine (lpNorm_mono_real ((hinge_mem σ a).add (hinge_mem τ b)) fun x => ?_).trans
    (lpNorm_add_le (hinge_mem σ a) one_le_two)
  rw [Real.norm_of_nonneg (le_max_right ..)]
  exact hinge_add ..

/-- Two complementary Gaussian tails recover the second moment. -/
theorem tail_sum : tail σ a ^ 2 + tail σ (-a) ^ 2 = σ ^ 2 + a ^ 2 := by
  -- Reflect the Gaussian so that both hinges use the same score.
  have reflect : tail σ (-a) ^ 2 = tail (-σ) (-a) ^ 2 := by
    rw [tail_sq, tail_sq]
    conv_lhs =>
      rw [← show Measure.map (fun x => -x) μ = μ by rw [gaussianReal_map_neg, neg_zero]]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp
  rw [reflect, tail_sq, tail_sq,
    ← integral_add (hinge_mem ..).integrable_sq (hinge_mem ..).integrable_sq]
  have parts (x : ℝ) :
      max (σ * x + a) 0 ^ 2 + max (-σ * x + -a) 0 ^ 2 = (σ * x + a) ^ 2 := by
    rw [neg_mul, ← neg_add]
    rcases le_total (σ * x + a) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), neg_sq]
      simp
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      simp
  simp_rw [parts]
  have m := x_mem.const_mul σ
  have i := m.integrable (by norm_num)
  have v := variance_eq_sub (show MemLp (fun x => σ * x + a) 2 μ from m.add (memLp_const a))
  rw [integral_add i (integrable_const a), integral_const_mul, integral_id_gaussianReal,
    variance_add_const i.aestronglyMeasurable, variance_const_mul, variance_fun_id_gaussianReal] at v
  simpa using (eq_sub_iff_add_eq.mp v).symm

theorem tail_le : tail σ a ≤ |σ| + |a| := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ tail σ a ^ 2 + tail σ (-a) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = σ ^ 2 + a ^ 2 := tail_sum σ a
    _ ≤ (|σ| + |a|) ^ 2 := by
      rw [add_sq, sq_abs, sq_abs]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

theorem owe_le : owe σ a ≤ |σ| + |a| := (owe_le_tail ..).trans (tail_le ..)

private theorem profile_lip (f : ℝ → ℝ → ℝ)
    (subadd : ∀ s x t y, f (s + t) (x + y) ≤ f s x + f t y)
    (bound : ∀ s x, f s x ≤ |s| + |x|) :
    |f σ a - f τ b| ≤ |σ - τ| + |a - b| := by
  have step (s x t y : ℝ) : f s x - f t y ≤ |s - t| + |x - y| := by
    apply le_trans _ (bound (s - t) (x - y))
    simpa [sub_le_iff_le_add] using subadd (s - t) (x - y) t y
  apply abs_sub_le_iff.mpr
  exact ⟨step σ a τ b, by simpa [abs_sub_comm τ σ, abs_sub_comm b a] using step τ b σ a⟩

theorem tail_lip : |tail σ a - tail τ b| ≤ |σ-τ| + |a-b| :=
  profile_lip σ a τ b tail tail_add tail_le

theorem tail_mono {a b : ℝ} (h : a ≤ b) : tail σ a ≤ tail σ b := by
  simpa [tail_zero, h] using tail_add 0 (a - b) σ b

theorem owe_lip : |owe σ a - owe τ b| ≤ |σ-τ| + |a-b| :=
  profile_lip σ a τ b owe owe_add owe_le

theorem owe_mono {a b : ℝ} (h : a ≤ b) : owe σ a ≤ owe σ b := by
  simpa [owe_zero, h] using owe_add 0 (a - b) σ b

private theorem scale {t : ℝ} (p : 0 ≤ t) (x : ℝ)
    : max (t * σ * x + t * a) 0 = t * max (σ * x + a) 0 := by
  rw [mul_max_of_nonneg _ _ p, mul_zero, mul_add, mul_assoc]

theorem tail_scale {t : ℝ} (p : 0 ≤ t) : tail (t * σ) (t * a) = t * tail σ a := by
  simp_rw [tail_eq, scale _ _ p]
  exact (lpNorm_const_smul t _ _).trans (by rw [coe_nnnorm, Real.norm_of_nonneg p])

theorem tail_exp : tail σ a ≤ Real.exp (a + σ ^ 2) := by
  apply le_of_sq_le_sq _ (Real.exp_nonneg _)
  rw [tail_sq]
  calc
    _ ≤ ∫ x, Real.exp (2*a) * Real.exp (2*σ*x) ∂μ := by
      refine integral_mono (hinge_mem ..).integrable_sq
        ((integrable_exp_mul_gaussianReal _).const_mul _) fun x => ?_
      dsimp
      rw [← Real.exp_add, show 2 * a + 2 * σ * x = 2 * (σ * x + a) by ring, two_mul (σ * x + a),
        Real.exp_add, ← sq]
      gcongr
      exact max_le (by linarith [Real.add_one_le_exp (σ*x+a)]) (Real.exp_nonneg _)
    _ = Real.exp (a + σ ^ 2) ^ 2 := by
      rw [integral_const_mul]
      change Real.exp _ * mgf id μ _ = _
      rw [mgf_id_gaussianReal, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring

end OAI.NumberTheory.RankCircuits.Normal
