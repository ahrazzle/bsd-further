/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A crude clipping-error estimate

Control tails in `d₂` by a coarse eighth-moment estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {X : Type u} [Flags X] [FlagTheory.{u}]

lemma dist_sq_clip (x : X) (a b : ℝ) : dist x (clip x a b) ^ 2 =
    ∫ t, (max (min t b) a - t) ^ 2 ∂displ 0 x := by
  obtain ⟨S, h, hx, hy⟩ := exists_maxFlat_pair x (clip x a b)
  obtain ⟨μ, k⟩ := h.scores
  have ex : μ.map (fun ω ↦ ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω ↦ ω (clip x a b) - ω x) = displ x (clip x a b) := by
    simpa using k.map_diff hx hy
  rw [← displ_second (bt_tight _) (bt_tight _), ← ey, ← ex,
    integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  have hb := h.anchor_mem b
  filter_upwards [k.ae_inf hx hb, k.ae_sup (h.inf_mem hx hb) (h.anchor_mem a),
    k.ae_anchor a, k.ae_anchor b] with ω h₁ h₂ h₃ h₄
  rw [clip, h₂, h₁, h₃, h₄]

omit [FlagTheory.{u}] in
private lemma clip_point {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (max (min t a) (-a) - t) ^ 2 ≤ t ^ 8 / a ^ 6 := by
  rcases le_total |t| a with h|h
  · obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [min_eq_left hr, max_eq_left hl, sub_self, zero_pow two_ne_zero]
    positivity
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ t^2 * |t|^6 := mul_le_mul (sq_le_sq.mpr (by grind))
        (pow_le_pow_left₀ ha.le h 6) (by positivity) (sq_nonneg t)
      _ = t^8 := by rw [Even.pow_abs (by decide)]; ring

omit [FlagTheory.{u}] in
/-- Rescale to the standard normal law, where `t ^ 8 ≤ 8! * cosh t` has a finite mean. -/
private lemma clip_bound (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    ∫ t, (max (min t a) (-a) - t)^2 ∂gaussianReal 0 v ≤
      1e6 * (v : ℝ)^4 / a^6 := by
  have law : gaussianReal 0 v = (gaussianReal 0 1).map (√v * ·) := by
    simp [gaussianReal_map_const_mul]
  have hi (r : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) r
  have hm (r : ℝ) : ∫ t, Real.exp (r * t) ∂gaussianReal 0 1 = Real.exp (r ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) r
  have tail (t : ℝ) : t ^ 8 ≤ 20160 * (Real.exp (1 * t) + Real.exp (-1 * t)) := by
    have h := le_hasSum (Real.hasSum_cosh t) 4 fun n _ ↦ by rw [pow_mul]; positivity
    norm_num [Real.cosh_eq, Nat.factorial] at h ⊢
    linarith
  rw [law, integral_map (by fun_prop) (by fun_prop)]
  calc
    _ ≤ ∫ t, (v : ℝ)^4 / a^6 * (20160 * (Real.exp (1 * t) + Real.exp (-1 * t)))
          ∂gaussianReal 0 1 := by
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        ((((hi _).add (hi _)).const_mul _).const_mul _) (.of_forall fun t ↦ ?_)
      refine (clip_point ha _).trans ?_
      rw [mul_pow, show 8 = 2 * 4 from rfl, pow_mul √(v : ℝ), Real.sq_sqrt v.coe_nonneg,
        mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (tail t) (by positivity)
    _ = (v : ℝ)^4 / a^6 * (40320 * Real.exp (1 / 2)) := by
      rw [integral_const_mul, integral_const_mul, integral_add (hi _) (hi _), hm, hm,
        one_pow, neg_one_sq]
      ring
    _ ≤ (v : ℝ)^4 / a^6 * 1e6 := by
      gcongr
      linarith [Real.exp_one_lt_three, Real.exp_le_exp.mpr (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
    _ = _ := by ring

lemma gaussian_clip {x : X} {a : ℝ} {v : ℝ≥0}
    (h : displ 0 x = gaussianReal 0 v) (ha : 0 < a) :
    dist x (clip x (-a) a) ^ 2 ≤ 1e6 * (v : ℝ)^4 / a^6 := by
  rw [dist_sq_clip, h]
  exact clip_bound _ ha

end OAI.NumberTheory.ShaFiniteness
