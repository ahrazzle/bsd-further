/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Heat.Pair
public import OAI.NumberTheory.RankCircuits.Window.Heat.Clip

import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

def clipCov (θ a b : ℝ) : ℝ := ∫ z, clip a z.1 * clip b z.2 ∂pair θ

lemma clip_prod_le (a b x y : ℝ) :
    |clip a x * clip b y| ≤ |a| * |b| := by
  rw [abs_mul]; gcongr 1 <;> exact clip_le_left ..

lemma clip_prod_int {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (a b : ℝ) :
    Integrable (fun z => clip a z.1 * clip b z.2) μ :=
  intable_c (by fun_prop) _ (fun _ => clip_prod_le ..)

/-- The same quadratic bound controls every clipping level and has mean two. -/
private lemma clip_envelope (θ : ℝ) :
    ∃ F : ℝ × ℝ → ℝ, Integrable F (pair θ) ∧ (∫ z, F z ∂pair θ) = 2 ∧
      ∀ a b z, |clip a z.1 * clip b z.2| ≤ F z := by
  have ix : Integrable (fun z => z.1 ^ 2) (pair θ) :=
    (pair_fst θ).integrable_comp_of_integrable gauss_intable_sq
  have iy : Integrable (fun z => z.2 ^ 2) (pair θ) :=
    (pair_snd θ).integrable_comp_of_integrable gauss_intable_sq
  refine ⟨fun z => (z.1 ^ 2 + z.2 ^ 2) / 2, (ix.add iy).div_const 2, ?_, ?_⟩
  · rw [integral_div, integral_add ix iy,
      int_map (pair_fst θ) (fun x => x ^ 2) (by fun_prop),
      int_map (pair_snd θ) (fun x => x ^ 2) (by fun_prop), gauss_sq]
    norm_num
  · intro a b z
    rw [abs_mul]
    apply (mul_le_mul (clip_le _ _) (clip_le _ _) (abs_nonneg _) (abs_nonneg _)).trans
    linarith only [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]

lemma clipCov_le (θ a b : ℝ) : |clipCov θ a b| ≤ 2 := by
  obtain ⟨F, hF, mean, bound⟩ := clip_envelope θ
  exact abs_int_bound F hF (bound a b) mean.le

@[fun_prop] lemma measurable_clipCov (θ : ℝ) :
    Measurable fun p : ℝ × ℝ => clipCov θ p.1 p.2 := by
  unfold clipCov
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

lemma clipCov_tendsto (θ : ℝ) :
    Tendsto (fun t : ℝ × ℝ => clipCov θ t.1 t.2) atTop (𝓝 (2 * cos θ)) := by
  have eq : ∫ z, z.1 * z.2 ∂pair θ = 2 * cos θ := by
    rw [← int_map (pair_mp θ) (fun z => z.1 * z.2) (by fun_prop)]
    have heq (z : ℝ × ℝ) :
        (pairAt θ z).1 * (pairAt θ z).2 =
        cos θ * z.1^2 + sin θ * (z.1 * z.2) := by unfold pairAt; ring
    simp_rw [heq]
    rw [integral_add, integral_const_mul, integral_const_mul,
      integral_fun_fst (fun x => x^2), probReal_univ, one_smul,
      integral_prod_mul (fun x => x) (fun x => x), gauss_mean, gauss_sq]
    · ring
    · exact (gauss_intable_sq.comp_fst gauss).const_mul _
    · exact (gauss_intable.mul_prod gauss_intable).const_mul _
  rw [← eq]
  obtain ⟨F, hF, _, bound⟩ := clip_envelope θ
  unfold clipCov
  refine tendsto_integral_filter_of_dominated_convergence F
    (.of_forall fun _ => by fun_prop) ?_ hF ?_
  · exact .of_forall fun t => .of_forall fun z => by
      simpa only [Real.norm_eq_abs] using bound t.1 t.2 z
  · refine .of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (|z.1|, |z.2|)] with t h
    rw [clip_of_abs_le h.1, clip_of_abs_le h.2]

end OAI.NumberTheory.RankCircuits.Window
