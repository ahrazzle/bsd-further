/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Units

/-!
# Joint holomorphy of the q-Pochhammer product

Take boundary values in the second variable on a circle about zero.
The product depends holomorphically on the first variable in the sup norm.
Cauchy's formula recovers the interior values as an average of these boundary data.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic

open Set Metric Filter MeasureTheory

lemma analytic_prod {A : Type*} [NormedCommRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A]
    {q : ℂ → ℂ} {a : ℂ → A} {x : ℂ} (hq : Differentiable ℂ q)
    (ha : Differentiable ℂ a) (hx : ‖q x‖ < 1) :
    AnalyticAt ℂ (fun z ↦ ∏' n : ℕ, (1 - q z ^ n • a z)) x := by
  obtain ⟨r, hr, hr'⟩ := exists_between hx
  have hr₀ := (norm_nonneg _).trans hr.le
  obtain ⟨C, hC⟩ := exists_gt ‖a x‖
  let K := {z | ‖q z‖ < r} ∩ {z | ‖a z‖ < C}
  have ho : IsOpen K :=
    (isOpen_lt hq.continuous.norm continuous_const).inter
      (isOpen_lt ha.continuous.norm continuous_const)
  have h : HasProdLocallyUniformlyOn (fun n : ℕ ↦ fun z ↦ 1 + -(q z ^ n • a z))
      (fun z ↦ ∏' n : ℕ, (1 - q z ^ n • a z)) K := by
    simp only [sub_eq_add_neg]
    refine ((summable_geometric_of_lt_one hr₀
      hr').mul_right C).hasProdLocallyUniformlyOn_nat_one_add (f := fun n z ↦ -(q z ^ n • a z)) ho
        (.of_forall fun n z hz ↦ ?_) (fun n ↦ (((hq.pow n).smul ha).neg).continuous.continuousOn)
    obtain ⟨hz, hz'⟩ : ‖q z‖ < r ∧ ‖a z‖ < C := hz
    rw [norm_neg, norm_smul, norm_pow]
    gcongr
  refine (TendstoLocallyUniformlyOn.differentiableOn h ?_ ho).analyticAt (ho.mem_nhds ⟨hr,hC⟩)
  exact .of_forall fun s ↦ by
    dsimp
    apply DifferentiableOn.fun_finsetProd
    exact fun n _ ↦ ((differentiable_const (1 : A)).add ((hq.pow n).smul ha).neg).differentiableOn

attribute [local instance] Measure.Subtype.measureSpace

local instance : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) (2 * Real.pi))) :=
  ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact measure_Icc_lt_top⟩

/-- The average over angles, a continuous functional on boundary data. -/
def mean : C(Icc (0 : ℝ) (2 * Real.pi), ℂ) →L[ℂ] ℂ :=
  (2 * Real.pi)⁻¹ • (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 volume ℂ)

lemma mean_eq (f : ℂ → ℂ) (r : ℝ) (g : C(Icc (0 : ℝ) (2 * Real.pi), ℂ))
    (h : ∀ θ, g θ = f (circleMap 0 r θ)) : mean g = Real.circleAverage f 0 r := by
  change (2 * Real.pi)⁻¹ • L1.integralCLM' ℂ (ContinuousMap.toLp 1 volume ℂ g) = _
  rw [← L1.integral_eq', L1.integral_eq_integral,
    integral_congr_ae (ContinuousMap.coeFn_toLp volume g), integral_congr_ae (.of_forall h),
    integral_subtype measurableSet_Icc (fun θ ↦ f (circleMap 0 r θ)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le, Real.circleAverage]

public theorem analyticAt_pochhammer {q a : ℂ} (hq : ‖q‖ < 1)
    : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ∏' n : ℕ, (1 - p.2 * p.1 ^ n)) (q, a) := by
  obtain ⟨r, hr⟩ := exists_gt ‖a‖
  have hr' : |r| = r := abs_of_pos ((norm_nonneg a).trans_lt hr)
  let b : C(Icc (0 : ℝ) (2 * Real.pi), ℂ) := ⟨fun θ ↦ circleMap 0 r θ, by fun_prop⟩
  let g (z : ℂ) := ∏' n : ℕ, (1 - z ^ n • b)
  have hu {w : ℂ} (hw : ‖w‖ < r) : IsUnit (b - w • 1) := by
    refine (ContinuousMap.isUnit_iff_forall_isUnit _).2 fun θ ↦ isUnit_iff_ne_zero.2 ?_
    refine sub_ne_zero.2 fun h ↦ hw.ne ?_
    simpa [b, hr'] using (congrArg norm h).symm
  have : Nonempty (Icc (0 : ℝ) (2 * Real.pi)) := ⟨⟨0, by simp [Real.pi_nonneg]⟩⟩
  have hg : AnalyticAt ℂ g q :=
    analytic_prod (q := id) (a := fun _ ↦ b) differentiable_id (differentiable_const _) hq
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ b - p.2 • 1) (q, a) :=
    analyticAt_const.sub (analyticAt_snd.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (b - a • 1) := analyticAt_inverse (hu hr).unit
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ mean (b * Ring.inverse (b - p.2 • 1) * g p.1)) (q, a) :=
    (mean.analyticAt _).comp ((analyticAt_const.mul (hi.comp_of_eq hd rfl)).mul
      (hg.comp_of_eq analyticAt_fst rfl))
  refine h.congr ?_
  filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
    (show ‖(q,a).1‖ < 1 from hq), (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
    (show ‖(q,a).2‖ < r from hr)] with ⟨z,w⟩ hz hw
  change ‖z‖ < 1 at hz
  change ‖w‖ < r at hw
  have hf : Differentiable ℂ fun t ↦ ∏' n : ℕ, (1 - t * z ^ n) := fun t ↦ by
    simpa only [smul_eq_mul, mul_comm, id_eq] using
      (analytic_prod (q := fun _ ↦ z) (a := id) (x := t) (differentiable_const _)
        differentiable_id hz).differentiableAt
  rw [← hf.diffContOnCl.circleAverage_smul_div (c := 0) (R := r) (by simpa [hr'] using hw)]
  refine mean_eq _ r _ fun θ ↦ ?_
  have hm : Multipliable (fun n : ℕ ↦ (1 - z ^ n • b)) := by
    apply multipliable_one_add_of_summable (f := fun n : ℕ ↦ -(z ^ n • b))
    simp only [norm_neg, norm_smul, norm_pow]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right _
  have hv : Ring.inverse (b - w • 1) θ = (circleMap 0 r θ - w)⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    simpa [b] using DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu hw)) θ
  simp [g, hv, ← ContinuousMap.tprod_apply hm θ, b, div_eq_mul_inv, mul_comm (z ^ _)]

end OAI.NumberTheory.Transcendence.Analytic
