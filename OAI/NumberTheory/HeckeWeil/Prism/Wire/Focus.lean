/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Equation
public import OAI.NumberTheory.HeckeWeil.Prism.Bose

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T Filter Topology Real MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {R : Type}
variable (v : Studio R)

/-- Hub-normalized signal. -/
def focal (z : Site) := ⟪hub (-1), z⟫ - v.δ

@[fun_prop] lemma continuous_focal : Continuous v.focal := by unfold focal; fun_prop

/-- Active halfspace. -/
def cut : Set Site := {z | 0 < v.focal z}

lemma focal_apply (z : Site) : v.focal z = -z.ofLp.1 - v.δ := by
  simp [focal, WithLp.prod_inner_apply, hub, sub_eq_add_neg]

lemma measurableSet_cut : MeasurableSet v.cut :=
  measurableSet_lt measurable_const v.continuous_focal.measurable

lemma focal_ne : ∀ᵐ z ∂bose, v.focal z ≠ 0 := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply OAI.NumberTheory.RankCircuits.Momentum.ac_ν Site 1
  rw [volume_site, Measure.map_apply (by fun_prop)
      (measurableSet_eq_fun v.continuous_focal.measurable measurable_const)]
  refine measure_mono_null (t := {-v.δ} ×ˢ Set.univ) ?_ (by simp)
  intro x hx
  simp only [Set.mem_preimage, Set.mem_ofPred, v.focal_apply] at hx
  exact ⟨Set.mem_singleton_iff.mpr (by linarith), trivial⟩

variable [Finite R] [Nonempty R]

lemma focal_hinge :
    ∫ z, (v.focal z)⁺ ∂bose = log ((1 - rexp (-v.δ))⁻¹) := by
  change ∫ z, (⟪hub (-1), z⟫ - v.δ)⁺ ∂bose = _
  have nrm : ‖hub (-1)‖ = 1 := by simp [hub]
  rw [bose_hinge _ v.δ_pos, nrm, div_one, one_mul, log_inv]

/-- The two taps use affine terms with a common threshold. -/
def signal (x : Plane) (c : ℝ) (z : Site) := chart x z + c

@[fun_prop] lemma continuous_signal (x : Plane) (c : ℝ) : Continuous (signal x c) := by
  unfold signal chart
  fun_prop

lemma hinge_late (x : Plane) (c : ℝ) :
    ∀ᶠ J in atTop, Integrable (fun z => (J * v.focal z + signal x c z)⁺) bose := by
  filter_upwards [eventually_gt_atTop (c / v.δ)] with J h
  have ht : 0 < J * v.δ - c := sub_pos.mpr ((div_lt_iff₀ v.δ_pos).mp h)
  have hi (i) := integrable_hinge (J • hub (-1) + posn x i) ht
  convert! (hi false).sup (hi true) using 1
  funext z
  simp only [Pi.sup_apply, inner_add_left, real_inner_smul_left, focal, signal, chart,
    mul_sub, posPart_def]
  grind

lemma majorant (x : Plane) (c : ℝ) :
    ∃ J, 0 ≤ J ∧ Integrable (fun z => (J * v.focal z + |signal x c z|)⁺) bose := by
  obtain ⟨J, h, k⟩ := ((eventually_ge_atTop 0).and (v.hinge_late x |c|)).exists
  refine ⟨J, h, k.mono' (Continuous.aestronglyMeasurable (by unfold posPart; fun_prop)) (.of_forall fun z => ?_)⟩
  rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def, posPart_def]
  have hn : 0 ≤ chart x z := by
    unfold chart
    exact (show 0 ≤ ⟪posn x true, z⟫ by simp [posn, dest, cloud]).trans (le_max_right _ _)
  exact sup_le_sup (add_le_add le_rfl ((abs_add_le (chart x z) c).trans_eq
    (by rw [abs_of_nonneg hn]; rfl))) le_rfl

lemma integrableOn_cut (x : Plane) (c : ℝ) :
    IntegrableOn (signal x c) v.cut bose := by
  obtain ⟨J, h, k⟩ := v.majorant x c
  refine k.restrict.mono' (continuous_signal x c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem v.measurableSet_cut] with z (hz : 0 < v.focal z)
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (mul_nonneg h hz.le)).trans (le_max_left _ _)

lemma focus_limit (x : Plane) (c : ℝ) :
    Tendsto (fun J => (∫ z, (J * v.focal z + signal x c z)⁺ ∂bose) -
      J * log ((1 - rexp (-v.δ))⁻¹)) atTop (𝓝 (∫ z in v.cut, signal x c z ∂bose)) := by
  let F J z := (J * v.focal z + signal x c z)⁺ - (J * v.focal z)⁺
  obtain ⟨k, hk, m⟩ := v.majorant x c
  rw [← integral_indicator v.measurableSet_cut]
  refine Tendsto.congr' (f₁ := fun J => ∫ z, F J z ∂bose) ?_
    (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ m ?_)
  · filter_upwards [v.hinge_late x c, eventually_ge_atTop 0] with J h hj
    have g : Integrable (fun z => (J * v.focal z)⁺) bose := by
      have h₀ : Integrable (fun z => (v.focal z)⁺) bose := integrable_hinge _ v.δ_pos
      simpa [posPart_def, mul_max_of_nonneg _ _ hj] using h₀.const_mul J
    rw [integral_sub h g, ← v.focal_hinge, ← integral_const_mul]
    simp [posPart, mul_max_of_nonneg _ _ hj]
  · refine Eventually.of_forall fun J => ?_
    exact Continuous.aestronglyMeasurable (by unfold F posPart; fun_prop)
  · filter_upwards [eventually_ge_atTop k] with J h
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    unfold F
    generalize v.focal z = t
    generalize signal x c z = a
    rcases le_total 0 t with p | n
    · refine le_trans ?_ ((le_add_of_nonneg_left (mul_nonneg hk p)).trans (le_max_left _ _))
      grind [posPart_def]
    · have := mul_le_mul_of_nonpos_right h n
      have := mul_nonpos_of_nonneg_of_nonpos hk n
      grind [posPart_def]
  · filter_upwards [v.focal_ne] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (-signal x c z / v.focal z), eventually_ge_atTop 0] with J h hj
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · rw [Set.indicator_of_notMem (show z ∉ v.cut from not_lt.mpr hneg.le)]
      rw [div_le_iff_of_neg hneg] at h
      have := mul_nonpos_of_nonneg_of_nonpos hj hneg.le
      unfold F; rw [posPart_eq_zero.mpr this, posPart_eq_zero.mpr (by linarith), sub_self]
    · rw [Set.indicator_of_mem (show z ∈ v.cut from hpos)]
      rw [div_le_iff₀ hpos] at h
      have := mul_nonneg hj hpos.le
      unfold F; rw [posPart_eq_self.mpr this, posPart_eq_self.mpr (by linarith)]; ring

lemma amount_limit (x) (c) :
    Tendsto (fun J => amount (R := R) x J (v.t J + c) - J * v.Rlog) atTop
      (𝓝 (v.d * ∫ z in v.cut, signal x c z ∂bose)) := by
  refine ((v.focus_limit x c).const_mul _).congr fun J => ?_
  rw [amount, Rlog, mul_left_comm J v.d, mul_sub]
  congr 2
  refine integral_congr_ae (.of_forall fun z => congrArg posPart ?_)
  rw [focal_apply]
  simp [signal, base, t, WithLp.prod_inner_apply, hub]
  ring

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
