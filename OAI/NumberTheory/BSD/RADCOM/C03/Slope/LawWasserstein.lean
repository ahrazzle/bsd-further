/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology

/-!
# Convergence via quantiles

In particular bounded Lipschitz distance, weak convergence and continuity
under convolution.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι : Type*} {l : Filter ι} {f : ι → SLaw}

/-- L¹ distance of quantiles (extended by zero when unequal masses). -/
@[expose] def qdist : ℝ := ∫ r, |a.quant r - b.quant r|

lemma qdist_int : Integrable (fun r ↦ |a.quant r - b.quant r|) volume :=
  (a.quant_int.sub b.quant_int).abs

lemma integral_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    (∫ r, φ (a.quant r) - φ 0) = (∫ x, φ x ∂a.μ) - a.mass * φ 0 := by
  rw [mass, ← smul_eq_mul, ← integral_const, ← integral_sub hφ (integrable_const _)]
  exact a.integral_quant_full (hφ.sub (integrable_const _)) (by simp)

lemma integrable_quant_full {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) (h0 : φ 0 = 0) :
    Integrable (fun r ↦ φ (a.quant r)) volume := by
  have h := (integrable_indicator_iff measurableSet_Ioo).mpr (a.integrable_quant hφ)
  refine h.congr (.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact indicator_of_mem hr _
  · dsimp only
    rw [indicator_of_notMem hr, a.quant_of_notMem hr, h0]

lemma integrable_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    Integrable (fun r ↦ φ (a.quant r) - φ 0) volume :=
  a.integrable_quant_full (hφ.sub (integrable_const _)) (by simp)

lemma lipschitz_qdist_center {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |((∫ x, φ x ∂a.μ) - a.mass * φ 0) - ((∫ x, φ x ∂b.μ) - b.mass * φ 0)| ≤ K * a.qdist b := by
  rw [← a.integral_quant_center ha, ← b.integral_quant_center hb,
    ← integral_sub (a.integrable_quant_center ha) (b.integrable_quant_center hb),
    qdist, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono ((a.integrable_quant_center ha).sub (b.integrable_quant_center hb)).abs
    ((a.qdist_int b).const_mul K) ?_
  intro r; simpa using h (a.quant r) (b.quant r)

lemma lipschitz_qdist {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |(∫ x, φ x ∂a.μ) - (∫ x, φ x ∂b.μ)| ≤
      K * a.qdist b + |a.mass - b.mass| * |φ 0| := by
  rw [← abs_mul]
  apply (abs_sub_le _ ((∫ x, φ x ∂b.μ) + (a.mass - b.mass) * φ 0) _).trans
  rw [add_sub_cancel_left]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (congrArg abs (by ring))) (a.lipschitz_qdist_center b h ha hb)

lemma call_mul_qdist (c : SLaw) (t) :
    |(a * c).call t - (b * c).call t| ≤ c.mass * a.qdist b + |a.mass - b.mass| * c.call t := by
  rw [call_mul, call_mul]
  have h : ∀ x y, |c.call (t - x) - c.call (t - y)| ≤ c.mass * |x - y| := by
    intro x y; exact (c.call_lip _ _).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
  simpa only [sub_zero, abs_of_nonneg (c.call_nonneg t)]
    using a.lipschitz_qdist b h (a.call_mul_int c t) (b.call_mul_int c t)

variable {a b}

lemma quant_tendsto (h : Tendsto f l (𝓝 a)) {r : ℝ}
    (hr : r ≠ a.mass) (hrq : ∀ q : ℚ, r ≠ a.μ.real (Ici (q : ℝ))) :
    Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  rcases le_or_gt r 0 with hr0|hr0
  · apply tendsto_const_nhds.congr
    intro i
    exact (a.quant_of_notMem (fun he ↦ hr0.not_gt he.1)).trans
      ((f i).quant_of_notMem (fun he ↦ hr0.not_gt he.1)).symm
  rcases hr.lt_or_gt with hr'|hr'
  · have hra : r ∈ Ioo 0 a.mass := ⟨hr0,hr'⟩
    have hrf : ∀ᶠ i in l, r ∈ Ioo 0 (f i).mass := by
      filter_upwards [h.slMass.eventually (eventually_gt_nhds hr')] with i hi
      exact ⟨hr0,hi⟩
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx
      have hlt := ((a.le_quant_iff hra).mp hq.le).lt_of_ne (hrq q)
      obtain ⟨y,hxy,hyq⟩ := exists_between hxq
      have hy := hlt.trans_le (a.Ici_le_Ioi hyq)
      filter_upwards [hrf, eventually_lt_Ioi h tendsto_const_nhds hy] with i hi hi'
      exact hxy.trans_le (((f i).le_quant_iff hi).mpr (hi'.le.trans ((f i).Ioi_le_Ici _)))
    · intro x hx
      have hx' := (a.quant_lt_iff hra).mp hx
      filter_upwards [hrf, eventually_Ici_lt h tendsto_const_nhds hx'] with i hi hi'
      exact ((f i).quant_lt_iff hi).mpr hi'
  · apply tendsto_const_nhds.congr'
    filter_upwards [h.slMass.eventually (eventually_lt_nhds hr')] with i hi
    exact (a.quant_of_notMem (fun he ↦ hr'.not_gt he.2)).trans
      ((f i).quant_of_notMem (fun he ↦ hi.not_gt he.2)).symm

lemma ae_quant_tendsto (h : Tendsto f l (𝓝 a)) :
    ∀ᵐ r ∂volume, Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  have hne (x : ℝ) : ∀ᵐ r ∂volume, r ≠ x := by simp [ae_iff]
  filter_upwards [hne a.mass, ae_all_iff.mpr (fun q : ℚ ↦ hne (a.μ.real (Ici (q : ℝ))))]
    with r hr hrq
  exact quant_tendsto h hr hrq

lemma qdist_lim (a : SLaw) : Tendsto (fun b ↦ b.qdist a) (𝓝 a) (𝓝 0) := by
  have h₁ := tendsto_id.slDev (a := a) 0
  have h₂ : Tendsto (fun b : SLaw ↦ ∫ r, |b.quant r| - |b.quant r - a.quant r|) (𝓝 a)
      (𝓝 (∫ r, |a.quant r|)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun r ↦ |a.quant r|)
      (.of_forall fun b ↦ (b.quant_int.abs.sub (b.qdist_int a)).1) _ a.quant_int.abs
    · filter_upwards [ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa using hr.abs.sub (hr.sub_const (a.quant r)).abs
    · filter_upwards with b
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub ..).trans_eq (by rw [sub_sub_cancel])
  rw [integral_abs_quant_eq] at h₂
  rw [← sub_self (a.dev 0)]
  refine (h₁.sub h₂).congr fun b ↦ ?_
  rw [integral_sub b.quant_int.abs (b.qdist_int a), integral_abs_quant_eq, id_eq, sub_sub_cancel]
  rfl

lemma _root_.Filter.Tendsto.slQdist (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).qdist a) l (𝓝 0) :=
  (qdist_lim a).comp h

lemma tendsto_mul (h : Tendsto f l (𝓝 a)) {g : ι → SLaw} (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ f i * g i) l (𝓝 (a * b)) := by
  apply tendsto_of_call
  · simpa only [mass_mul] using h.slMass.mul k.slMass
  · simpa only [moment_mul] using (h.slMoment.mul k.slMass).add (h.slMass.mul k.slMoment)
  intro t
  have h₂ : Tendsto (fun i ↦ (a * g i).call t) l (𝓝 ((a * b).call t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, mul_comm a]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ call_mul_qdist ..) ?_
    simpa using (k.slQdist.const_mul a.mass).add
      ((k.slMass.sub_const b.mass).abs.mul_const (a.call t))
  apply h₂.congr_dist
  apply squeeze_zero (fun _ ↦ dist_nonneg)
    (fun i ↦ (show dist _ _ = |(f i * g i).call t - (a * g i).call t| by
        rw [dist_comm, Real.dist_eq]).trans_le ((f i).call_mul_qdist a (g i) t))
  simpa using (k.slMass.mul h.slQdist).add ((h.slMass.sub_const a.mass).abs.mul (k.slCall t))

instance : ContinuousMul SLaw where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_mul (continuous_fst.tendsto _) (continuous_snd.tendsto _)

private lemma tendsto_dilate_pos (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  apply tendsto_of_call
  · simpa using h.slMass
  · simpa using hg.mul h.slMoment
  intro t
  have e : (a.dilate c).call t = c * a.call (t / c) := by
    rw [← call_dilate _ hc.le, mul_div_cancel₀ _ hc.ne']
  rw [e]
  refine (hg.mul (h.slCall₂ (tendsto_const_nhds.div hg hc.ne'))).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_nhds hc)] with i hi
  rw [← call_dilate _ hi.le, Pi.div_apply, mul_div_cancel₀ _ hi.ne']

@[simp] lemma dilate_zero (a : SLaw) : a.dilate 0 = (dirac 0).scale a.mass := by
  have hd : (a.dilate 0).dev 0 = 0 := by simpa using a.dev_dilate 0 0
  rw [dev_eq_zero] at hd
  simpa using eq_dirac hd.2 hd.1

lemma _root_.Filter.Tendsto.slDilate (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  rcases lt_trichotomy 0 c with hc|hc|hc
  · exact tendsto_dilate_pos h hg hc
  · subst c
    rw [dilate_zero]
    apply tendsto_dirac_scale a.mass_nonneg
    · simpa only [mass_dilate] using h.slMass
    · have hd (a : SLaw) (c : ℝ) : (a.dilate c).dev 0 = |c| * a.dev 0 := by
        simpa only [mul_zero] using a.dev_dilate c 0
      simpa only [hd, abs_zero, zero_mul] using hg.abs.mul (h.slDev 0)
  · have hd := tendsto_dilate_pos h hg.neg (neg_pos.mpr hc)
    simpa only [Function.comp_def, dilate_neg, reflect_reflect]
      using (continuous_reflect.tendsto _).comp hd

end OAI.NumberTheory.BSD.RADCOM.SLaw
