/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Block
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.ST.QField
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.NumberTheory.BSD.RADCOM.Region.SplitProof
public import OAI.NumberTheory.BSD.RADCOM.Region.RayProof
import OAI.NumberTheory.BSD.RADCOM.HMat.DetCalculus

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open Filter Topology
open scoped Quaternion

theorem continuous_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    : Continuous (I.capacity C) := by
  obtain ⟨Y, hy, hs⟩ := getT h
  rw [show I.capacity C = _ from funext fun W => formula' h W hy hs]
  exact continuous_const.mul (continuous_detP.comp (pullL Y).continuous)

theorem lipschitz_capacity
    {ι : Type} {I C : HMat ι} (h : I.IsCost C) {s : Set (HMat ι)} (hs : Bornology.IsBounded s)
    : ∃ K, LipschitzOnWith K (I.capacity C) s := by
  obtain ⟨Y, hy, hys⟩ := getT h
  rw [show I.capacity C = _ from funext fun W => formula' h W hy hys]
  have hl := (pullL Y).lipschitzWith
  obtain ⟨R, hR⟩ := (hl.isBounded_image hs).exists_norm_le
  have hm : Set.MapsTo (pullL Y) s (Set.Iic (R • 1)) := fun X hX =>
    (le_norm_smul_one _).trans (smul_le_smul_of_nonneg_right (hR _ ⟨X, hX, rfl⟩) posDef_one.nonneg)
  exact ⟨
    _,
    (ContinuousLinearMap.mul ℝ ℝ (factor I C Y)).lipschitzWith.comp_lipschitzOnWith
      ((lipschitzOnWith_detP _).comp hl.lipschitzOnWith hm)
  ⟩

theorem capacity_growth {ι : Type} {I C : HMat ι} (h : I.IsCost C)
    : ∃ K : ℝ, 0 < K ∧ ∀ (W : HMat ι), I.capacity C W ≤ K * ‖W‖ ^ (I.mat.rank - C.mat.rank) := by
  obtain ⟨Y, hy, hs⟩ := getT h
  let M := ‖pullL Y‖ + 1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨
    factor I C Y * M ^ (I.mat.rank - C.mat.rank),
    mul_pos (factor_pos h hy) (pow_pos hM _),
    fun W => ?_
  ⟩
  have hb : ‖W.pull Y‖ ≤ M * ‖W‖ :=
    ((pullL Y).le_opNorm W).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [formula' h W hy hs, mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (factor_pos h hy).le
  apply (detP_mono (le_norm_smul_one _)).trans
  rw [detP_smul (norm_nonneg _), detP_one, mul_one, hy.card]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

theorem continuousAt_tinv {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hp : 0 < I.capacity C W)
    : ContinuousAt (I.tinv C) W := by
  obtain ⟨Y, hy, hs⟩ := getT h
  apply ContinuousAt.congr_of_eventuallyEq (f := fun X => (X.pull Y)⁻¹.push Y)
  · exact (pushL Y).continuous.continuousAt.comp
      ((hasFDerivAt_inv (((pos_iff' h hy hs).mp hp).isUnit)).continuousAt.comp (f := pullL Y)
        (x := W) (pullL Y).continuous.continuousAt)
  · filter_upwards [(continuous_capacity h).continuousAt.eventually (lt_mem_nhds hp)] with X hX
    exact tinv_tframe h hX hy hs

theorem hasDerivAt_capacity
    {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
    {f : ℝ → HMat ι} {t : ℝ} (hp : 0 < I.capacity C (f t)) (hd : HasDerivAt f W t)
    : HasDerivAt
      (fun x => I.capacity C (f x))
      (I.capacity C (f t) * ((I.tinv C (f t)).mat * W.mat).tr) t := by
  obtain ⟨Y, hy, hs⟩ := getT h
  have hd' : HasDerivAt (fun x => (f x).pull Y) (W.pull Y) t :=
    (pullL Y).hasFDerivAt.comp_hasDerivAt t hd
  rw [← inner_eq_tr, tinv_tframe h hp hy hs, real_inner_comm, ← inner_pull, real_inner_comm,
    show I.capacity C = _ from funext fun X => formula' h X hy hs]
  simp only [mul_assoc]
  exact (ContinuousLinearMap.mul ℝ ℝ (factor I C Y)).hasFDerivAt.comp_hasDerivAt t
    (hd'.hmat_detP ((pos_iff' h hy hs).mp hp))

theorem capacity_pos_add_ref {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι)
    : ∀ᶠ t : ℝ in atTop, 0 < I.capacity C (W + t • I) := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • W + I) atTop (𝓝 I) := by
    simpa only [zero_smul, zero_add] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const W).add_const I
  filter_upwards [eventually_gt_atTop 0, ht.eventually
    ((continuous_capacity h).continuousAt.eventually (lt_mem_nhds (capacity_self_pos h)))]
    with t ht hW
  rw [show W + t • I = t • (t⁻¹ • W + I) by rw [smul_add, smul_inv_smul₀ ht.ne'],
    capacity_smul h _ ht.le]
  exact mul_pos (pow_pos ht _) hW

theorem exists_rat_padding
    {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {ε : ℝ} (he : 0 < ε)
    : ∃ s : ℚ,
      0 < s ∧ 0 < I.capacity C (W + s • I) ∧ I.capacity C (W + s • I) < I.capacity C W + ε := by
  let f := fun t : ℝ => I.capacity C (W + t • I)
  have hf : Continuous f :=
    (continuous_capacity h).comp (continuous_const.add (continuous_id.smul continuous_const))
  let b := I.capacity C W + ε
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, 0 < s ∧ f s ∈ Set.Ioo 0 b := by
    obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and (capacity_pos_add_ref h W)).exists
    rcases lt_or_ge (f t) b with hlt | hge
    · exact ⟨t, ht, ht', hlt⟩
    · have h0 : f 0 < b := by simpa [f, b]
      obtain ⟨a, ha, ha'⟩ := exists_between h0
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo ht.le hf.continuousOn ⟨ha, ha'.trans_le hge⟩
      exact ⟨s, hs.1, (capacity_nonneg h _).trans_lt ha, ha'⟩
  have he' := (eventually_gt_nhds hs).and (hf.continuousAt.eventually (isOpen_Ioo.mem_nhds hs'))
  obtain ⟨_, ⟨ht, ht'⟩, q, rfl⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast s) _ he'
  refine ⟨q, by exact_mod_cast ht, ?_⟩
  simpa only [f, Rat.cast_smul_eq_qsmul] using ht'

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof

namespace OAI.NumberTheory.BSD.RADCOM.HMat

export RegionProof
  (relDelta_nonneg relDelta_self relDelta_pos capacity_zero_cost relDelta_diagId relDelta_one)

namespace IsCost
export RegionProof
  (exists_tframe_in tstrict_iff_quad tstrict_iff_posDef eventually_le_padding tendsto_capacity
    capacity_tframe capacity_nonneg capacity_pos capacity_pos_of_tstrict capacity_self_pos
    capacity_mono capacity_mono_tle capacity_congr capacity_smul capacity_change_ref capacity_pull
    tinv_nonneg tinv_mul tinv_mul_apply tinv_quad_pos tinv_resolvent tinv_antitone
    continuous_capacity lipschitz_capacity capacity_growth continuousAt_tinv hasDerivAt_capacity
    capacity_pos_add_ref exists_rat_padding capacity_sum capacity_schur tinv_sum_orthogonal
    capacity_point tinv_point teq_point exists_curve_col capacity_curve capacity_curve_supported
    pull_tinv_curve tle_curve capacity_add_smul_cost capacity_critical isCost_tcompress
    rank_tcompress capacity_ray_const capacity_add_ray_cost capacity_slope capacity_ray
    capacity_ray_of_pos capacity_ray_smul capacity_ray_cut capacity_curve_ray_cost)
end IsCost

end OAI.NumberTheory.BSD.RADCOM.HMat
