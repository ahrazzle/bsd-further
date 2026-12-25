/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivLip
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak divergence pullback along affine maps

For a lifted field `F = L ∘ G`, pull back the divergence bound to `G ∘ g`
along `g y = a + L y`. No rank restriction on L.
Mollify `G`. For smooth fields the two divergences are the same trace, since
`tr (G' ∘ L) = tr (L ∘ G')`, and the weak bound for `F` tested on a translated
bump is a pointwise bound for the mollified field.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.DivBound
open Set Topology Filter MeasureTheory Convolution

variable
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω : Set E} {s : Set Y} {F : E → E} {G : E → Y} {c : E → ℝ}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]

/-! Locality of the divergence bound. -/

lemma of_local (hF : ContinuousOn F Ω) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ interior Ω, ∃ s ∈ 𝓝 x, DivBound s F c) :
    DivBound Ω F c := by
  classical
  refine ⟨hF, hc, ?_⟩
  intro φ hφ _ _ μ _
  have he (x : interior Ω) :
      ∃ (s : Set E) (b : ContDiffBump x.val), DivBound s F c ∧ tsupport b ⊆ interior s := by
    obtain ⟨s,hs,hd⟩ := h x x.prop
    obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr hs)
    exact ⟨s, ⟨r/2,r,half_pos hr,half_lt_self hr⟩, hd,
      by rw [ContDiffBump.tsupport_eq]; exact hr'⟩
  choose s b hd hb using he
  let U (x : interior Ω) := Metric.ball x.val (b x).rIn
  have hcvr : tsupport φ ⊆ ⋃ x, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hφ.loc hx⟩, Metric.mem_ball_self (b _).rIn_pos⟩
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover hφ.compact _ (fun _ => Metric.isOpen_ball) hcvr
  clear hcvr
  induction t using Finset.induction_on generalizing φ with
  | empty =>
    rw [show pairing φ F c = 0 from funext fun x =>
      pair_out (fun hx => by simpa using ht hx)]
    simp
  | @insert x t _ ih =>
    let ψ y := φ y * b x y
    let χ y := φ y * (1 - b x y)
    have hψ : Test (s x) ψ := ⟨hφ.smooth.mul (b x).contDiff,
      fun y => mul_nonneg (hφ.nonneg y) (b x).nonneg, hφ.compact.mul_right,
      tsupport_mul_subset_right.trans (hb x)⟩
    have hχ : Test Ω χ := ⟨hφ.smooth.mul (contDiff_const.sub (b x).contDiff),
      fun y => mul_nonneg (hφ.nonneg y) (sub_nonneg.mpr (b x).le_one), hφ.compact.mul_right,
      tsupport_mul_subset_left.trans hφ.loc⟩
    have eq : pairing φ F c = fun y => pairing ψ F c y + pairing χ F c y := by
      funext y
      unfold pairing
      rw [show φ = ψ + χ by ext; simp [ψ, χ, mul_sub],
        fderiv_add (hψ.smooth.differentiable one_ne_zero y)
          (hχ.smooth.differentiable one_ne_zero y),
        Pi.add_apply, add_apply, add_mul]
      abel
    rw [eq, integral_add (hψ.integrable (hd x).continuousOn (hd x).cost)
      (hχ.integrable hF hc)]
    refine add_nonneg ((hd x).weak hψ μ) (ih hχ ?_)
    intro y hy
    have hy' := ht (tsupport_mul_subset_left hy)
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hy'
    refine hy'.resolve_left (fun hu => ?_)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
    filter_upwards [(b x).eventuallyEq_one_of_mem_ball hu] with z hz
    simp [χ, hz]

lemma of_local_add (hF : ContinuousOn F Ω) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ interior Ω, ∀ ε > (0:ℝ), ∃ s ∈ 𝓝 x, DivBound s F (fun y => c y + ε)) :
    DivBound Ω F c := by
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), DivBound Ω F (fun y => c y + ε) :=
    eventually_mem_nhdsWithin.mono fun ε hε =>
      of_local hF (hc.add continuousOn_const) (fun x hx => h x hx ε hε)
  refine of_tendsto he (fun x hx => (hF x hx).tendsto.comp tendsto_snd) (fun x hx => ?_)
  rw [← add_zero (c x)]
  exact ((hc x hx).tendsto.comp tendsto_snd).add (tendsto_fst.mono_right nhdsWithin_le_nhds)

/-! Affine pullback by mollification. -/

section
open ContinuousLinearMap
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The divergence of a mollified field along the affine map `y ↦ a + L y`.
The derivative is the integral over `z` of the rank-one maps `v ↦ k' (L v) • H z`, whose traces are
`k' (L (H z))`. Here `k'` is the derivative of `k` at `a + L y - z`. -/
private lemma hasDivAt_mollify {k : E → ℝ} (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    {H : E → Y} (hH : LocallyIntegrable H μ) (a : E) (L : Y →L[ℝ] E) (y : Y) :
    HasDivAt (fun y => (k ⋆[lsmul ℝ ℝ, μ] H) (a + L y))
      (∫ z, fderiv ℝ k (a + L y - z) (L (H z)) ∂μ) y := by
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have hd := (hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk hH (a + L y)).comp y
    (L.hasFDerivAt.const_add a)
  convert (HasDivAt.of_hasFDerivAt hd :
    HasDivAt (fun y => (k ⋆[lsmul ℝ ℝ, μ] H) (a + L y)) _ y) using 1
  symm
  let T : (E →L[ℝ] Y) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => LinearMap.trace ℝ Y (M ∘L L).toLinearMap
      map_add' := fun M N => by rw [add_comp]; exact map_add (LinearMap.trace ℝ Y) _ _
      map_smul' := fun r M => by rw [smul_comp]; exact map_smul (LinearMap.trace ℝ Y) r _ }
  have hi := ((hc.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL E)
    (hk.continuous_fderiv one_ne_zero) hH (a + L y)).integrable_swap
  change T _ = _
  rw [convolution_eq_swap, ← T.integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact LinearMap.trace_smulRight ((fderiv ℝ k (a + L y - z)) ∘L L).toLinearMap (H z)

/-- The weak bound, tested on a translated and reflected bump. -/
private lemma mollify_le (h : DivBound Ω F c) {k : E → ℝ} {x : E}
    (ht : Test Ω (fun z => k (x - z))) (hk : Differentiable ℝ k) :
    ∫ z, fderiv ℝ k (x - z) (F z) ∂μ ≤ (k ⋆[lsmul ℝ ℝ, μ] c) x := by
  have hd z : fderiv ℝ (fun z => k (x - z)) z = -fderiv ℝ k (x - z) := by
    have := (hk (x - z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
    exact this.fderiv.trans (by ext v; simp)
  have hF : Integrable (fun z => -fderiv ℝ k (x - z) (F z)) μ :=
    (ht.integrable (μ := μ) h.continuousOn (c := fun _ => 0) continuousOn_const).congr
      (Eventually.of_forall fun z => by simp [pairing, hd])
  have hc : Integrable (fun z => k (x - z) * c z) μ :=
    (ht.integrable (μ := μ) (F := fun _ => 0) continuousOn_const h.cost).congr
      (Eventually.of_forall fun z => by simp [pairing])
  have hw := h.weak ht μ
  simp only [pairing, hd, neg_apply] at hw
  rw [integral_add hF hc, integral_neg] at hw
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Cutting a continuous field off to a compact set makes it integrable. -/
private lemma integrable_cutoff {Z : Type*} [NormedAddCommGroup Z] {K : Set E} (hK : IsCompact K)
    {f : E → Z} (hf : ContinuousOn f K) : Integrable (K.indicator f) μ :=
  (integrable_indicator_iff hK.measurableSet).mpr (hf.integrableOn_compact hK)

/-- Mollifications of a field cut off to `K` converge to it inside `K`, also along moving points. -/
private lemma mollify_tendsto {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {ι : Type*} {l : Filter ι} {b : ι → ContDiffBump (0 : E)}
    (hb : Tendsto (fun i => (b i).rOut) l (𝓝 0)) {K : Set E} {f : E → Z}
    (hf : ContinuousOn f K) (hi : Integrable (K.indicator f) μ) {x : E} (hx : K ∈ 𝓝 x)
    {p : ι → E} (hp : Tendsto p l (𝓝 x)) :
    Tendsto (fun i => ((b i).normed μ ⋆[lsmul ℝ ℝ, μ] K.indicator f) (p i)) l (𝓝 (f x)) := by
  refine ContDiffBump.convolution_tendsto_right hb
    (Eventually.of_forall fun _ => hi.aestronglyMeasurable) ?_ hp
  exact ((hf.continuousAt hx).tendsto.congr'
    (mem_of_superset hx fun _ hz => (indicator_of_mem hz f).symm)).comp tendsto_snd

end

/-- Affine pullback when the field lifts. -/
lemma pull (h : DivBound Ω F c) (a : E) (L : Y →L[ℝ] E)
    (hG : ContinuousOn G Ω) (hlift : ∀ x ∈ Ω, L (G x) = F x)
    (hmap : MapsTo (fun y => a + L y) s (interior Ω)) :
    DivBound s (fun y => G (a + L y)) (fun y => c (a + L y)) := by
  have hg : Continuous fun y => a + L y := by fun_prop
  have hm : MapsTo (fun y => a + L y) s Ω := fun _ hy => interior_subset (hmap hy)
  refine of_local (hG.comp hg.continuousOn hm) (h.cost.comp hg.continuousOn hm) fun y₀ hy₀ => ?_
  borelize E
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let μ : Measure E := .addHaar
  -- Cut off to a closed ball `K` around the image point, inside `Ω`.
  obtain ⟨R, hR, hKΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp (hmap (interior_subset hy₀)))
  let K := Metric.closedBall (a + L y₀) R
  have iG : Integrable (K.indicator G) μ :=
    integrable_cutoff μ (isCompact_closedBall _ _) (hG.mono hKΩ)
  have ic : Integrable (K.indicator c) μ :=
    integrable_cutoff μ (isCompact_closedBall _ _) (h.cost.mono hKΩ)
  have hK : DivBound K (fun z => L (K.indicator G z)) (K.indicator c) :=
    (h.restrict hKΩ).congr
      (fun z hz => by rw [indicator_of_mem hz, hlift z (hKΩ hz)])
      (fun z hz => (indicator_of_mem hz c).symm)
  let b (n : ℕ) : ContDiffBump (0 : E) :=
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let t := (fun y => a + L y) ⁻¹' Metric.ball (a + L y₀) (R / 2)
  refine ⟨t, (Metric.isOpen_ball.preimage hg).mem_nhds (Metric.mem_ball_self (half_pos hR)), ?_⟩
  -- Bumps of radius below `R / 2` centred over `t` stay in `K`.
  have hbound : ∀ᶠ n in atTop, DivBound t
      (fun y => ((b n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator G) (a + L y))
      (fun y => ((b n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] K.indicator c) (a + L y)) := by
    filter_upwards [hb.eventually (gt_mem_nhds (half_pos hR))] with n hn
    have hk : ContDiff ℝ 1 ((b n).normed μ) := (b n).contDiff_normed
    have hc := (b n).hasCompactSupport_normed (μ := μ)
    refine of_ae ?_ ?_ fun ν _ => Eventually.of_forall fun y hy => ?_
    · exact ((hc.contDiff_convolution_left _ hk iG.locallyIntegrable).comp
        (contDiff_const.add L.contDiff)).locallyLipschitz.locallyLipschitzOn
    · exact ((hc.contDiff_convolution_left _ hk
        ic.locallyIntegrable).continuous.comp hg).continuousOn
    · rw [(hasDivAt_mollify μ hk hc iG.locallyIntegrable a L y).trace]
      refine mollify_le μ hK ⟨hk.comp (contDiff_const.sub contDiff_id),
        fun z => (b n).nonneg_normed _, hc.comp_homeomorph (Homeomorph.subLeft _), ?_⟩
        (hk.differentiable one_ne_zero)
      have hy' : dist (a + L y) (a + L y₀) < R / 2 := (interior_subset hy : y ∈ t)
      refine (closure_minimal (t := Metric.closedBall (a + L y) (b n).rOut) (fun z hz => ?_)
        Metric.isClosed_closedBall).trans ((Metric.closedBall_subset_ball' (by linarith)).trans
          Metric.ball_subset_interior_closedBall)
      have := (b n).support_normed_eq (μ := μ) ▸ (show a + L y - z ∈ Function.support _ from hz)
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      exact (mem_ball_zero_iff.mp this).le
  have hnear {y : Y} (hy : y ∈ t) : K ∈ 𝓝 (a + L y) :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hy)
      ((Metric.ball_subset_ball (half_le_self hR.le)).trans Metric.ball_subset_closedBall)
  have hpath (y : Y) : Tendsto (fun p : ℕ × Y => a + L p.2) (atTop ×ˢ 𝓝[t] y) (𝓝 (a + L y)) :=
    (hg.tendsto y).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  exact of_tendsto hbound
    (fun y hy => mollify_tendsto μ (hb.comp tendsto_fst) (hG.mono hKΩ) iG
      (hnear hy) (hpath y))
    (fun y hy => mollify_tendsto μ (hb.comp tendsto_fst) (h.cost.mono hKΩ) ic
      (hnear hy) (hpath y))

private lemma nonneg_of_const {r : ℝ} (h : DivBound Ω (fun _ => 0) (fun _ => r))
    {x : E} (hx : x ∈ interior Ω) : 0 ≤ r := by
  borelize E
  obtain ⟨k, hk, hc, hd, hnn, hkx⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (isOpen_interior.mem_nhds hx)
  have ht : Test Ω k := ⟨hd, fun x => (hnn (mem_range_self x)).1, hc, hk⟩
  let μ : Measure E := .addHaar
  have hp : 0 < ∫ y, k y ∂μ := integral_pos_of_integrable_nonneg_nonzero hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport hc) ht.nonneg (by rw [hkx]; exact one_ne_zero)
  have hw := h.weak ht μ
  simp only [pairing, map_zero, zero_add, integral_mul_const] at hw
  exact nonneg_of_mul_nonneg_right hw hp

private lemma at_flat (h : DivBound Ω F c) {x : E} (hx : x ∈ interior Ω)
    (hz : F x = 0) (hd : HasFDerivAt F (0 : E →L[ℝ] E) x) : 0 ≤ c x := by
  let s := Metric.ball (0 : E) 1
  let l := 𝓝[>] (0 : ℝ)
  have hs : (0 : E) ∈ interior s := by simp [s, Metric.isOpen_ball.interior_eq]
  have hmap : ∀ᶠ t in l, MapsTo (fun y : E => x + t • y) s (interior Ω) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    intro y hy
    apply hr'
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have : ‖y‖ < 1 := by simpa [s] using hy
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le this.le) ht.2
  have he : ∀ᶠ t in l, DivBound s (fun y => t⁻¹ • F (x + t • y)) (fun y => c (x + t • y)) := by
    filter_upwards [hmap, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    exact h.pull x (t • ContinuousLinearMap.id ℝ E) (G := fun z => t⁻¹ • F z)
      (continuousOn_const.smul h.continuousOn) (fun z _ => smul_inv_smul₀ ht'.ne' _) ht
  have ht y : Tendsto (fun p => x + p.1 • p.2) (l ×ˢ 𝓝[s] y) (𝓝 x) := by
    have hf : Tendsto Prod.fst (l ×ˢ 𝓝[s] y) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hg : Tendsto Prod.snd (l ×ˢ 𝓝[s] y) (𝓝 y) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa using (hf.smul hg).const_add x
  refine nonneg_of_const (r := c x) (of_tendsto he ?_ (fun y _ =>
    (h.cost.continuousAt (mem_interior_iff_mem_nhds.mp hx)).tendsto.comp (ht y))) hs
  intro y _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(ht y).eventually (hd.isLittleO.def hε),
    prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin]
  rintro ⟨t,z⟩ hp ⟨ht : 0 < t,hz'⟩
  have hb : ‖F (x + t • z)‖ ≤ ε * (t * ‖z‖) := by
    simpa [hz, norm_smul, Real.norm_of_nonneg ht.le] using hp
  change dist (t⁻¹ • F (x + t • z)) 0 < ε
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht]
  refine hb.trans_lt ?_
  rw [mul_comm t ε]
  exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right ht (by simpa [s] using hz')) hε

/-- Weak bound implies pointwise bound at any differentiability point. -/
lemma le (h : DivBound Ω F c) {x : E} (hx : x ∈ interior Ω)
    {t : ℝ} (hd : HasDivAt F t x) : t ≤ c x := by
  let L := fderiv ℝ F x
  let G y := F x + L (y-x)
  have hG y : HasFDerivAt G L y := by
    exact (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add (F x)
  have hbd : DivBound Ω (fun y => -G y) (fun _ => -t) :=
    of_contDiff (contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).neg
      continuousOn_const (fun y _ => HasDivAt.neg (by
        rw [← hd.trace]
        exact .of_hasFDerivAt (hG y)))
  rw [← sub_nonneg, sub_eq_add_neg]
  refine (h.add hbd).at_flat hx (by simp [G]) ?_
  change HasFDerivAt (F + -G) _ _
  simpa [L] using hd.differentiableAt.hasFDerivAt.add (hG x).neg

end OAI.NumberTheory.BSD.RADCOM.DivBound
