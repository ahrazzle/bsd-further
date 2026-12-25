/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Rect
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push
import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra
import Mathlib.Probability.Independence.Basic

/-!
# External sums of flags in rectangles

We reuse the pairing, interchange, and flat-extension helpers from
`OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra`, without any positivity
or normalization assumption on total ranks. All flags here can be general.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

namespace IsRect
variable {r : L → M → N} (h : IsRect r)
include h

private theorem mono {a a' : L} {b b' : M} (ha : a ≤ a') (hb : b ≤ b') : r a b ≤ r a' b' := by
  rw [← inf_eq_left, ← h.inf, inf_eq_left.mpr ha, inf_eq_left.mpr hb]

private theorem cross (a : L) (b : M) : r a ⊤ ⊓ r ⊤ b = r a b := by
  rw [← h.inf, inf_top_eq, top_inf_eq]

private theorem flip : IsRect (fun b a => r a b) where
  top := h.top
  inf _ _ _ _ := h.inf ..
  len _ _ := (h.len ..).trans (mul_comm ..)

/-- Embedding of the left lattice in the product. -/
theorem embed_left : Embed (total M) (r · ⊤) where
  nonneg := total_nonneg _
  top := h.top
  mono _ _ ha := h.mono ha le_rfl
  len_eq a := (h.len ..).trans (mul_comm ..)
  inf a a' := by rw [← h.inf, inf_idem]

theorem embed_right : Embed (total L) (r ⊤) := h.flip.embed_left

local notation "len₀" => OAI.NumberTheory.HeckeWeil.AR.len

local notation "ℒ" => pushF (r · ⊤)
local notation "ℛ" => pushF (r ⊤)

private theorem pair_left
    (x : F L) (z : F N) (c : ℝ) (hz : ∀ a : L, pair (indic (r a ⊤)) z = len₀ a * c)
    : pair (ℒ x) z = len₀ x * c :=
  pair_eq_of_cut (by simpa only [ind_top, ← h.top, total] using hz ⊤) fun t => by
    rw [h.embed_left.toPush.cut_pushF, hz]

private theorem pair_push_push (x : F L) (y : F M) : pair (ℒ x) (ℛ y) = len₀ x * len₀ y := by
  refine h.pair_left x (ℛ y) (len₀ y) fun a => ?_
  rw [pair_comm, mul_comm]
  refine h.flip.pair_left y (indic (r a ⊤)) (len₀ a) fun b => ?_
  rw [pair_comm, pair_ind, h.cross, h.len, mul_comm]

theorem rotates_left (x x' : F L) (y : F M) : Rotates (ℒ x) (ℒ x') (ℛ y) := by
  rw [Rotates, ← h.embed_left.pushF_cadd, h.pair_push_push, h.pair_push_push, h.pair_push_push,
    len_cadd, add_mul]

theorem rotates_right (y y' : F M) (x : F L) : Rotates (ℛ y) (ℛ y') (ℒ x) :=
  h.flip.rotates_left y y' x

theorem rectF_cadd (x x' : F L) (y y' : F M)
    : rectF r (cadd x x') (cadd y y') = cadd (rectF r x y) (rectF r x' y') := by
  rw [rectF, h.embed_left.pushF_cadd, h.embed_right.pushF_cadd]
  have h₁ := (h.rotates_right y y' (cadd x x'))
  rw [h.embed_left.pushF_cadd] at h₁
  exact (cadd_interchange (h.rotates_left x x' y) (h.rotates_left x x' y') (h.rotates_right y y' x)
    h₁).symm

theorem pair_rectF (x x' : F L) (y y' : F M)
    : pair (rectF r x y) (rectF r x' y')
      = total M * pair x x' + total L * pair y y' + len₀ x * len₀ y' + len₀ x' * len₀ y := by
  have h₁ := h.rotates_right y y' (cadd x x')
  rw [h.embed_left.pushF_cadd] at h₁
  rw [rectF, rectF,
    pair_cadd_cadd (h.rotates_left x x' y) (h.rotates_left x x' y') (h.rotates_right y y' x) h₁,
    h.pair_push_push, pair_comm (ℛ y) (ℒ x'), h.pair_push_push, h.embed_left.pair_pushF,
    h.embed_right.pair_pushF]

theorem len_rectF (x : F L) (y : F M)
    : len₀ (rectF r x y) = total M * len₀ x + total L * len₀ y := by
  rw [rectF, len_cadd, h.embed_left.len_pushF, h.embed_right.len_pushF]

theorem dil_rectF (t : ℝ) (x : F L) (y : F M)
    : dil t (rectF r x y) = rectF r (dil t x) (dil t y) := by
  rw [rectF, dil_cadd, rectF, h.embed_left.toPush.pushF_dil, h.embed_right.toPush.pushF_dil]

theorem size_rectF_sq (x : F L) (y : F M)
    : size (rectF r x y) ^ 2
      = total M * size x ^ 2 + total L * size y ^ 2 + 2 * (len₀ x * len₀ y) := by
  rw [rectF, size_sq_cadd, h.embed_left.size_pushF_sq, h.embed_right.size_pushF_sq,
    h.pair_push_push]

theorem dist_rectF_sq (x x' : F L) (y y' : F M)
    : dist (rectF r x y) (rectF r x' y') ^ 2
      = total M * dist x x' ^ 2 + total L * dist y y' ^ 2
        + 2 * ((len₀ x - len₀ x') * (len₀ y - len₀ y')) := by
  rw [dist_sq_eq, h.size_rectF_sq, h.size_rectF_sq, h.pair_rectF, dist_sq_eq, dist_sq_eq]
  ring

section

variable
  {K R S : Type*} [RankLat K] [RankLat R] [RankLat S]
  {s : N → K → R} {r' : M → K → S} {s' : L → S → R}

theorem rectF_assoc
    (hs : IsRect s) (hr' : IsRect r') (hs' : IsRect s') (ha : ∀ U V W, s (r U V) W = s' U (r' V W))
    (x : F L) (y : F M) (z : F K)
    : rectF s (rectF r x y) z = rectF s' x (rectF r' y z) := by
  unfold rectF
  rw [hs.embed_left.pushF_cadd, hs'.embed_right.pushF_cadd, (hs.rotates_left _ _ _).assoc]
  congr 1
  · refine cut_ext fun t => ?_
    rw [hs.embed_left.toPush.cut_pushF, h.embed_left.toPush.cut_pushF, ha, hr'.top,
      hs'.embed_left.toPush.cut_pushF]
  · congr 1
    · refine cut_ext fun t => ?_
      rw [hs.embed_left.toPush.cut_pushF, h.embed_right.toPush.cut_pushF, ha,
        hs'.embed_right.toPush.cut_pushF, hr'.embed_left.toPush.cut_pushF]
    · refine cut_ext fun t => ?_
      rw [hs.embed_right.toPush.cut_pushF, hs'.embed_right.toPush.cut_pushF,
        hr'.embed_right.toPush.cut_pushF, ← ha, h.top]

end

section
omit [RankLat L] [RankLat M] [RankLat N] h

private theorem image_coneFlat
    {A B : Type*} [RankLat A] [RankLat B]
    {c : ℝ} {f : A → B} (e : Embed c f)
    {X : Set (F A)} (hX : ConeFlat X)
    : ConeFlat (pushF f '' X) :=
  hX.image (c := Real.sqrt c) e.toPush.pushF_zero fun x y => by
    rw [← Real.sqrt_sq dist_nonneg, e.dist_pushF_sq, Real.sqrt_mul e.nonneg,
      Real.sqrt_sq dist_nonneg]

open MeasureTheory MeasurableSpace ProbabilityTheory

private theorem displ_of_total_zero {A : Type*} [RankLat A] {u u' : F A} (h0 : total A = 0)
    : displ u u' = 0 := by
  obtain ⟨S, hS, hu, hu'⟩ := exists_maxFlat_pair u u'
  obtain ⟨μ, hμ⟩ := hS.scores
  have := hμ.finite
  have : μ = 0 :=
    Measure.measure_univ_eq_zero.mp <| (ENNReal.toReal_eq_zero_iff _).mp
        (by change μ.real Set.univ = 0; rw [hμ.mass, rate_F, h0, mul_zero])
      |>.resolve_right (measure_ne_top μ _)
  simpa [this] using (hμ.map_diff hu hu').symm

private def seenSet
    {A B : Type*} [RankLat A] [RankLat B] (Z : Set (F B)) (κ : Measure (F B → ℝ)) (f : A → B)
    : Set (Set (F B → ℝ)) :=
  {R | MeasurableSet R ∧ ∃ a : A, ind (f a) ∈ Z ∧ seen (f a) =ᵐ[κ] R}

private theorem isPiSystem_seenSet
    {A B : Type*} [RankLat A] [RankLat B]
    {Z : Set (F B)} {κ : Measure (F B → ℝ)} {c c' : ℝ} {f : A → B}
    (hZ : MaxFlat Z) (hκ : ScoreLaw Z κ c') (ef : Embed c f)
    : IsPiSystem (seenSet Z κ f) := by
  rintro R ⟨mR, a, fa, e⟩ R' ⟨mR', a', fa', e'⟩ _
  exact ⟨
    mR.inter mR',
    a ⊓ a',
    (ef.inf a a').symm ▸ hZ.patch.inf_mem fa fa',
    (ef.inf a a').symm ▸ (hκ.seen_inf fa fa').trans (e.inter e')
  ⟩

private theorem comap_le_seenSet
    {A B : Type*} [RankLat A] [RankLat B]
    {Z : Set (F B)} {κ : Measure (F B → ℝ)} {c c' : ℝ} {f : A → B}
    (hZ : MaxFlat Z) (hκ : ScoreLaw Z κ c') (ef : Embed c f)
    {u : F A} (hu : pushF f u ∈ Z)
    : MeasurableSpace.comap (fun ω : F B → ℝ => ω (pushF f u)) inferInstance
      ≤ generateFrom (seenSet Z κ f) :=
  measurable_iff_comap_le.mp <| measurable_of_Ici fun t =>
    GenerateMeasurable.basic _ ⟨
      (measurable_pi_apply _) measurableSet_Ici,
      cut u t,
      ef.toPush.cut_pushF u t ▸ hZ.cut_mem hu t,
      ef.toPush.cut_pushF u t ▸ hκ.seen_cut hu t
    ⟩

end

open MeasureTheory MeasurableSpace ProbabilityTheory in
theorem displ_rectF (x x' : F L) (y y' : F M)
    : displ (rectF r x y) (rectF r x' y') = (displ x x').conv (displ y y') := by
  have ht : total N = total L * total M := by simpa only [h.top, total] using h.len ⊤ ⊤
  rcases eq_or_lt_of_le (total_nonneg L) with hL0 | hLpos
  · rw [displ_of_total_zero hL0.symm, displ_of_total_zero (by rw [ht, ← hL0, zero_mul]),
      Measure.zero_conv]
  rcases eq_or_lt_of_le (total_nonneg M) with hM0 | hMpos
  · rw [displ_of_total_zero hM0.symm, displ_of_total_zero (by rw [ht, ← hM0, mul_zero]),
      Measure.conv_zero]
  have hNpos : 0 < total N := ht.symm ▸ mul_pos hLpos hMpos
  obtain ⟨X, hX, hx, hx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨Y, hY, hy, hy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z, hZ, hL, hR⟩ :=
    coneFlat_cadd (image_coneFlat h.embed_left hX.flat) (image_coneFlat h.embed_right hY.flat)
      (by rintro _ ⟨a, -, rfl⟩ _ ⟨a', -, rfl⟩ _ ⟨b, -, rfl⟩; exact h.rotates_left a a' b)
      (by rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩ _ ⟨a, -, rfl⟩; exact h.rotates_right b b' a)
  obtain ⟨κ, hκ⟩ := scores_scale hZ (inv_nonneg.mpr hNpos.le)
  have := hκ.finite
  have : IsProbabilityMeasure κ :=
    ⟨by rw [← ofReal_measureReal, hκ.mass, rate_F, inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]⟩
  have hLx : ℒ x ∈ Z := hL ⟨x, hx, rfl⟩
  have hLx' : ℒ x' ∈ Z := hL ⟨x', hx', rfl⟩
  have hRy : ℛ y ∈ Z := hR ⟨y, hy, rfl⟩
  have hRy' : ℛ y' ∈ Z := hR ⟨y', hy', rfl⟩
  have hind : Indep (generateFrom (seenSet Z κ (r · ⊤))) (generateFrom (seenSet Z κ (r ⊤))) κ := by
    refine IndepSets.indep'
      (fun _ e => e.1)
      (fun _ e => e.1)
      (isPiSystem_seenSet hZ hκ h.embed_left) (isPiSystem_seenSet hZ hκ h.embed_right) ?_
    rw [IndepSets_iff]
    rintro R T ⟨-, a, fa, e⟩ ⟨-, b, fb, e'⟩
    rw [← measure_congr e, ← measure_congr e',
      ← measure_congr ((hκ.seen_inf fa fb).trans (e.inter e')), ← ofReal_measureReal,
      ← ofReal_measureReal, ← ofReal_measureReal, hκ.measure_seen (hZ.patch.inf_mem fa fb),
      hκ.measure_seen fa, hκ.measure_seen fb,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hNpos.le) (len_nonneg _)), h.cross, h.len,
      h.len, h.len, ht]
    congr 1
    field_simp
    simp only [total]
    ring
  have hk : IndepFun (fun ω => ω (ℒ x') - ω (ℒ x)) (fun ω => ω (ℛ y') - ω (ℛ y)) κ :=
    indep_of_indep_of_le hind
      ((measurable_iff_comap_le.mpr (comap_le_seenSet hZ hκ h.embed_left hLx')).sub
        (measurable_iff_comap_le.mpr (comap_le_seenSet hZ hκ h.embed_left hLx))).comap_le
      ((measurable_iff_comap_le.mpr (comap_le_seenSet hZ hκ h.embed_right hRy')).sub
        (measurable_iff_comap_le.mpr (comap_le_seenSet hZ hκ h.embed_right hRy))).comap_le
  have hconv
      : κ.map (fun ω => ω (rectF r x' y') - ω (rectF r x y))
        = (κ.map (fun ω => ω (ℒ x') - ω (ℒ x))).conv (κ.map (fun ω => ω (ℛ y') - ω (ℛ y))) := by
    rw [← hk.map_add_eq_map_conv_map (by fun_prop) (by fun_prop)]
    apply Measure.map_congr
    filter_upwards [hκ.ae_cadd hLx hRy, hκ.ae_cadd hLx' hRy'] with ω e e'
    change ω _ - ω _ = (ω (ℒ x') - ω (ℒ x)) + (ω (ℛ y') - ω (ℛ y))
    rw [rectF, rectF, e, e']
    ring
  rw [show κ.map (fun ω => ω (rectF r x' y') - ω (rectF r x y))
          = ENNReal.ofReal (total N)⁻¹ • displ (rectF r x y) (rectF r x' y') from
        hκ.map_diff (hZ.flat.cadd_mem hLx hRy) (hZ.flat.cadd_mem hLx' hRy'),
      hκ.map_diff hLx hLx', hκ.map_diff hRy hRy', h.embed_left.displ_pushF,
      h.embed_right.displ_pushF, smul_smul, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), ht,
      show (total L * total M)⁻¹ * total M = (total L)⁻¹ by field_simp,
      show (total L * total M)⁻¹ * total L = (total M)⁻¹ by field_simp, Measure.conv_smul_left,
      Measure.conv_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hLpos.le),
      mul_comm (total L)⁻¹, ← mul_inv_rev]
    at hconv
  have hne0 : ENNReal.ofReal (total L * total M)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos hLpos hMpos))).ne'
  have := congrArg (fun m => (ENNReal.ofReal (total L * total M)⁻¹)⁻¹ • m) hconv
  rwa [smul_smul, smul_smul, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_smul, one_smul]
    at this

end IsRect
end OAI.NumberTheory.BSD.RADCOM
