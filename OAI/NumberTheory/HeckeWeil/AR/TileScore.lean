/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Tiles
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Recovering scores

From the primitive event coupling `Tiles`, we get the full arithmetic:
meet/join etc. interpreted pointwise (mod null), score laws by levels,
thus also displacement laws by calls (which just use shift, lattice
operations and length). Thus distances and pairings via scores.
Work on the given maximal flat throughout, so its linearity applies
directly to the error in pointwise addition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Tiles

variable
  {X : Type*} [Flags X]
  {S : Set X} {μ : Measure (X → ℝ)} {c : ℝ} (h : Tiles S μ c)
  {x y : X}
include h

lemma ae_eq (hx : x ∈ S) {f : (X → ℝ) → ℝ}
    (k : ∀ t : ℝ, seen (cut x t) =ᵐ[μ] {ω | t ≤ f ω}) :
    ∀ᵐ ω ∂μ, ω x = f ω := by
  have p : ∀ᵐ ω ∂μ, ∀ t : ℚ, (t : ℝ) ≤ ω x ↔ t ≤ f ω :=
    ae_all_iff.mpr fun t => ((h.seen_cut hx t).symm.trans (k t)).mono fun _ => Iff.of_eq
  filter_upwards [p] with ω hw
  -- Strict rational upper bounds determine a real number.
  exact eq_of_forall_lt_rat_iff_lt fun q => by
    simpa only [not_le] using not_congr (hw q)

lemma ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0 := by
  apply h.ae_eq h.maximal.flat.zero_mem
  intro t
  rw [cut_zero]
  split_ifs with ht
  · simpa [ht] using h.seen_top
  · simpa [ht] using h.seen_bot

lemma ae_shift (hx : x ∈ S) (s : ℝ) :
    ∀ᵐ ω ∂μ, ω (shift x s) = ω x + s := by
  apply h.ae_eq (h.maximal.shift_mem hx s)
  intro t
  rw [cut_shift]
  simpa only [sub_le_iff_le_add] using h.seen_cut hx (t - s)

lemma ae_anchor (s : ℝ) : ∀ᵐ ω ∂μ, ω (anchor s) = s := by
  filter_upwards [h.ae_shift h.maximal.flat.zero_mem s, h.ae_zero] with ω hw h0
  simpa [anchor, h0] using hw

lemma ae_dil (hx : x ∈ S) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂μ, ω (dil s x) = s * ω x := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa using h.ae_zero
  apply h.ae_eq (h.maximal.flat.dil_mem hx s)
  intro t
  rw [cut_dil hs]
  simpa only [div_le_iff₀' hs] using h.seen_cut hx (t / s)

lemma ae_ind {U} (hu : ind U ∈ S) :
    ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1 := by
  classical
  have k : ∀ᵐ ω ∂μ, ω (ind U) = if ω ∈ seen U then 1 else 0 := by
    apply h.ae_eq hu
    intro t
    filter_upwards [h.seen_bot, h.seen_top] with ω hb ht
    rw [cut_ind]

    have : ω ∉ seen (⊥ : Obj X) := (Iff.of_eq hb).not.mpr id
    have : ω ∈ seen (⊤ : Obj X) := (Iff.of_eq ht).mpr trivial
    split_ifs <;> grind
  filter_upwards [k] with ω hw
  split_ifs at hw <;> simp [hw]

variable [CutTheory X]

lemma total : μ.real univ = c * rate X := by
  rw [← measureReal_congr h.seen_top, h.mass h.maximal.patch.top_mem, ← total_obj (X := X)]
  rfl

lemma ae_inf (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y) := by
  apply h.ae_eq (h.maximal.inf_mem hx hy)
  intro t
  rw [cut_inf]
  refine (h.seen_inf (h.maximal.cut_mem hx t) (h.maximal.cut_mem hy t)).trans ?_
  simp only [le_min_iff]
  exact (h.seen_cut hx t).inter (h.seen_cut hy t)

lemma ae_sup (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y) := by
  apply h.ae_eq (h.maximal.sup_mem hx hy)
  intro t
  rw [cut_sup]
  refine (h.seen_sup (h.maximal.cut_mem hx t) (h.maximal.cut_mem hy t)).trans ?_
  simp only [le_max_iff]
  exact (h.seen_cut hx t).union (h.seen_cut hy t)

variable [LawTheory X]

lemma map_eval (hx : x ∈ S) :
    μ.map (fun ω => ω x) = c.toNNReal • displ 0 x := by
  have := h.finite
  apply Measure.ext_of_Ici
  intro a
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := _ • _),
    measureReal_nnreal_smul_apply, Real.coe_toNNReal _ h.nonneg, tail_displ,
    map_measureReal_apply (measurable_pi_apply _) measurableSet_Ici]
  change ENNReal.ofReal (μ.real {ω | a ≤ ω x}) = _
  rw [← measureReal_congr (h.seen_cut hx a), h.mass (h.maximal.cut_mem hx a)]

lemma lp (hx : x ∈ S) : MemLp (fun ω => ω x) 2 μ := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable]
  have k : Integrable (fun t => t ^ 2) (μ.map (fun ω => ω x)) := by
    rw [h.map_eval hx]
    exact (displ_sq ..).smul_measure_nnreal
  exact k.comp_measurable (measurable_pi_apply _)

lemma integrable (hx : x ∈ S) : Integrable (fun ω => ω x) μ := by
  have := h.finite
  exact (h.lp hx).integrable (by norm_num)

lemma mean (hx : x ∈ S) : (∫ ω, ω x ∂μ) = c * len x := by
  have k := integral_map (μ := μ) (measurable_pi_apply x).aemeasurable
    (measurable_id'.aestronglyMeasurable)
  rw [h.map_eval hx, integral_smul_nnreal_measure, displ_mean] at k
  simpa [NNReal.smul_def, h.nonneg] using k.symm

variable [StrikeAPI]

lemma map_diff (hx : x ∈ S) (hy : y ∈ S) :
    μ.map (fun ω => ω y - ω x) = c.toNNReal • displ x y := by
  have := h.finite
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  refine strike_ext ((integrable_map_measure measurable_id'.aestronglyMeasurable
    k.aemeasurable).mpr ((h.integrable hy).sub (h.integrable hx)))
    (displ_int x y).smul_measure_nnreal fun s => ?_
  rw [strike, strike, integral_map k.aemeasurable (by fun_prop), integral_smul_nnreal_measure,
    NNReal.smul_def, Real.coe_toNNReal _ h.nonneg, smul_eq_mul, ← strike, displ_call]
  have hw := h.maximal.shift_mem hx s
  have hz := h.maximal.inf_mem hy hw
  rw [call, gap_eq, mul_sub, ← h.mean hy, ← h.mean hz,
    ← integral_sub (h.integrable hy) (h.integrable hz)]
  apply integral_congr_ae
  filter_upwards [h.ae_inf hy hw, h.ae_shift hx s] with ω hi hs
  rw [hi, hs]
  grind

lemma second (hx : x ∈ S) (hy : y ∈ S) :
    (∫ ω, (ω y - ω x) ^ 2 ∂μ) = c * dist x y ^ 2 := by
  have k : Measurable (fun ω : X → ℝ => ω y - ω x) := by fun_prop
  have g := integral_map (μ := μ) k.aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable
  rw [h.map_diff hx hy, integral_smul_nnreal_measure, displ_area, area_bt] at g
  simpa [NNReal.smul_def, h.nonneg] using g.symm

lemma sq (hx : x ∈ S) :
    (∫ ω, ω x ^ 2 ∂μ) = c * size x ^ 2 := by
  rw [← dist_origin_left, ← h.second h.maximal.flat.zero_mem hx]
  apply integral_congr_ae
  filter_upwards [h.ae_zero] with ω hw
  simp [hw]

omit [StrikeAPI] in
lemma integrable_mul (hx : x ∈ S) (hy : y ∈ S) :
    Integrable (fun ω => ω x * ω y) μ := (h.lp hx).integrable_mul (h.lp hy)

lemma integral_mul (hx : x ∈ S) (hy : y ∈ S) :
    (∫ ω, ω x * ω y ∂μ) = c * pair x y := by
  have e := h.second hx hy
  have ix := (h.lp hx).integrable_sq
  have iy := (h.lp hy).integrable_sq
  have ixy := (h.integrable_mul hx hy).const_mul 2
  erw [show (fun ω : X → ℝ => (ω y - ω x) ^ 2) =
      fun ω => (ω x ^ 2 + ω y ^ 2) - 2 * (ω x * ω y) from funext fun ω => by ring,
    integral_sub (ix.add iy) ixy, integral_add ix iy, integral_const_mul,
    h.sq hx, h.sq hy] at e
  rw [pair]
  linarith

lemma ae_cadd (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y := by
  let f (ω : X → ℝ) := ω (cadd x y) - (ω x + ω y)
  have hz := h.maximal.flat.cadd_mem hx hy
  have k {w : X} (hw : w ∈ S) :
      (∫ ω, f ω * ω w ∂μ) = 0 := by
    simp only [f, sub_mul, add_mul]
    erw [integral_sub (h.integrable_mul hz hw) ((h.integrable_mul hx hw).add
      (h.integrable_mul hy hw)), integral_add (h.integrable_mul hx hw) (h.integrable_mul hy hw),
      h.integral_mul hz hw, h.integral_mul hx hw, h.integral_mul hy hw,
      h.maximal.flat.linear hx hy hw, mul_add, sub_self]
  have pf : MemLp f 2 μ := (h.lp hz).sub ((h.lp hx).add (h.lp hy))
  have i {w : X} (hw : w ∈ S) : Integrable (fun ω => f ω * ω w) μ :=
    pf.integrable_mul (h.lp hw)
  have nz : (∫ ω, (f ω) ^ 2 ∂μ) = 0 := by
    erw [show (fun ω => (f ω) ^ 2) = fun ω => f ω * ω (cadd x y) - (f ω * ω x + f ω * ω y)
        from funext fun ω => by dsimp [f]; ring,
      integral_sub (i hz) ((i hx).add (i hy)), integral_add (i hx) (i hy),
      k hx, k hy, k hz, add_zero, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => sq_nonneg _) pf.integrable_sq).mp nz] with ω hw
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

lemma law : ScoreLaw S μ c where
  finite := h.finite
  mass := h.total
  lp := h.lp
  integral := h.mean
  integral_mul := h.integral_mul
  map_eval := h.map_eval
  map_diff := h.map_diff
  ae_zero := h.ae_zero
  ae_anchor := h.ae_anchor
  ae_inf := h.ae_inf
  ae_sup := h.ae_sup
  ae_shift := h.ae_shift
  ae_dil := h.ae_dil
  ae_cadd := h.ae_cadd
  seen_cut := h.seen_cut
  seen_bot := h.seen_bot
  seen_top := h.seen_top
  ae_ind := h.ae_ind
  measure_seen := h.mass
  seen_inf := h.seen_inf
  seen_sup := h.seen_sup

end Tiles

variable {X : Type*} [Flags X] [CutTheory X] [StrikeAPI] [LawTheory X]

lemma MaxFlat.law {S : Set X} (h : MaxFlat S) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, ScoreLaw S μ c := by
  obtain ⟨ν, m⟩ := Stone.model h.patch hc
  exact ⟨_, (m.tiles h).law⟩

end OAI.NumberTheory.HeckeWeil.AR
