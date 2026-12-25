/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Closure
public import OAI.NumberTheory.HeckeWeil.AR.Scores
import OAI.NumberTheory.BSD.RADCOM.C15.SumCut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scores on event charts

Read addition from the cuts of the cone sum. Integrating the represented
superlevel events gives the trace and pairing identities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Filter MeasureTheory OAI.NumberTheory.HeckeWeil.AR

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Type*} [Flags X]
variable {C : EventChart (Obj X) μ} {z w : Ω → ℝ} {f g : X} {a : ℝ}

namespace EventChart
namespace Score

lemma congr (h : C.Score z f) (he : z =ᵐ[μ] w) : C.Score w f where
  lo_bot := h.lo_bot
  ae_nonneg := (he.and h.ae_nonneg).mono fun _ h => h.1 ▸ h.2
  bounded := by
    obtain ⟨b, hb⟩ := h.bounded
    exact ⟨b, (he.and hb).mono fun _ h => h.1 ▸ h.2⟩
  nonneg := h.nonneg
  has_cut ht := (h.has_cut ht).congr (he.mono fun _ he => by simp only [mem_ofPred, he])

lemma cut_nonpos (h : C.Score z f) (ha : a ≤ 0) : cut f a = ⊤ := by
  apply top_unique
  simpa only [cut_zero, ite_eq_left ha] using cut_mono h.nonneg a

lemma le (h : C.Score z f) (i : C.Score w g)
    (hz : ∀ᵐ r ∂μ, z r ≤ w r) : f ≤ g := by
  refine le_iff_cut.mpr fun t => ?_
  rcases le_or_gt t 0 with ht | ht
  · rw [i.cut_nonpos ht]
    exact le_top
  exact (h.has_cut ht).le (i.has_cut ht) (hz.mono fun _ hz hx => hx.trans hz)

lemma eq (h : C.Score z f) (i : C.Score w g) (hz : z =ᵐ[μ] w) : f = g :=
  le_antisymm (h.le i hz.le) (i.le h hz.symm.le)

lemma aemeasurable (h : C.Score z f) : AEMeasurable z μ := by
  refine NullMeasurable.aemeasurable (measurable_of_Ici fun t => ?_)
  rcases le_or_gt t 0 with ht | ht
  · exact C.univ.nullMeasurable.congr (h.ae_nonneg.mono fun _ hz =>
      propext (iff_of_true trivial (ht.trans hz)))
  exact (h.has_cut ht).nullMeasurable

lemma norm_bounded (h : C.Score z f) : ∃ b, ∀ᵐ r ∂μ, ‖z r‖ ≤ b := by
  obtain ⟨b, hb⟩ := h.bounded
  refine ⟨b, ?_⟩
  filter_upwards [h.ae_nonneg, hb] with r hr hr'
  rwa [Real.norm_of_nonneg hr]

lemma integrable [IsFiniteMeasure μ] (h : C.Score z f) : Integrable z μ :=
  .of_bound h.aemeasurable.aestronglyMeasurable _ h.norm_bounded.choose_spec

lemma integrable_mul [IsFiniteMeasure μ] (h : C.Score z f) (i : C.Score w g) :
    Integrable (fun r => z r * w r) μ :=
  i.integrable.bdd_mul h.aemeasurable.aestronglyMeasurable h.norm_bounded.choose_spec

lemma zero (hlo : C.lo = ⊥) : C.Score (fun _ => 0) 0 where
  lo_bot := hlo
  ae_nonneg := Eventually.of_forall fun _ => le_rfl
  bounded := ⟨0, Eventually.of_forall fun _ => le_rfl⟩
  nonneg := le_rfl
  has_cut ht := by
    simp only [not_le.mpr ht, ofPred_false, cut_zero, ↓reduceIte, ← hlo]
    exact C.empty

lemma dil (h : C.Score z f) (ha : 0 ≤ a) : C.Score (fun r => a * z r) (dil a f) := by
  rcases ha.eq_or_lt with he | ha'
  · simpa only [← he, zero_mul, dil_zero_left] using zero h.lo_bot
  refine ⟨h.lo_bot, h.ae_nonneg.mono fun _ => mul_nonneg ha, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h.bounded
    exact ⟨a*b, hb.mono fun _ hr => mul_le_mul_of_nonneg_left hr ha⟩
  · simpa only [dil_zero] using dil_mono a h.nonneg
  · intro t ht
    rw [cut_dil ha']
    exact (h.has_cut (div_pos ht ha')).congr (Eventually.of_forall fun _ =>
      div_le_iff₀' ha')

/-- Rational splits suffice for the intersection of events. To identify the cut,
compare the represented event with each real split separately. -/
lemma has_cut_add [CutTheory X] [ScoreTheory X] (h : C.Score z f) (i : C.Score w g)
    {t : ℝ} (ht : 0 < t) : C.Has {r | t ≤ z r + w r} (cut (cadd f g) t) := by
  let Q := {q : ℚ // (q : ℝ) ∈ Ioo 0 t}
  obtain ⟨q, hq, hqt⟩ := exists_rat_btwn ht
  have : Nonempty Q := ⟨⟨q, hq, hqt⟩⟩
  let V := ⨅ q : Q, cut f q.val ⊔ cut g (t - q.val)
  have split (r : Ω) (a : ℝ) (hr : t ≤ z r + w r) : a ≤ z r ∨ t - a ≤ w r := by
    rcases le_total a (z r) with ha | ha
    · exact Or.inl ha
    exact Or.inr (sub_le_iff_le_add'.mpr (hr.trans (add_le_add_left ha _)))
  have repr : C.Has {r | t ≤ z r + w r} V := by
    have hu := C.has_iInter fun q : Q =>
      (h.has_cut q.property.1).union (i.has_cut (sub_pos.mpr q.property.2))
    refine hu.congr ?_
    filter_upwards [h.ae_nonneg, i.ae_nonneg] with r hz hw
    simp only [mem_iInter, mem_union, mem_ofPred]
    refine ⟨fun hall => ?_, fun hr q => split r q.val hr⟩
    -- If the sum falls short, a rational between z r and t - w r fails both tests.
    by_contra! hlt
    obtain ⟨a, ha, hb⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr hlt)
    have ha' : (a : ℝ) ∈ Ioo 0 t := ⟨hz.trans_lt ha, hb.trans_le (sub_le_self _ hw)⟩
    exact (hall ⟨a, ha'⟩).elim (not_le.mpr ha) (not_le.mpr (lt_sub_comm.mp hb))
  have eq : V = cut (cadd f g) t := by
    refine le_antisymm (le_cut_cadd_iff.mpr fun a => ?_)
      (le_iInf fun q : Q => cut_cadd_le_sup f g t q.val)
    rcases le_or_gt a 0 with ha | ha
    · simp [h.cut_nonpos ha]
    rcases le_or_gt (t - a) 0 with hb | hb
    · simp [i.cut_nonpos hb]
    exact repr.le ((h.has_cut ha).union (i.has_cut hb)) (Eventually.of_forall fun r => split r a)
  exact eq ▸ repr

lemma add [CutTheory X] [ScoreTheory X] (h : C.Score z f) (i : C.Score w g) :
    C.Score (fun r => z r + w r) (cadd f g) where
  lo_bot := h.lo_bot
  ae_nonneg := (h.ae_nonneg.and i.ae_nonneg).mono fun _ hx => add_nonneg hx.1 hx.2
  bounded := by
    obtain ⟨b, hb⟩ := h.bounded
    obtain ⟨c, hc⟩ := i.bounded
    exact ⟨b + c, (hb.and hc).mono fun _ hx => add_le_add hx.1 hx.2⟩
  nonneg := (cadd_zero _).ge.trans (cadd_mono h.nonneg i.nonneg)
  has_cut := h.has_cut_add i

variable [IsFiniteMeasure μ]

/-- Integrate a weighted layer formula. -/
lemma layer_cake (h : C.Score z f) (hw : Integrable w μ) {l : ℝ → ℝ}
    (hl : ∀ t : ℝ, t ≤ 0 → l t = 0)
    (hu : ∀ t : ℝ, 0 < t → l t = C.scale * ∫ r, {r | t ≤ z r}.indicator w r ∂μ) :
    ∫ t, l t = C.scale * ∫ r, z r * w r ∂μ := by
  let K (r : Ω) (t : ℝ) := (Ioc 0 (z r)).indicator (fun _ => w r) t
  let R : Set (Ω × ℝ) := {s | s.2 ∈ Ioc 0 (z s.1)}
  have hR : NullMeasurableSet R (μ.prod volume) :=
    (nullMeasurableSet_lt aemeasurable_const measurable_snd.aemeasurable).inter
      (nullMeasurableSet_le measurable_snd.aemeasurable
        (h.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod volume) := by
    have he : Function.uncurry K = R.indicator (w ∘ Prod.fst) := by
      rfl
    rw [he]
    exact (hw.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).aestronglyMeasurable.indicator₀ hR
  have hK : Integrable (Function.uncurry K) (μ.prod volume) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun r => ?_, ?_⟩
    · change Integrable ((Ioc 0 (z r)).indicator (fun _ => w r)) volume
      rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn]
      exact integrable_const _
    · refine (hw.norm.bdd_mul h.aemeasurable.aestronglyMeasurable
        h.norm_bounded.choose_spec).congr ?_
      filter_upwards [h.ae_nonneg] with r hr
      simp only [Function.uncurry, K, norm_indicator_eq_indicator_norm]
      rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Measure.real,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr]
  have hr : (∫ r, ∫ t, K r t ∂volume ∂μ) = ∫ r, z r * w r ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h.ae_nonneg] with r hr
    dsimp only [K]
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr]
  rw [← hr, integral_integral_swap hK, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change l t = C.scale * ∫ r, K r t ∂μ
  rcases le_or_gt t 0 with ht | ht
  · simp [hl t ht, K, Set.indicator, not_lt.mpr ht]
  rw [hu t ht]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases hr : t ≤ z r <;> simp [K, ht, hr]

lemma len_eq (h : C.Score z f) : len f = C.scale * ∫ r, z r ∂μ := by
  have q := h.layer_cake (l := tailLen (cut f)) (integrable_const 1)
  simp only [mul_one] at q
  rw [len_eq_cut]
  refine q (fun t ht => ?_) fun t ht => ?_
  · rw [tailLen, h.cut_nonpos ht, ite_eq_left ht]
    exact sub_self _
  · rw [tailLen, ite_eq_right (not_le.mpr ht), sub_zero, (h.has_cut ht).len_eq,
      integral_indicator₀ (h.has_cut ht).nullMeasurable, setIntegral_const,
      smul_eq_mul, mul_one, h.lo_bot, len_bot, zero_add]

variable [CutTheory X] [ScoreTheory X]

lemma pair_ind_eq (h : C.Score z f) {A x} (hx : C.Has A x) :
    pair f (ind x) = C.scale * ∫ r, A.indicator z r ∂μ := by
  have em (r) : A.indicator z r = z r * A.indicator (fun _ => 1) r := by
    by_cases hr : r ∈ A <;> simp [hr]
  simp_rw [em]
  rw [← integral_layer_pair]
  refine h.layer_cake ((integrable_const _).indicator₀ hx.nullMeasurable)
    (fun t ht => ?_) fun t ht => ?_
  · rw [layer, h.cut_nonpos ht, ite_eq_left ht, sub_self]
  · have g := (h.has_cut ht).inter hx
    simp only [layer, ite_eq_right (not_le.mpr ht), sub_zero, indicator_indicator]
    rw [pair_ind, g.len_eq, integral_indicator₀ g.nullMeasurable, setIntegral_const,
      smul_eq_mul, mul_one, h.lo_bot, len_bot, zero_add]

lemma pair_eq (h : C.Score z f) (i : C.Score w g) :
    pair f g = C.scale * ∫ r, z r * w r ∂μ := by
  rw [← integral_layer_pair]
  refine h.layer_cake i.integrable (fun t ht => ?_) fun t ht => ?_
  · rw [layer, h.cut_nonpos ht, ite_eq_left ht, sub_self]
  · simp only [layer, ite_eq_right (not_le.mpr ht), sub_zero]
    rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm, i.pair_ind_eq (h.has_cut ht)]

lemma size_sq (h : C.Score z f) : size f ^ 2 = C.scale * ∫ r, (z r)^2 ∂μ := by
  simpa only [sq, pair_self] using h.pair_eq h

end Score

lemma scores_flat [IsFiniteMeasure μ] [CutTheory X] [ScoreTheory X] (hlo : C.lo = ⊥) :
    ConeFlat {x | ∃ z, C.Score z x} where
  zero_mem := ⟨_, Score.zero hlo⟩
  dil_mem := by
    rintro x ⟨z, h⟩ t
    rw [← dil_max_zero t]
    exact ⟨_, h.dil (le_max_right ..)⟩
  cadd_mem := by
    rintro x y ⟨z, h⟩ ⟨w, i⟩
    exact ⟨_, h.add i⟩
  linear := by
    rintro _ _ _ ⟨z, h⟩ ⟨w, i⟩ ⟨v, j⟩
    rw [(h.add i).pair_eq j, h.pair_eq j, i.pair_eq j]
    simp_rw [add_mul]
    rw [integral_add (h.integrable_mul j) (i.integrable_mul j), mul_add]

end EventChart
end OAI.NumberTheory.BSD.RADCOM
end
end
