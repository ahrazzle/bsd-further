/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Open and closed upper tails, quantiles
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

lemma Ici_antitone : Antitone (fun t ↦ a.μ.real (Ici t)) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
lemma Ioi_le_Ici (t) : a.μ.real (Ioi t) ≤ a.μ.real (Ici t) :=
  measureReal_mono Ioi_subset_Ici_self
lemma Ici_le_Ioi (h : s < t) : a.μ.real (Ici t) ≤ a.μ.real (Ioi s) :=
  measureReal_mono (Ici_subset_Ioi.mpr h)

lemma Iic_eq (t) : a.μ.real (Iic t) = a.mass - a.μ.real (Ioi t) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]; rfl
lemma Iio_eq (t) : a.μ.real (Iio t) = a.mass - a.μ.real (Ici t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]; rfl

lemma Ici_reflect (t) : a.reflect.μ.real (Ici t) = a.mass - a.μ.real (Ioi (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ici, ← Iic_eq]
  simp [Measure.real]
lemma Ioi_reflect (t) : a.reflect.μ.real (Ioi t) = a.mass - a.μ.real (Ici (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, ← Iio_eq]
  simp [Measure.real]

lemma Ici_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) := by
  have hI : (⋂ s : Iio t, Ici (s : ℝ)) = Ici t := by
    ext x
    simp only [mem_iInter, mem_Ici, Subtype.forall, mem_Iio]
    refine ⟨fun hx ↦ le_of_not_gt fun hxt ↦ ?_, fun hx s hs ↦ hs.le.trans hx⟩
    obtain ⟨s, hxs, hst⟩ := exists_between hxt
    exact hxs.not_ge (hx s hst)
  have h := (ENNReal.tendsto_toReal (measure_ne_top a.μ _)).comp
    (tendsto_measure_iInter_atTop (μ := a.μ) (s := fun s : Iio t ↦ Ici (s : ℝ))
      (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h ↦ Ici_subset_Ici.mpr h)
      ⟨⟨t - 1, sub_one_lt t⟩, measure_ne_top _ _⟩)
  rw [hI] at h
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact hc.trans_le (a.Ici_antitone (le_of_lt hs))
  · obtain ⟨⟨u, hu⟩, huc⟩ := (h.eventually (gt_mem_nhds hc)).exists
    filter_upwards [Ioo_mem_nhdsLT hu] with s hs
    exact (a.Ici_antitone hs.1.le).trans_lt huc

lemma Ioi_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (a.Ici_left t)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)
    (.of_forall a.Ioi_le_Ici)

lemma Ioi_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) := by
  have hneg : Tendsto Neg.neg (𝓝[>] t) (𝓝[<] (-t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs; exact neg_lt_neg (mem_Ioi.mp hs)⟩
  have h := (tendsto_const_nhds (x := a.mass)).sub ((a.reflect.Ici_left (-t)).comp hneg)
  simpa only [Function.comp_def, Ici_reflect, neg_neg, sub_sub_cancel] using h

lemma Ici_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ioi_right t) tendsto_const_nhds
    (.of_forall a.Ioi_le_Ici)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)

lemma call_secant_right (t) :
    Tendsto (fun s ↦ (a.call t - a.call s) / (s - t)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ici_right t) tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).1)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).2)

lemma Ici_atTop : Tendsto (fun s ↦ a.μ.real (Ici s)) atTop (𝓝 0) := by
  have hI : (⋂ s : ℝ, Ici s) = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦
      (lt_add_one x).not_ge (mem_iInter.mp hx (x + 1))
  have h := (ENNReal.tendsto_toReal (measure_ne_top a.μ _)).comp
    (tendsto_measure_iInter_atTop (μ := a.μ) (s := Ici)
      (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h ↦ Ici_subset_Ici.mpr h) ⟨0, measure_ne_top _ _⟩)
  simpa only [hI, measure_empty, ENNReal.toReal_zero, Function.comp_def, Measure.real] using h

lemma Ioi_atBot : Tendsto (fun s ↦ a.μ.real (Ioi s)) atBot (𝓝 a.mass) := by
  have h := (tendsto_const_nhds (x := a.mass)).sub (a.reflect.Ici_atTop.comp tendsto_neg_atBot_atTop)
  simpa only [Function.comp_def, Ici_reflect, neg_neg, sub_sub_cancel, sub_zero] using h

lemma Ici_atBot : Tendsto (fun s ↦ a.μ.real (Ici s)) atBot (𝓝 a.mass) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le a.Ioi_atBot tendsto_const_nhds
    a.Ioi_le_Ici (fun _ ↦ a.measureReal_le_mass _)

/-! ### Quantiles -/

variable {r : ℝ}

lemma le_quant_iff (hr : r ∈ Ioo 0 a.mass) :
    t ≤ a.quant r ↔ r ≤ a.μ.real (Ici t) := by
  rw [quant, ite_eq_left (mem_Ioo.mp hr)]
  let S := {t | r ≤ a.μ.real (Ici t)}
  have hne : S.Nonempty := by
    obtain ⟨t,h⟩ := (a.Ici_atBot.eventually (eventually_gt_nhds hr.2)).exists
    exact ⟨t,h.le⟩
  have hb : BddAbove S := by
    obtain ⟨t,h⟩ := (a.Ici_atTop.eventually (eventually_lt_nhds hr.1)).exists
    exact ⟨t, fun _ hs ↦ le_of_not_ge fun h' ↦ h.not_ge (le_trans hs (a.Ici_antitone h'))⟩
  refine ⟨fun ht ↦ ?_, fun ht ↦ le_csSup hb ht⟩
  apply ge_of_tendsto (a.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hs ht)
  exact le_trans hu (a.Ici_antitone hsu.le)

lemma quant_lt_iff (hr : r ∈ Ioo 0 a.mass) :
    a.quant r < t ↔ a.μ.real (Ici t) < r := by
  rw [← not_le, a.le_quant_iff hr, not_le]

lemma quant_antitone : AntitoneOn a.quant (Ioo 0 a.mass) :=
  fun _ hr _ hs hrs ↦ (a.le_quant_iff hr).mpr (hrs.trans ((a.le_quant_iff hs).mp le_rfl))

lemma quant_mem (hr : r ∈ Ioo 0 a.mass) :
    r ∈ Icc (a.μ.real (Ioi (a.quant r))) (a.μ.real (Ici (a.quant r))) := by
  refine ⟨le_of_tendsto (a.Ici_right _) ?_, (a.le_quant_iff hr).mp le_rfl⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((a.quant_lt_iff hr).mp hs).le

lemma quant_of_notMem (hr : r ∉ Ioo 0 a.mass) : a.quant r = 0 :=
  ite_eq_right (mt mem_Ioo.mpr hr)

lemma quant_measurable : Measurable a.quant := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioo 0 a.mass) measurableSet_Ioo
  · exact Antitone.measurable (fun x y ↦ a.quant_antitone x.property y.property)
  · rw [show (Ioo 0 a.mass)ᶜ.domRestrict a.quant = (fun _ ↦ 0)
        from funext fun x ↦ a.quant_of_notMem x.property]
    exact measurable_const

lemma map_quant : (volume.restrict (Ioo 0 a.mass)).map a.quant = a.μ := by
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply a.quant_measurable measurableSet_Ici,
    Measure.restrict_apply (a.quant_measurable measurableSet_Ici)]
  calc
    _ = volume (Ioc 0 (a.μ.real (Ici t))) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := a.mass)] with r hr
      change (r ∈ Ioo 0 a.mass) = (r ∈ Ioc 0 a.mass) at hr
      change (t ≤ a.quant r ∧ r ∈ Ioo 0 a.mass) = (r ∈ Ioc _ _)
      apply propext
      refine ⟨fun h ↦ ⟨h.2.1,(a.le_quant_iff h.2).mp h.1⟩, fun h ↦ ?_⟩
      have hr' : r ∈ Ioo 0 a.mass := hr.mpr ⟨h.1,h.2.trans (a.measureReal_le_mass _)⟩
      exact ⟨(a.le_quant_iff hr').mpr h.2,hr'⟩
    _ = _ := by rw [Real.volume_Ioc, sub_zero, ofReal_measureReal]

lemma integral_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    (∫ r in Ioo 0 a.mass, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← integral_map a.quant_measurable.aemeasurable _, map_quant]
  rw [map_quant]; exact hf.1

lemma integrable_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    Integrable (fun r ↦ f (a.quant r)) (volume.restrict (Ioo 0 a.mass)) := by
  rw [← a.map_quant] at hf
  exact (integrable_map_measure hf.1 a.quant_measurable.aemeasurable).mp hf

lemma quant_int_on : Integrable a.quant (volume.restrict (Ioo 0 a.mass)) :=
  a.integrable_quant a.integrable

lemma quant_int : Integrable a.quant volume := by
  have h : (Ioo 0 a.mass).indicator a.quant = a.quant := by
    funext r; by_cases hr : r ∈ Ioo 0 a.mass
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr, a.quant_of_notMem hr]
  rw [← h]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr a.quant_int_on

lemma integral_quant_full {f : ℝ → ℝ} (hf : Integrable f a.μ) (h0 : f 0 = 0) :
    (∫ r, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← a.integral_quant hf]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr; rw [a.quant_of_notMem hr, h0]

lemma integral_abs_quant_eq : (∫ r, |a.quant r|) = a.dev 0 := by
  rw [a.integral_quant_full a.integrable.abs (by simp)]
  simp [dev]

variable {a b}

lemma TailLE.mass (h : a.TailLE b) : a.mass ≤ b.mass :=
  le_of_tendsto_of_tendsto' a.Ici_atBot b.Ici_atBot h
lemma TailLE.Ioi (h : a.TailLE b) (t) : a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  le_of_tendsto_of_tendsto' (a.Ici_right t) (b.Ici_right t) h
lemma tailLE_iff_Ioi : a.TailLE b ↔ ∀ t, a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  ⟨TailLE.Ioi, fun h t ↦ le_of_tendsto_of_tendsto' (a.Ioi_left t) (b.Ioi_left t) h⟩

lemma tailLE_of_lt
    (h : ∀ s t, s < t → a.μ.real (Ioi t) ≤ b.μ.real (Ici s)) : a.TailLE b := by
  intro t
  apply ge_of_tendsto (b.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hu'⟩ := exists_between (show s < t from hs)
  exact (a.Ici_le_Ioi hu').trans (h s u hu)

lemma TailLE.quant (h : a.TailLE b) (hr : r ∈ Ioo 0 a.mass) : a.quant r ≤ b.quant r :=
  (b.le_quant_iff ⟨hr.1,hr.2.trans_le h.mass⟩).mpr ((a.quant_mem hr).2.trans (h _))

lemma TailLE.reflect (h : a.TailLE b) (hm : a.mass = b.mass) :
    b.reflect.TailLE a.reflect := by
  intro t; rw [Ici_reflect, Ici_reflect, hm]; exact sub_le_sub_left (h.Ioi _) _

lemma TailLE.integral_nonneg_test (h : a.TailLE b) {f : ℝ → ℝ} (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x) (ha : Integrable f a.μ) (hb : Integrable f b.μ) :
    ∫ x, f x ∂a.μ ≤ ∫ x, f x ∂b.μ := by
  have hsub : Ioo 0 a.mass ⊆ Ioo 0 b.mass := Ioo_subset_Ioo le_rfl h.mass
  rw [← a.integral_quant ha, ← b.integral_quant hb]
  refine le_trans ?_ (setIntegral_mono_set (b.integrable_quant hb)
    (.of_forall fun _ ↦ hn _) (Eventually.of_forall hsub))
  exact setIntegral_mono_on (a.integrable_quant ha)
    (IntegrableOn.mono_set (b.integrable_quant hb) hsub) measurableSet_Ioo
    (fun _ hr ↦ hf (h.quant hr))

lemma TailLE.callLE (h : a.TailLE b) : a.CallLE b := fun t ↦
  h.integral_nonneg_test (fun _ _ he ↦ max_le_max (sub_le_sub_right he _) le_rfl)
    (fun _ ↦ le_max_right ..) (a.call_int t) (b.call_int t)

lemma TailLE.putLE (h : a.TailLE b) (hm : a.mass = b.mass) : b.PutLE a := by
  simpa using (h.reflect hm).callLE.reflect

lemma TailLE.moment (h : a.TailLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment :=
  h.callLE.moment hm

lemma TailLE.eq (h : a.TailLE b) (hm : a.mass = b.mass)
    (hM : a.moment = b.moment) : a = b :=
  h.callLE.antisymm ((callLE_iff_putLE hm.symm hM.symm).mpr (h.putLE hm))

lemma TailLE.rfl : a.TailLE a := fun _ ↦ le_rfl
lemma TailLE.antisymm (h : a.TailLE b) (k : b.TailLE a) : a = b :=
  h.callLE.antisymm k.callLE

lemma TailLE.call_sub (h : a.TailLE b) (hst : s ≤ t) :
    a.call s - a.call t ≤ b.call s - b.call t := by
  rw [call, call, call, call, ← integral_sub (a.call_int _) (a.call_int _),
    ← integral_sub (b.call_int _) (b.call_int _)]
  refine h.integral_nonneg_test ?_ ?_
    ((a.call_int _).sub (a.call_int _)) ((b.call_int _).sub (b.call_int _))
  · intro x y hxy; grind
  · intro x; exact sub_nonneg.mpr (max_le_max (sub_le_sub_left hst x) le_rfl)

lemma tailLE_iff_call_sub : a.TailLE b ↔
    ∀ s t, s ≤ t → a.call s - a.call t ≤ b.call s - b.call t := by
  refine ⟨fun h _ _ ↦ h.call_sub, fun h t ↦ ?_⟩
  apply le_of_tendsto_of_tendsto (a.call_secant_left t) (b.call_secant_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (h _ _ (le_of_lt hs)) (sub_nonneg.mpr (le_of_lt hs))

lemma TailLE.mul_left (h : a.TailLE b) (c : SLaw) : (c * a).TailLE (c * b) := by
  rw [tailLE_iff_call_sub]
  intro s t hst
  rw [call_mul, call_mul, call_mul, call_mul,
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..),
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..)]
  exact integral_mono ((c.call_mul_int ..).sub (c.call_mul_int ..))
    ((c.call_mul_int ..).sub (c.call_mul_int ..))
    (fun _ ↦ h.call_sub (sub_le_sub_right hst _))

lemma TailLE.mul_right (h : a.TailLE b) (c : SLaw) : (a * c).TailLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left c

variable (a b)

end OAI.NumberTheory.BSD.RADCOM.SLaw
