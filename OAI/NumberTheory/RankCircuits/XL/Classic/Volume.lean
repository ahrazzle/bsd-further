/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Hyperbolic modular region has finite measure. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open MeasureTheory UpperHalfPlane ModularGroup Set ENNReal

theorem volume_open : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  refine ⟨fun s hs hn => ?_⟩
  rw [← pos_iff_ne_zero, volume_eq_lintegral, setLIntegral_pos_iff (by fun_prop)]
  refine ((isOpenEmbedding_coe.isOpenMap s hs).measure_pos volume (hn.image _)).trans_le
    (measure_mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨by simp [z.im_pos.ne'], _, hz, rfl⟩

theorem volume_fd : volume fd < ∞ := by
  let R : Set (ℝ × ℝ) := Icc (-(1 / 2)) (1 / 2) ×ˢ Ioi (1 / 2)
  have hp :=
    Complex.volume_preserving_equiv_real_prod.restrict_preimage (show MeasurableSet R from
      measurableSet_Icc.prod measurableSet_Ioi)
  have h1 : IntegrableOn (fun x : ℝ × ℝ => x.2 ^ (-2 : ℤ)) R := by
    unfold IntegrableOn R
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    apply Integrable.comp_snd (f := fun y => y ^ (-2 : ℤ))
    simp_rw [← Real.rpow_intCast]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have h3 : IntegrableOn (fun z : ℂ => z.im ^ (-2 : ℤ)) (UpperHalfPlane.coe '' fd) := by
    refine IntegrableOn.mono_set ((hp.integrable_comp h1.1).mpr h1) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨abs_le.mp hz.2, ?_⟩
    change 1 / 2 < z.im
    nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  rw [volume_eq_lintegral]
  simpa only [zpow_neg, zpow_ofNat, ← inv_pow, HasFiniteIntegral, enorm_eq_nnnorm, nnnorm_pow,
      nnnorm_inv, one_div]
    using h3.2

end OAI.NumberTheory.RankCircuits.XL.Classic
