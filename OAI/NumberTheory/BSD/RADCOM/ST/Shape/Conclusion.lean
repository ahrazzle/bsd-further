/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Moment
import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.ST.Vague
import Mathlib.NumberTheory.Real.Irrational

/-!
# After Haar: fullness
-/

noncomputable section

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST

namespace Shape

variable {G : QGroup} {B : EvalBase} {R : Rotation B G} {a : Nat.Primes → ℤ}

public theorem infinite (haar : R.Haar) (tr : R.Trace a) : Infinite G := by
  rw [← not_finite_iff_infinite]
  intro h
  let U := Z.g ⁻¹' ({1} : Set G)
  have hop : IsOpen U := (isOpen_discrete _).preimage Z.continuous_g
  obtain ⟨c, hc, h⟩ :=
    VagueTendsto.near_support haar (x := (1 : Z G)) (by rw [Measure.support_eq_univ]; trivial)
      (hop.mem_nhds (by simp [U]))
  obtain ⟨n, hn⟩ := h.exists
  rw [Rotation.window, Measure.map_apply (R.measurable_θ n) hop.measurableSet] at hn
  obtain ⟨⟨p, ω⟩, he⟩ := nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.mpr hc).trans_le hn).ne'
  have et := tr p ω
  rw [show R.h p ω = 1 from he] at et
  simp only [OneMemClass.coe_one, Quaternion.re_one, mul_one] at et
  apply p.val.property.irrational_sqrt
  exact ⟨(a p : ℚ) / 2, by push_cast; linarith⟩

private def band (G : QGroup) : Set (Z G) := Z.t ⁻¹' Ioo 0 1

private def test (z : Z G) : ℝ := 4 * (z.g : ℍ).re ^ 2

private lemma test_continuous : Continuous (test (G := G)) := by
  unfold test
  fun_prop

private lemma band_bounded : Bornology.IsBounded (band G) := by
  have hc : IsCompact ((Z.t : Z G → ℝ) ⁻¹' Icc 0 1) := Z.isCompact_t isCompact_Icc
  exact hc.isBounded.subset (preimage_mono Ioo_subset_Icc_self)

/-- The time marginal gives the endpoints zero measure. The open unit window therefore
captures four times the Haar second moment of the real part. -/
private lemma moment_limit (haar : R.Haar) :
    Tendsto (fun n => ∫ z in band G, test z ∂R.window n) atTop (𝓝 (4 * G.moment)) := by
  have hm : MeasurableSet (band G) := Z.measurable_t measurableSet_Ioo
  have h0 : kappa G (frontier (band G)) = 0 := by
    refine measure_mono_null (Z.continuous_t.frontier_preimage_subset (Ioo 0 1)) ?_
    rw [kappa_time.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,
      frontier_Ioo zero_lt_one]
    exact ((finite_singleton (1 : ℝ)).insert 0).measure_zero _
  have he : (∫ z in band G, test z ∂kappa G) = 4 * G.moment := by
    rw [kappa, setIntegral_map hm test_continuous.aestronglyMeasurable
      Z.equivProd.symm.continuous.measurable.aemeasurable]
    change (∫ z in Prod.fst ⁻¹' Ioo 0 1, 4 * (z.2 : ℍ).re ^ 2 ∂volume.prod G.haar) = _
    rw [← prod_univ, setIntegral_prod_mul (fun _ : ℝ => (4 : ℝ)) (fun g : G => (g : ℍ).re ^ 2),
      setIntegral_const, setIntegral_univ]
    simp [QGroup.moment]
  rw [← he]
  exact VagueTendsto.setIntegral haar hm band_bounded h0 test_continuous

private lemma at_prime (tr : R.Trace a) (p : B.good) (n : ℝ) :
    pWeight p * (∫ ω, test (R.θ n ⟨p, ω⟩) ∂B.μ p) =
      logPrime p * ((a p : ℝ) / p.val.val) ^ 2 := by
  have hpos : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
  rw [← integral_const_mul]
  have e (ω : B.Ω p) :
      pWeight p * test (R.θ n ⟨p, ω⟩) = logPrime p * ((a p : ℝ) / p.val.val) ^ 2 := by
    rw [← tr p ω]
    simp only [pWeight, test, Rotation.θ_g, div_pow, mul_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  simp_rw [e]
  simp

private lemma window_eq (tr : R.Trace a) (n : ℝ) :
    ∃ s : Finset Nat.Primes, (∀ p ∈ s, logPrime p ∈ Ioo n (n + 1)) ∧
      (∫ z in band G, test z ∂R.window n) = ∑ p ∈ s, logPrime p * ((a p : ℝ) / p.val) ^ 2 := by
  classical
  let s := (B.bandPrimes n 0 1).filter (fun p : B.good => logPrime p - n ∈ Ioo 0 1)
  have mem (p : B.good) : p ∈ s ↔ logPrime p - n ∈ Ioo 0 1 := by
    rw [Finset.mem_filter, B.mem_bandPrimes]
    exact and_iff_right_of_imp fun h => Ioo_subset_Icc_self h
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro _ hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨hl, hu⟩ := (mem p).mp hp
    change logPrime p ∈ Ioo n (n + 1)
    exact ⟨sub_pos.mp hl, (sub_lt_iff_lt_add.mp hu).trans_eq (add_comm _ _)⟩
  have hm : MeasurableSet (band G) := Z.measurable_t measurableSet_Ioo
  have hi : IntegrableOn test (band G) (R.window n) :=
    (test_continuous.continuousOn.integrableOn_compact band_bounded.isCompact_closure).mono_set
      subset_closure
  rw [Finset.sum_map, ← integral_indicator hm,
    R.integral_window ((integrable_indicator_iff hm).mpr hi),
    tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp only [band, indicator, mem_preimage, Rotation.θ_t, ite_eq_left ((mem p).mp hp)]
    exact at_prime tr p n
  · intro p hp
    have hout := mt (mem p).mpr hp
    simp only [band, indicator, mem_preimage, Rotation.θ_t, ite_eq_right hout, integral_zero, mul_zero]

end Shape
open Shape

public theorem shape.{u} : Shape.{u} := by
  intro B G R a haar tr rankin
  have := infinite haar tr
  apply QGroup.full_of_moment
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between (show 1 < 4 * G.moment by linarith)
  apply rankin c hc
  have ht := (moment_limit haar).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (lt_mem_nhds hc')] with n hn
  obtain ⟨s, hs, he⟩ := window_eq tr n
  exact ⟨s, hs, hn.le.trans_eq he⟩

end OAI.NumberTheory.BSD.RADCOM.ST
