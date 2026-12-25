/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Range
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor Real MeasureTheory ProbabilityTheory Set
open OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace

variable {R : Type}
variable (v : Studio R)

def gain (x : Plane) := ∫ z, ⟪x,z⟫⁺ ∂stdGaussian Plane

/-- The first axis and the transverse plane are independent. -/
private lemma gaussian :
    MeasurePreserving (fun p : (ℝ × ℝ) × Plane =>
      (WithLp.toLp 2 (p.1.1, p.2), p.1.2))
      (joint.prod (stdGaussian Plane)) ((stdGaussian Site).prod intervalLaw) := by
  have h : MeasurePreserving (WithLp.toLp 2) ((stdGaussian ℝ).prod (stdGaussian Plane))
      (stdGaussian Site) := by
    refine ⟨by fun_prop, Measure.ext_of_charFun (funext fun x => ?_)⟩
    rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
      ← Complex.exp_add]
    simp only [← Complex.ofReal_pow, WithLp.prod_norm_sq_eq_of_L2, Complex.ofReal_add]
    ring_nf
    rfl
  exact (h.prod (MeasurePreserving.id _)).comp
    ((measurePreserving_prodAssoc _ _ _).symm.comp
      (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc _ _ _)))

variable [Finite R] [Nonempty R]

private lemma one_tap (x : Plane) (n : ℕ) :
    (∫ z in v.cut, chart x z ∂blend Site (intervalLaw.map (radius 1 n))) =
      radial ((n+1) * v.δ) / (n+1) * gain x := by
  let f (p : (ℝ × ℝ) × Plane) : Site :=
    radius 1 n p.1.2 • WithLp.toLp 2 (p.1.1, p.2)
  have hs : v.cut ⊆ {0}ᶜ := by
    intro z hz e
    change z = 0 at e
    subst z
    change 0 < v.focal 0 at hz
    simp [focal, v.δ_pos.not_gt] at hz
  have he : f ⁻¹' v.cut = event ((n+1)*v.δ) ×ˢ univ := by
    ext p
    simp only [Set.mem_preimage, cut, Set.mem_ofPred_eq, focal_apply, event,
      Set.mem_prod, Set.mem_univ, and_true, f, WithLp.ofLp_smul,
      Prod.smul_fst, smul_eq_mul, radius, one_mul]
    rw [sub_pos]
    field_simp
  rw [blend_map Site _ (by fun_prop), Measure.restrict_restrict_of_subset hs,
    ← gaussian.map_eq, Measure.map_map (by fun_prop) gaussian.measurable]
  change (∫ z in v.cut, chart x z ∂(joint.prod (stdGaussian Plane)).map f) = _
  rw [setIntegral_map v.measurableSet_cut (by unfold chart; fun_prop) (by unfold f; fun_prop), he,
    ← Measure.prod_restrict, Measure.restrict_univ, radial, ← integral_div, gain,
    ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h : 0 ≤ rayleigh p.1.2 / (n + 1) :=
    div_nonneg (Real.sqrt_nonneg _) (by positivity)
  simp [chart, posn, dest, cloud, f, WithLp.prod_inner_apply, radius, real_inner_smul_right,
    posPart_def, mul_max_of_nonneg _ _ h]

lemma int_chart (x : Plane) : IntegrableOn (chart x) v.cut bose := by
  rw [← show signal x 0 = chart x from funext fun z => by simp [signal]]
  exact v.integrableOn_cut x 0

lemma transverse (x : Plane) :
    (∫ z in v.cut, chart x z ∂bose) = amountFactor v.δ * gain x := by
  have h := v.int_chart x
  rw [IntegrableOn] at h
  rw [bose, OAI.NumberTheory.RankCircuits.Momentum.ν, radialLaw_eq, blend_smul, blend_sum, Measure.restrict_smul,
    Measure.restrict_sum _ v.measurableSet_cut] at h ⊢
  rw [integrable_smul_measure (by norm_num) ENNReal.ofReal_ne_top] at h
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_sum_measure h, amountFactor, mul_assoc, ← tsum_mul_right, div_one]
  congr 1
  exact tsum_congr (v.one_tap x)

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
