/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Laplace
public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries
public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window MeasureTheory Set Filter
open scoped Topology

def test (f : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-s * x) * f x

def xlap (f : ℝ → ℝ) (s : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), test f s x

lemma xlap_real (f : ℝ → ℝ) (s : ℝ) : xlap f s = lap f s := by
  unfold xlap test lap
  rw [← integral_complex_ofReal]
  simp

lemma test_cont {f : ℝ → ℝ} (hf : Continuous f) (s : ℂ) : Continuous (test f s) := by
  unfold test; fun_prop

lemma test_norm (f : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    ‖test f s x‖ = Real.exp (-s.re*x) * |f x| := by simp [test, Complex.norm_exp]

variable {f : ℝ → ℝ} {s : ℂ}

lemma test_integrable (hf : Continuous f) (hg : boundedKernel f) (hs : 0 < s.re) :
    IntegrableOn (test f s) (Ioi (0 : ℝ)) := by
  obtain ⟨C,_,hC⟩ := hg
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const C).mono'
    (test_cont hf s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [test_norm]
  exact mul_le_mul_of_nonneg_left (hC x (le_of_lt hx)) (Real.exp_pos _).le

open OAI.NumberTheory.BSD.RADCOM.C09.Energy (Lap) in
lemma xlap_diff (hf : Continuous f) (hg : boundedKernel f) (hs : 0 < s.re) :
    DifferentiableAt ℂ (xlap f) s := by
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  obtain ⟨C,hC,h⟩ := hg
  let g := fun x => -x * f x
  have hc : Continuous g := continuous_id.neg.mul hf
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := test f) ((DirSeries.half_open a).mem_nhds ha')
    (.of_forall fun _ => (test_cont hf _).aestronglyMeasurable)
    (test_integrable hf ⟨C,hC,h⟩ hs) (F' := test g) (test_cont hc _).aestronglyMeasurable ?_
    ((Lap.linear ha).int.mul_const C) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx' : 0 ≤ x := le_of_lt hx
    rw [test_norm, show g x = -x * f x from rfl, abs_mul, abs_neg, abs_of_nonneg hx',
      ← mul_assoc, mul_comm (Real.exp _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hz)) hx')) hx') (h _ hx')
        (abs_nonneg _) (by positivity)
  · refine .of_forall fun x z _ => ?_
    unfold test
    refine (((hasDerivAt_id' z).neg.mul_const _).cexp.mul_const _).congr_deriv ?_
    simp [g]; ring

open OAI.NumberTheory.BSD.RADCOM.C09.Energy (Lap)

/-- The transform of a translated function picks up one exponential.
The vanishing interval ensures that the lower endpoint contributes nothing. -/
private lemma translate {s v : ℝ} (h : Lap s f v) (hz : ∀ x ≤ width, f x = 0)
    {d : ℝ} (hd : d ≤ width) :
    Lap s (fun x => f (x + d)) (Real.exp (s * d) * v) := by
  let g := fun x => f x * Real.exp (-s * x)
  have eg : (Ioi (0 : ℝ)).indicator g = g := by
    ext x
    by_cases hx : 0 < x
    · exact indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx) _
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    simp only [g, hz x (by linarith [width_pos]), zero_mul]
  have ei : Integrable g := by
    rw [← eg, integrable_indicator_iff measurableSet_Ioi]
    exact h.int
  have shift : (Ioi (0 : ℝ)).indicator (fun x => f (x + d) * Real.exp (-s * x)) =
      fun x => Real.exp (s * d) * g (x + d) := by
    ext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      dsimp only [g]
      rw [mul_left_comm, ← Real.exp_add, show s * d + -s * (x + d) = -s * x by ring]
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    simp only [g, hz (x + d) (by linarith), zero_mul, mul_zero]
  refine ⟨h.continuous.comp (continuous_id.add_const _), ?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Ioi, shift]
    exact (ei.comp_add_right d).const_mul _
  rw [← integral_indicator measurableSet_Ioi, shift, integral_const_mul,
    integral_add_right_eq_self, mul_div_assoc, ← h.eq, ← integral_indicator measurableSet_Ioi]
  change _ = Real.exp (s * d) * ∫ x, (Ioi (0 : ℝ)).indicator g x
  rw [eg]

/-- The centered second difference at one window width. -/
def second (f : ℝ → ℝ) (x : ℝ) := f (x + width) + f (x - width) - 2 * f x

def multiplier (s : ℂ) := Complex.exp (s * width) + Complex.exp (-(s * width)) - 2

/-- Multiplying the symbol by the exponential gives the square of its
difference from one. In the right half-plane the exponential has norm greater than one. -/
lemma multiplier_ne (hs : 0 < s.re) : multiplier s ≠ 0 := by
  let z := Complex.exp (s * width)
  have hne : z ≠ 1 := by
    intro e
    have h := congrArg norm e
    simp only [z, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, norm_one, Real.exp_eq_one_iff] at h
    exact (mul_pos hs width_pos).ne' h
  have h : z * Complex.exp (-(s * width)) = 1 := by
    unfold z
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  intro e
  apply pow_ne_zero 2 (sub_ne_zero.mpr hne)
  change z + _ - 2 = 0 at e
  linear_combination z * e - h

/-- Compute the Laplace transform of the whole second difference at a
positive real argument by shifting the already integrated ramp. -/
lemma xlap_second {a v : ℝ} (h : Lap a f v) (hz : ∀ x ≤ width, f x = 0) (ha : 0 < a) :
    xlap (second f) a * (a : ℂ) ^ 2 = multiplier a * (v : ℂ) := by
  have k := ((translate h hz le_rfl).add
    (translate h hz (neg_le_self width_pos.le))).sub (h.const_mul 2)
  have he : lap (second f) a =
      (Real.exp (a * width) * v + Real.exp (a * -width) * v - 2 * v) / a ^ 2 := by
    simpa only [lap, second, sub_eq_add_neg, mul_comm (Real.exp _)] using k.eq
  rw [xlap_real, he]
  unfold multiplier
  push_cast
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha.ne')), mul_neg]
  ring

end OAI.NumberTheory.RankCircuits.HW
