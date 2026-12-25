/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Recenter

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor Real MeasureTheory
open scoped RealInnerProductSpace

variable {R : Type}
variable (v : Studio R)

open ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum

def moment := ∫ z, z⁺ ∂gaussianReal 0 1

lemma moment_nonneg : 0 ≤ moment := integral_nonneg fun _ => posPart_nonneg _

def quoteAt (x : Plane) (s : ℝ) := s * gain x

lemma projection (a : Plane) :
    Measure.map (innerSL ℝ a) (stdGaussian Plane) =
      Measure.map (‖a‖ * ·) (gaussianReal 0 1) := by
  rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  rw [mul_zero]
  congr 1
  ext; simp

lemma gain_eq (x : Plane) : gain x = ‖x‖ * moment := by
  have h := congrArg (fun μ : Measure ℝ => ∫ z, z⁺ ∂μ) (projection x)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at h
  rw [gain, moment, ← integral_const_mul]
  simpa [posPart_def, mul_max_of_nonneg _ _ (norm_nonneg x)] using h

lemma quote_home (s : ℝ) : quoteAt 0 s = 0 := by simp [quoteAt, gain_eq]

variable [Finite R] [Nonempty R]

lemma exp_R : rexp v.Rlog ≤ 1 + 4 * v.ν := by
  have h := Real.add_one_le_exp (-v.Rlog)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  have t : 2 * v.ν ≤ 1 / 2 := by linarith [v.ν_le]
  refine le_of_mul_le_mul_left ?_ (show 0 < -v.Rlog + 1 by linarith [v.R_bulk.2])
  refine h.trans ?_
  nlinarith [v.R_bulk.2, v.ν_pos]

def quoteScale : ℝ := rexp (v.Rlog + v.δ) * amountFactor v.δ

def baseMass : ℝ := rexp v.Rlog / (1 - rexp (-v.δ))

lemma baseMass_le : v.baseMass ≤ 1 + 8 * v.ν := by
  rw [baseMass, div_le_iff₀ (sub_pos.mpr v.exp_lt)]
  have m : 0 ≤ 1 + 8*v.ν := by linarith [v.ν_pos]
  nlinarith [v.exp_R, v.ν_pos, v.ν_le,
    mul_le_mul_of_nonneg_left v.exp_small m]

lemma quoteScale_bound : |v.quoteScale - √v.L| ≤ (10 + 3*tiltError)*v.D := by
  have e : |√v.δ - √v.L| ≤ v.D := by
    rw [δ, abs_of_nonneg (sub_nonneg.mpr
      (sqrt_le_sqrt (le_add_of_nonneg_right v.D_pos.le))), sub_le_iff_le_add]
    rw [sqrt_le_iff]
    constructor <;> nlinarith [sqrt_nonneg v.L, v.D_one, sq_sqrt v.L_nonneg]
  have hk : 0 ≤ tiltError := by unfold tiltError; positivity
  obtain ⟨hn, lo, hi⟩ := factor_bounds v.δ_one
  have hp : 1 ≤ rexp v.Rlog := one_le_exp_iff.mpr v.R_bulk.1
  have h₁ : √v.δ - tiltError ≤ v.quoteScale := by
    rw [quoteScale, exp_add, mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (exp_pos _).le hn) hp)
    have t := mul_le_mul_of_nonneg_left lo (exp_pos v.δ).le
    rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one] at t
    exact t
  have h₂ : v.quoteScale ≤ (√v.δ + tiltError) * (1 + 8*v.ν) := by
    refine (mul_le_mul_of_nonneg_left hi (exp_pos (v.Rlog+v.δ)).le).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left v.baseMass_le (by positivity)))
    rw [baseMass, exp_add]
    have he : rexp v.δ * rexp (-v.δ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination ((√v.δ + tiltError) * rexp v.Rlog / (1-rexp (-v.δ))) * he
  have h₃ := (mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr v.δ_one)) v.ν_pos.le).trans v.δν
  rw [abs_le]
  constructor <;> linarith [abs_le.mp e, mul_le_mul_of_nonneg_left v.ν_le hk,
    le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 9 + 3*tiltError) v.D_one]

lemma normalized (x y : Plane) :
    v.readout x y = quoteAt x v.quoteScale - quoteAt y v.quoteScale + 2*v.B*v.baseMass := by
  have mass : bose.real v.cut = rexp (-v.δ)/(1-rexp (-v.δ)) := by
    have hc : v.cut = {z | v.δ < ⟪hub (-1),z⟫} := by ext; simp [cut,focal]
    rw [hc, Measure.real, ν_halfspace _ v.δ_pos one_pos]
    simp only [show ‖hub (-1)‖ = 1 by simp [hub], one_mul, div_one]
    exact ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (sub_pos.mpr v.exp_lt).le)
  have : IsFiniteMeasure (bose.restrict v.cut) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    by_contra! h
    rw [Measure.real, top_unique h, ENNReal.toReal_top] at mass
    exact (div_pos (exp_pos _) (sub_pos.mpr v.exp_lt)).ne mass
  rw [readout, fieldTest, quoteAt, quoteAt]
  simp only [Pi.sub_apply]
  rw [integral_sub (v.integrableOn_cut _ _) (v.integrableOn_cut _ _)]
  simp only [signal]
  rw [integral_add (v.int_chart x) (integrable_const _), integral_add (v.int_chart y) (integrable_const _),
    v.transverse, v.transverse, setIntegral_const, setIntegral_const, mass,
    quoteScale, baseMass, exp_add]
  simp only [smul_eq_mul]
  have he : rexp v.δ * rexp (-v.δ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (2*v.B*rexp v.Rlog / (1-rexp (-v.δ))) * he

omit [Finite R] [Nonempty R] in
lemma W_nonneg : 0 ≤ v.W := width_nonneg _

omit [Finite R] [Nonempty R] in
lemma norm_le {x : Plane} (hx : v.Covers x) : ‖x‖ ≤ v.W := by
  rw [v.W_eq]
  rcases hx with rfl | rfl <;> simp

lemma quote_spread {x : Plane} (hx : v.Covers x) :
    |quoteAt x v.quoteScale - quoteAt x √v.L| ≤ (10+3*tiltError) * v.b * moment := by
  rw [quoteAt, quoteAt, gain_eq, ← sub_mul, abs_mul, abs_of_nonneg
    (mul_nonneg (norm_nonneg x) moment_nonneg)]
  refine (mul_le_mul v.quoteScale_bound (mul_le_mul_of_nonneg_right (v.norm_le hx) moment_nonneg)
    (mul_nonneg (norm_nonneg x) moment_nonneg) ((abs_nonneg _).trans v.quoteScale_bound)).trans_eq ?_
  rw [b]
  ring

lemma readout_le {x y : Plane} (hx : v.Covers x) (hy : v.Covers y) :
    v.readout x y ≤ quoteAt x √v.L - quoteAt y √v.L + 2 * v.B +
      16 * v.W + 2 * (10+3*tiltError) * v.b * moment := by
  rw [normalized]
  have h := mul_le_mul_of_nonneg_left v.baseMass_le (mul_nonneg v.W_nonneg v.δ_pos.le)
  rw [B]
  linarith [abs_le.mp (v.quote_spread hx), abs_le.mp (v.quote_spread hy),
    mul_le_mul_of_nonneg_left v.δν v.W_nonneg]

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
