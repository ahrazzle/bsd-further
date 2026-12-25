/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Momentum.Absolute
public import OAI.NumberTheory.RankCircuits.Momentum.Tails
public import OAI.NumberTheory.HeckeWeil.T.Generator
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open OAI.NumberTheory.RankCircuits.Momentum T OAI.NumberTheory.Transcendence.Tensor
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal RealInnerProductSpace

abbrev bose := ν Site 1

lemma bose_hinge (u : Site) {a : ℝ} (ha : 0 < a) :
    (∫ x, (⟪u, x⟫ - a)⁺ ∂bose) = ‖u‖ * -log (1 - exp (-(a / ‖u‖))) := by
  simpa only [one_mul, max_comm (0 : ℝ), posPart_def] using integral_hinge_ν u ha one_pos

lemma integrable_hinge (u : Site) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => (⟪u, x⟫ - a)⁺) bose := by
  simpa only [max_comm (0 : ℝ), posPart_def] using integrable_hinge_ν u ha one_pos

lemma volume_site :
    (volume : Measure Site) =
      Measure.map (fun z : ℝ × Plane => WithLp.toLp 2 z) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_toLp _ _).map_eq.symm

abbrev joint := (stdGaussian ℝ).prod intervalLaw

def event (d : ℝ) : Set (ℝ × ℝ) := {p | d < rayleigh p.2 * (-p.1)}

lemma event_meas (d) : MeasurableSet (event d) := measurableSet_lt measurable_const (by fun_prop)

variable {d a : ℝ}

lemma event_mass (hd : 0 < d) :
    joint (event d) = ENNReal.ofReal (1/2 * exp (-d)) := by
  have e := rayleigh_laplace (-1 : ℝ) 1
  simp at e
  have hp := laplace_tail (a := d) (b := 1) hd one_pos
  rw [div_one] at hp
  rw [← hp]
  rw [← e, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  simp [joint,event, mul_neg]
  rfl

/-- A power substitution rescales the Rayleigh radius. -/
lemma turn (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    (∫⁻ u, g u ∂intervalLaw) =
      ∫⁻ u, ENNReal.ofReal (a * u^(a-1)) * g (u^a) ∂intervalLaw := by
  have der : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun x : ℝ => x^a)
      (a * u^(a-1)) (Ioo 0 1) u :=
    fun _ hu => (Real.hasDerivAt_rpow_const (.inl hu.1.ne')).hasDerivWithinAt
  have image : (fun u : ℝ => u^a) '' Ioo 0 1 = Ioo 0 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 ha⟩
    · intro u hu
      exact ⟨u^a⁻¹, ⟨Real.rpow_pos_of_pos hu.1 _,
        Real.rpow_lt_one hu.1.le hu.2 (by positivity)⟩, by
        dsimp
        rw [← Real.rpow_mul hu.1.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]⟩
  have t := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo der
    (fun _ hu _ hv e => (Real.rpow_left_inj hu.1.le hv.1.le ha.ne').mp e) g
  rw [image] at t
  rw [intervalLaw_eq, t]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [abs_of_pos (mul_pos ha (Real.rpow_pos_of_pos hu.1 _))]

/-- Tilt the Rayleigh law and apply the known Laplace halfspace mass. -/
lemma tilt (hd : 0 < d) (ha : 0 < a) :
    (∫⁻ p in event d, ENNReal.ofReal (a * p.2^(a-1)) ∂joint) =
      ENNReal.ofReal (1/2 * exp (-(√a * d))) := by
  rw [← event_mass (mul_pos (Real.sqrt_pos.mpr ha) hd),
    ← lintegral_indicator_one (event_meas _), ← lintegral_indicator (event_meas d),
    joint, lintegral_prod _ (Measurable.aemeasurable (Measurable.indicator
      (by fun_prop) (event_meas _))), lintegral_prod _ (Measurable.aemeasurable
        (Measurable.indicator (by fun_prop) (event_meas _)))]
  refine lintegral_congr fun g => ?_
  conv_rhs => rw [turn ha]
  refine lintegral_congr_ae ?_
  filter_upwards [intervalLaw_ae] with u hu
  have e : rayleigh (u^a) = √a * rayleigh u := by
    rw [rayleigh, rayleigh, Real.log_rpow hu.1,
      show -2 * (a * log u) = a * (-2 * log u) from by ring, Real.sqrt_mul ha.le]
  simp [Set.indicator, event, e, -mul_neg, mul_assoc, mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr ha)]
  split <;> simp_all

lemma deviation_side (hd : 0 < d) {b : ℝ} (hb : 1/2 ≤ b)
    (s : ℝ) (hs : 2 * (b-1) * √d = s) (s2 : s^2 = 1) :
    (∫⁻ p in event d, ENNReal.ofReal (s * (√d - rayleigh p.2)) ∂joint) ≤
      ENNReal.ofReal (8 * exp (1/8) * exp (-d)) := by
  have hsq : 1/4 ≤ b^2 := by nlinarith
  have pos : 0 < b := by linarith
  have e : (b^2-1)*d/2 - b*d = 1/8 + -d := by
    rw [← hs, mul_pow, Real.sq_sqrt hd.le] at s2
    linarith
  calc
    _ ≤ ENNReal.ofReal (16 * exp ((b^2-1)*d/2)) *
        ∫⁻ p in event d, ENNReal.ofReal (b^2 * p.2^(b^2-1)) ∂joint := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono_ae ?_
      have hu : ∀ᵐ p ∂joint, p.2 ∈ Ioo 0 1 :=
        (Measure.quasiMeasurePreserving_snd.ae intervalLaw_ae)
      filter_upwards [ae_restrict_of_ae hu] with p hp
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      let q := s * (√d - rayleigh p.2)
      rw [Real.rpow_def_of_pos hp.1, show ∀ x y : ℝ, 16*x*(b^2*y) = (16*b^2)*(x*y)
        from fun _ _ => by ring, ← Real.exp_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 4 ≤ 16 * b^2 by linarith)
        (exp_pos _).le)
      by_cases h : q ≤ 0
      · exact h.trans (by positivity)
      have hq : 0 < q := not_le.mp h
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num : (0:ℝ) ≤ 4))
      have hy : rayleigh p.2 ^ 2 = -2 * log p.2 := Real.sq_sqrt
        (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (log_neg hp.1 hp.2).le)
      have hx : 4*((b^2-1)*d/2 + log p.2 * (b^2-1)) * √d =
          q * (b+1) * (√d + rayleigh p.2) := by
        dsimp [q]
        rw [← hs]
        linear_combination 2*(b^2 - 1)*√d * hy - 2*(b^2 - 1)*√d * Real.sq_sqrt hd.le
      change q ≤ _
      apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hd)
      have h0 : 0 ≤ rayleigh p.2 := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left (show √d ≤ (b+1)*(√d+rayleigh p.2) by
        nlinarith [sqrt_nonneg d]) hq.le
      linarith [sqrt_nonneg d]
    _ = _ := by
      rw [tilt hd (by positivity), ← ENNReal.ofReal_mul (by positivity), sqrt_sq pos.le,
        show ∀ x y : ℝ, 16*x*(1/2*y) = 8*(x*y) from fun _ _ => by ring,
        ← Real.exp_add, ← sub_eq_add_neg, e, Real.exp_add, mul_assoc]

/-- The two choices of tilt control the two tails about the square root. -/
lemma deviation (hd : 1 ≤ d) :
    (∫⁻ p in event d, ENNReal.ofReal |√d - rayleigh p.2| ∂joint) ≤
      ENNReal.ofReal (16 * exp (1/8) * exp (-d)) := by
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hw : 1 ≤ √d := Real.one_le_sqrt.mpr hd
  let z := (2 * √d)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1/2 := by unfold z; rw [← one_div]; gcongr; linarith
  have t := deviation_side hp (b := 1 + z) (by linarith) 1
    (by dsimp [z]; field_simp; ring) (by norm_num)
  have u := deviation_side hp (b := 1 - z) (by linarith) (-1)
    (by dsimp [z]; field_simp; ring) (by norm_num)
  have e := add_le_add t u
  rw [← lintegral_add_left (by fun_prop), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← add_mul, ← add_mul, show (8:ℝ)+8=16 by norm_num] at e
  refine le_trans (lintegral_mono fun p => ?_) e
  dsimp
  rcases le_total 0 (√d - rayleigh p.2) with h | h
  · rw [one_mul, abs_of_nonneg h]; exact le_add_right le_rfl
  · rw [neg_one_mul, abs_of_nonpos h]; exact le_add_left le_rfl

def radial (d : ℝ) := ∫ p in event d, rayleigh p.2 ∂joint

def tiltError := 32 * exp (1 / 8)

lemma estimate (hd : 1 ≤ d) :
    |radial d - √d * (1/2 * exp (-d))| ≤ tiltError * (1/2 * exp (-d)) := by
  have hp : 0 < d := zero_lt_one.trans_le hd
  let μ := joint.restrict (event d)
  have h := deviation hd
  have hi : Integrable (fun p : ℝ × ℝ => √d - rayleigh p.2) μ := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using h.trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := ⟨by rw [show μ Set.univ = _ from Measure.restrict_apply_univ _, event_mass hp]; exact ENNReal.ofReal_lt_top⟩
  have b := norm_integral_le_integral_norm (μ := μ) (f := fun p : ℝ × ℝ => √d - rayleigh p.2)
  have e := (integrable_const (μ := μ) (√d)).sub hi
  change Integrable (fun p : ℝ × ℝ => √d - (√d - rayleigh p.2)) μ at e
  simp only [sub_sub_cancel] at e
  rw [integral_sub (integrable_const _) e,integral_const, Measure.real, smul_eq_mul,
    Real.norm_eq_abs, abs_sub_comm] at b
  have hm : μ Set.univ = ENNReal.ofReal (1/2 * exp (-d)) := by simp [μ,event_mass hp]
  rw [hm, ENNReal.toReal_ofReal (by positivity), mul_comm] at b
  refine b.trans ?_
  simp_rw [← Real.norm_eq_abs] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi.norm (.of_forall fun _ => norm_nonneg _)] at h
  rw [tiltError, show ∀ x y : ℝ, 32*x*(1/2*y) = 16*x*y from fun _ _ => by ring]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Sum the conditional first moments over all Bose occupancies. -/
def amountFactor (d : ℝ) := 2 * ∑' n : ℕ, radial ((n+1) * d) / (n+1)

lemma factor_bounds (hd : 1 ≤ d) :
    0 ≤ amountFactor d ∧ (√d-tiltError) * exp (-d) ≤ amountFactor d ∧
    amountFactor d ≤ (√d+tiltError) * (exp (-d)/(1-exp (-d))) := by
  let a (n : ℕ) := radial ((n+1) * d) / (n+1)
  have h (n) : 0 ≤ a n := div_nonneg (integral_nonneg fun _ => Real.sqrt_nonneg _) (by positivity)
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hk : 0 ≤ tiltError := by unfold tiltError; positivity
  have t := ((hasSum_geometric_of_lt_one (exp_pos (-d)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hp))).mul_right (exp (-d))).mul_left ((√d+tiltError)/2)
  simp_rw [← pow_succ] at t
  have b (n : ℕ) : a n ≤ (√d+tiltError)/2 * exp (-d)^(n+1) := by
    have m : (1:ℝ) ≤ n+1 := by simp
    have h' := (abs_le.mp (estimate (hd.trans (le_mul_of_one_le_left hp.le m)))).2
    have s : √((n+1) * d) ≤ (n+1) * √d := by
      rw [sqrt_mul (by positivity)]; gcongr; exact Real.sqrt_le_self_iff.mpr (Or.inr m)
    rw [← Real.exp_nat_mul, div_le_iff₀ (by positivity : (0:ℝ) < n+1)]
    push_cast
    rw [mul_neg]
    have b' := mul_le_mul_of_nonneg_right (add_le_add s (le_mul_of_one_le_left hk m))
      (exp_pos (-((n+1)*d))).le
    linarith
  have ha : Summable a := Summable.of_nonneg_of_le h b t.summable
  change 0 ≤ 2 * ∑' n, a n ∧ _ ≤ 2 * ∑' n, a n ∧ 2 * ∑' n, a n ≤ _
  refine ⟨mul_nonneg (by norm_num) (tsum_nonneg h), ?_, ?_⟩
  · have le := ha.le_tsum 0 (fun i _ => h i)
    simp [a] at le
    unfold a
    linarith [(abs_le.mp (estimate hd)).1]
  · refine (mul_le_mul_of_nonneg_left (ha.tsum_le_tsum b t.summable)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [t.tsum_eq]
    ring

end OAI.NumberTheory.HeckeWeil.Prism
