/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Active
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

namespace Folding
open Tape Filter Topology Set MeasureTheory
open scoped Classical

variable (p : Nat.Primes) (I : Band)
local notation "Q" => (p.val : ℝ)

/--
Transfer a function on the target interval `[I.nuHi⁻¹, I.nuLo⁻¹)` to the shell `[1, p)`
using the active shift, with scaling appropriate to dx/x².
-/
def density (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ j, Active p I x j then
    Q ^ (-h.choose) * f (Q ^ h.choose * x)
  else
    0

variable {p I} {x : ℝ} {j : ℤ}

lemma active (f : ℝ → ℝ) (hx : 0 < x) (h : Active p I x j) :
    density p I f x = Q^(-j) * f (Q^j*x) := by
  have e : ∃ j, Active p I x j := ⟨_,h⟩
  rw [density, dite_eq_left e, e.choose_spec.eq hx h]

lemma inactive (f : ℝ → ℝ) (h : ¬ ∃ j, Active p I x j) :
    density p I f x = 0 := by rw [density, dite_eq_right h]

/-- Multiplying the point by `p` lowers the active shift by one. -/
lemma active_mul : Active p I (Q * x) (j - 1) ↔ Active p I x j := by
  rw [Active, Active, ← mul_assoc, ← zpow_add_one₀ (prime_pos p).ne', sub_add_cancel]

lemma density_mul (f : ℝ → ℝ) (hx : 0 < x) :
    density p I f (Q * x) = Q * density p I f x := by
  by_cases h : ∃ j, Active p I x j
  · obtain ⟨j, hj⟩ := h
    have hQ := (prime_pos p).ne'
    rw [active f (mul_pos (prime_pos p) hx) (active_mul.mpr hj), active f hx hj,
      ← mul_assoc (Q ^ (j - 1)), ← zpow_add_one₀ hQ, sub_add_cancel, neg_sub,
      sub_eq_add_neg, zpow_add₀ hQ, zpow_one, mul_assoc]
  · rw [inactive f h, mul_zero]
    refine inactive f fun ⟨j, hj⟩ => h ⟨j + 1, active_mul.mp ?_⟩
    rwa [add_sub_cancel_right]

variable (p I)

/-- In the coordinate `u = log x` the density becomes periodic. -/
lemma periodic_density (f : ℝ → ℝ) :
    Function.Periodic (fun u => density p I f (Real.exp u) * Real.exp (-u)) (lg p) := by
  intro u
  have he : Real.exp (lg p) = Q := Real.exp_log (prime_pos p)
  dsimp only
  rw [add_comm u, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg (lg p), he,
    density_mul f (Real.exp_pos u), mul_mul_mul_comm, mul_inv_cancel₀ (prime_pos p).ne',
    one_mul]

/-- On the period starting at `-I.hi` only the shift zero can be active, and it is active
exactly on the initial segment ending at `-I.lo`. -/
lemma density_exp (f : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ico (-I.hi) (-I.hi + lg p)) :
    density p I f (Real.exp u) = if u < -I.lo then f (Real.exp u) else 0 := by
  split_ifs with h
  · have h₀ : Active p I (Real.exp u) 0 := by
      rw [active_iff_log (Real.exp_pos u), Real.log_exp, Int.cast_zero, zero_mul, sub_zero]
      exact ⟨lt_neg.mpr h, neg_le.mp hu.1⟩
    rw [active f (Real.exp_pos u) h₀, neg_zero, zpow_zero, one_mul, one_mul]
  · refine inactive f fun ⟨j, hj⟩ => ?_
    rw [active_iff_log (Real.exp_pos u), Real.log_exp] at hj
    have hl := lg_pos p
    rcases le_or_gt 0 j with hj₀ | hj₀
    · have : 0 ≤ (j : ℝ) * lg p := mul_nonneg (by exact_mod_cast hj₀) hl.le
      linarith [hj.1]
    · have hj₁ : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj₀
      have := mul_le_mul_of_nonneg_right hj₁ hl.le
      linarith [hj.2, hu.2]

lemma image_exp_period : Real.exp '' Ico 0 (lg p) = Ico 1 Q := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.one_le_exp hu.1, (Real.lt_log_iff_exp_lt (prime_pos p)).mp hu.2⟩
  · intro hx
    have hx₀ : 0 < x := one_pos.trans_le hx.1
    exact ⟨Real.log x, ⟨Real.log_nonneg hx.1, Real.log_lt_log hx₀ hx.2⟩, Real.exp_log hx₀⟩

/-- The shell integral is the integral over the band in the coordinate `u = log x`.
Both are integrals of one periodic function over a full period. -/
lemma integral_density (f : ℝ → ℝ) :
    (∫ x in Ico 1 Q, density p I f x / x^2) =
      ∫ u in (-I.hi)..(-I.lo), f (Real.exp u) * Real.exp (-u) := by
  let P := fun u => density p I f (Real.exp u) * Real.exp (-u)
  have hl := (lg_pos p).le
  have hband : -I.lo ≤ -I.hi + lg p := by
    have : I.hi - I.lo < lg p := ell_lt_lg I p
    linarith
  calc
    _ = ∫ u in Ico 0 (lg p), P u := by
      rw [← image_exp_period, integral_image_eq_integral_abs_deriv_smul measurableSet_Ico
        (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [P]
      rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, Real.exp_neg]
      field_simp
    _ = ∫ u in 0..(0 + lg p), P u := by
      rw [zero_add, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hl]
    _ = ∫ u in (-I.hi)..(-I.hi + lg p), P u :=
      (periodic_density p I f).intervalIntegral_add_eq 0 (-I.hi)
    _ = ∫ u in Ico (-I.hi) (-I.hi + lg p), P u := by
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hl),
        integral_Ico_eq_integral_Ioc]
    _ = ∫ u in Ico (-I.hi) (-I.lo), P u := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
        (Ico_subset_Ico_right hband) fun u hu => ?_
      dsimp only [P]
      rw [density_exp p I f hu.1, ite_eq_right fun h => hu.2 ⟨hu.1.1, h⟩, zero_mul]
    _ = ∫ u in Ico (-I.hi) (-I.lo), f (Real.exp u) * Real.exp (-u) := by
      refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
      dsimp only [P]
      rw [density_exp p I f (Ico_subset_Ico_right hband hu), ite_eq_left hu.2]
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc,
        intervalIntegral.integral_of_le (neg_le_neg I.lo_lt_hi.le)]

lemma tendsto_density {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => Mesh.avg (fun m : Mesh p i => density p I f m.r))
      atTop (𝓝 (∫ u in (-I.hi)..(-I.lo), f (Real.exp u) * Real.exp (-u))) := by
  have hc := isCompact_Icc (a := I.nuHi⁻¹) (b := I.nuLo⁻¹)
  rw [← integral_density p I f]
  apply Mesh.tendsto_avg
  · obtain ⟨B,hB⟩ := (hc.image hf.norm).bddAbove
    refine ⟨max 0 (Q * I.nuHi * B), Eventually.of_forall fun i m => ?_⟩
    by_cases hm : ∃ j, Active p I m.r j
    · obtain ⟨j,hj⟩ := hm
      have ht := (active_iff m.r_pos).mp hj
      have hp := zpow_pos (prime_pos p) j
      rw [active f m.r_pos hj, zpow_neg, norm_mul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
      refine le_max_of_le_right (mul_le_mul ?_ (hB (mem_image_of_mem _
        (Ico_subset_Icc_self ht))) (norm_nonneg _) (mul_pos (prime_pos p) I.nuHi_pos).le)
      have hl := ht.1.trans (mul_le_mul_of_nonneg_left m.r_lt.le hp.le)
      rw [inv_le_comm₀ hp (mul_pos (prime_pos p) I.nuHi_pos), mul_inv_rev,
        ← div_eq_mul_inv, div_le_iff₀ (prime_pos p)]
      exact hl
    · rw [inactive f hm, norm_zero]
      exact le_max_left _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ico, ae_active_snap p I] with x hx hx'
    by_cases h : ∃ j, Active p I x j
    · obtain ⟨j,hj⟩ := h
      let g := fun y => Q^(-j) * f (Q^j*y)
      have hg : Continuous g := by unfold g; fun_prop
      rw [active f (one_pos.trans_le hx.1) hj]
      apply (hg.continuousAt.tendsto.comp (Mesh.tendsto_snap hx)).congr'
      filter_upwards [hx'] with i hi
      exact (active f (Mesh.r_pos _) ((hi j).mpr hj)).symm
    · rw [inactive f h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hx'] with i hi
      exact (inactive f (by simpa only [hi] using h)).symm

lemma active_id {x : ℝ} {j : ℤ} (hx : 0 < x) (h : Active p I x j) :
    density p I id x = x := by
  rw [active _ hx h, id_eq, zpow_neg, inv_mul_cancel_left₀ (zpow_pos (prime_pos p) j).ne']

lemma tendsto_id :
    Tendsto (fun i => Mesh.avg (fun m : Mesh p i => density p I id m.r))
      limFilter (𝓝 I.ell) := by
  have h : (∫ u in (-I.hi)..(-I.lo), id (Real.exp u) * Real.exp (-u)) = I.ell := by
    simp only [id_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, neg_sub_neg]
    rfl
  rw [← h]
  exact (tendsto_density p I continuous_id).mono_left limFilter_le

lemma tendsto_one :
    Tendsto (fun i => Mesh.avg (fun m : Mesh p i => density p I (fun _ => 1) m.r))
      limFilter (𝓝 I.dNu) := by
  have h : (∫ u in (-I.hi)..(-I.lo), 1 * Real.exp (-u)) = I.dNu := by
    simp only [one_mul, intervalIntegral.integral_comp_neg (fun u => Real.exp u), neg_neg,
      integral_exp]
    rfl
  rw [← h]
  exact (tendsto_density p I continuous_const).mono_left limFilter_le

end Folding
end OAI.NumberTheory.BSD.RADCOM.Witt
