/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Target

/-! # Parameter bounds for a play -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open Real

variable {E : Curve} {g : ℕ}

namespace Stage.Basic
variable {s : Stage E g} (h : s.Basic)
include h

lemma dBox : s.deg ∈ Set.Icc 1 (s.n : ℝ) :=
  ⟨s.color.one_le_degree, h.deg_le⟩

set_option linter.unusedSectionVars false in -- field notation
lemma dp : 0 < s.deg := s.color.degree_pos

lemma Wp : 0 < s.W := zero_lt_one.trans_le h.Wbox.1

lemma Rp : 0 < s.R := zero_lt_one.trans_le h.Rbox.1

lemma WBox : s.W ∈ Set.Icc 1 (s.n : ℝ) := by
  exact ⟨h.Wbox.1, by lcash only [h.Wbox.2, h.pos]⟩

lemma np : 0 < (s.n : ℝ) := by exact_mod_cast h.pos

lemma np' : 1 ≤ (s.n : ℝ) := by exact_mod_cast h.pos

lemma k_hi : (s.k : ℝ) ≤ (s.n : ℝ)^2 := by
  unfold Stage.k torStage
  push_cast
  have a : 200 * ((g:ℝ)+1) + 1 ≤ s.n := by
    have b : 201 * (2 * (s.n:ℝ)^(0.001:ℝ)) ≤ s.n := by lcash only [(growth h.huge).1]
    linarith only [b,h.log_succ h.g_le, Nat.cast_nonneg (α := ℝ) g]
  lcash only [a]

set_option linter.unusedSectionVars false in -- field notation
lemma Np : 0 < N s.n := N_pos _

set_option linter.unusedSectionVars false in -- field notation
lemma Tp : 0 < T g s.n := T_pos _ _

end Stage.Basic

namespace Play.Ready
variable {s : Play E g} (h : s.Ready)
include h

lemma n_pow : (s.n:ℝ) ^ 10000 ≤ N s.n := power h.huge h.N_lo

lemma gaussian_margin : T g s.n ^ 100 ≤ exp ((s.n:ℝ)^2 / 4) := by
  have a := h.T_hi
  apply le_trans (pow_le_pow_left₀ h.Tp.le a 100)
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp, log_exp]
  push_cast
  lcash only [h.huge]

lemma window_exp {z : ℝ} (hz : Window s.n z) :
    exp (-z) ∈ Set.Icc (N s.n ^ (-0.001:ℝ)) (N s.n ^ (0.001:ℝ)) := by
  have a := (Real.le_log_iff_exp_le h.Np).mpr h.N_lo
  constructor
  · rw [← log_le_log_iff (rpow_pos_of_pos h.Np _) (exp_pos _), log_rpow h.Np, log_exp]
    linarith only [a,(abs_le.mp hz).2]
  · rw [← log_le_log_iff (exp_pos _) (rpow_pos_of_pos h.Np _), log_rpow h.Np, log_exp]
    linarith only [a,(abs_le.mp hz).1]

lemma rad : s.radius ∈ Set.Icc ((N s.n ^ 2)⁻¹) (N s.n ^ (-1.999 : ℝ)) :=
  h.ell_bounds h.WBox h.dBox

lemma radp : 0 < s.radius := ell_pos h.pos _ h.Wp h.dp

lemma vp (i : Axis g) : 0 < v s.n s.j i := v_pos h.pos _ i

lemma mp : 0 < s.m := mass_pos h.pos _

lemma σp : 0 < s.σ := sd_pos h.pos _

lemma Λp : 0 < s.Λ := lam_pos h.pos _

lemma Λ_hi : s.Λ ≤ T g s.n ^ 2 := by
  rw [Play.Λ, lam_eq h.pos]
  lcash only [h.sd_hi, h.T_lo, h.N_lo, h.g_le, h.huge]

lemma qp : 0 < s.q := div_pos (OAI.NumberTheory.HeckeWeil.M.Gauss.dens_pos _) h.Tp

lemma q_hi : s.q ≤ (T g s.n ^ 20)⁻¹ := by
  rw [Play.q, q0, OAI.NumberTheory.HeckeWeil.M.Gauss.dens_eq]
  have a : exp (-T g s.n ^ 2 / 2) ≤ (T g s.n ^ 20)⁻¹ := by
    rw [← log_le_log_iff (exp_pos _) (by have := h.Tp; positivity), log_exp, log_inv, log_pow]
    norm_num
    lcash only [(growth h.T_huge).1, (growth h.T_huge).2]
  lcash only [a, Real.two_le_pi, h.T_huge]

lemma Kp (i : Axis g) : 0 < K s.n s.j i := K_pos h.pos _ _

lemma v_succ_lo (i : Fin g) : (N s.n)⁻¹ ≤ v s.n s.j i.succ := by
  rw [v_succ]
  lcash only [h.Np, h.np', h.scale_lo (s.j i.succ)]

end Play.Ready
end OAI.NumberTheory.BSD.RADCOM.Find
