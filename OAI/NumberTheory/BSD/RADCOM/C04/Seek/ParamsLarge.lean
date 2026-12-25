/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ParamsBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.RankCircuits.Cash.L

/-!
# Parameter bounds for large indices

All the bounds here are finite-component inequalities. For fixed scale indices,
the hypotheses hold for all sufficiently large n.
-/

@[expose] public section
noncomputable section
open Real Filter

namespace OAI.NumberTheory.BSD.RADCOM.Find

/-- Normalize the scientific literal in the size hypotheses before comparing logarithms. -/
@[lcash_rule lhs] lemma large_literal : (1e100 : ℝ) = 10^100 := by norm_num

/-- Fixed powers dominate logarithms throughout the range of admissible indices. -/
lemma growth {x : ℝ} (h : exp 1e100 ≤ x) :
    10^100 ≤ x ∧ log x ≤ x ^ (0.001 : ℝ) := by
  have lo : (1e100 : ℝ) ≤ x := le_trans (by linarith [Real.add_one_le_exp (1e100 : ℝ)]) h
  refine ⟨by lcash only [lo], ?_⟩
  have p : 0 ≤ x := (exp_pos _).le.trans h
  have t := log_le_rpow_div p (show (0:ℝ) < 0.0005 by norm_num)
  lcash only [h, t]

/-- Reserve a polynomial margin when passing to the next exponential scale. -/
lemma power {x y : ℝ} (h : exp 1e100 ≤ x) (hy : exp x ≤ y) :
    x ^ 10000 ≤ y := by
  have p : 0 < x := (exp_pos _).trans_le h
  have a : 10000 * log x ≤ x := by lcash only [(growth h).1, (growth h).2]
  apply le_trans _ hy
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow]
  norm_num
  exact a

lemma add_le_halves {a b c : ℝ} (ha : a ≤ c / 2) (hb : b ≤ c / 2) : a + b ≤ c := by
  linarith

/-- A single tail bound suffices for the rejection and signal estimates. -/
lemma exp_decay {x y : ℝ} (h : exp 1e100 ≤ x) (a : x ^ (0.01:ℝ) ≤ y) :
    exp (-y) ≤ x ^ (-100 : ℝ) := by
  have p := (exp_pos _).trans_le h
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_rpow p]
  have b : 100 * log x ≤ x ^ (0.01:ℝ) := by lcash only [h, (growth h).2]
  linarith

structure Large (g n : ℕ) : Prop where
  huge : exp 1e100 ≤ n
  g_le : (g : ℝ) ≤ log n
  fac : ((g + 2).factorial : ℝ) ≤ log n

structure LargeJ {g : ℕ} (n : ℕ) (j : Axis g → ℕ) : Prop extends Large g n where
  scale (i : Axis g) : (j i : ℝ) ≤ log n

lemma eventually_large (g : ℕ) : ∀ᶠ n in atTop, Large g n := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1e100)),
    h.eventually (eventually_ge_atTop (g:ℝ)),
    h.eventually (eventually_ge_atTop ((g+2).factorial:ℝ))]
    with n h1 h2 h3 using ⟨h1,h2,h3⟩

variable {g n : ℕ} {j : Axis g → ℕ}

lemma eventually_largeJ (j : Axis g → ℕ) : ∀ᶠ n in atTop, LargeJ n j := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, (j i : ℝ) ≤ log n :=
    eventually_all.mpr fun _ => (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      |>.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_large g,h] with n a b using ⟨a,b⟩

namespace Large
variable (h : Large g n)
include h

lemma three : 3 ≤ n := by lcash only [h.huge]

lemma pos : 0 < n := Nat.lt_of_lt_of_le (by decide) h.three

lemma N_lo : exp n ≤ N n := by unfold N; lcash only [h.huge]

lemma N_huge : exp 1e100 ≤ N n := by lcash only [h.huge, h.N_lo]

lemma T_lo : N n ^ 100 ≤ T g n := by unfold T; lcash only [h.N_huge]

lemma T_huge : exp 1e100 ≤ T g n := by lcash only [h.N_huge, h.T_lo]

lemma log_succ {u : ℕ} (hu : (u:ℝ) ≤ log n) :
    (u:ℝ)+1 ≤ 2*(n:ℝ)^(0.001:ℝ) := by
  have a : 1 ≤ (n:ℝ)^(0.001:ℝ) := by lcash only [h.pos]
  linarith only [a, hu, (growth h.huge).2]

lemma T_hi : T g n ≤ exp ((n : ℝ) ^ (1.01 : ℝ)) := by
  unfold T N
  have a : 100 * ((g:ℝ)+1) * log 4 ≤ (n:ℝ) ^ (0.01:ℝ) := by
    have b : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left b (by positivity))
    lcash only [h.huge, h.log_succ h.g_le]
  have p := h.pos
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow, log_pow]
  push_cast
  lcash only [a, h.huge]

lemma scale_lo (u : ℕ) : (n : ℝ)^4 ≤ scaleOne n u := by
  unfold scaleOne
  lcash only [h.huge]

lemma scale_hi {u : ℕ} (hu : (u : ℝ) ≤ log n) :
    scaleOne n u ≤ N n ^ (0.00001 / ((g:ℝ)+1)) := by
  unfold scaleOne
  have p := h.pos
  have a : 4 * ((u:ℝ)+1) * log n * ((g:ℝ)+1) ≤ 0.00001 * n := by
    apply le_trans (b := 4 * (2*(n:ℝ)^(0.001:ℝ)) * (n:ℝ)^(0.001:ℝ) * (2*(n:ℝ)^(0.001:ℝ)))
    · have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast p)
      gcongr
      · exact h.log_succ hu
      · exact (growth h.huge).2
      · exact h.log_succ h.g_le
    lcash only [(growth h.huge).1]
  rw [← log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (N_pos n) _), log_pow,
    log_rpow (N_pos n)]
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact a.trans (by gcongr; exact (Real.le_log_iff_exp_le (N_pos n)).mpr h.N_lo)

lemma scale_hi' {u : ℕ} (hu : (u : ℝ) ≤ log n) :
    scaleOne n u ≤ N n ^ (0.00001 : ℝ) := by
  lcash only [h.scale_hi hu, h.N_huge]

lemma vOne_lo (i : Axis g) (u : ℕ) :
    (N n ^ 4)⁻¹ ≤ vOne n i u := by
  unfold vOne
  split <;> lcash only [h.scale_lo u, h.huge, h.N_huge]

lemma vOne_hi (i : Axis g) {u : ℕ} (hu : (u : ℝ) ≤ log n) :
    vOne n i u ≤ N n ^ (-0.999 : ℝ) := by
  unfold vOne
  split <;> lcash only [h.scale_hi' hu, h.N_huge, scaleOne_pos h.pos u]

lemma grids_hi : (grids g n : ℝ) ≤ T g n ^ 3 := by
  rw [cast_grids]
  lcash only [h.T_lo, h.N_lo, h.huge]

lemma cnt_hi (i : Axis g) : (cnt g n i : ℝ) ≤ T g n ^ 3 := by
  cases i using Fin.cases
  · rw [cast_cnt_zero]; lcash only [h.T_lo, h.N_huge]
  · rw [cast_cnt_succ]; lcash only [h.T_lo, h.N_huge]

end Large

namespace LargeJ
variable (h : LargeJ n j)
include h

lemma v_lo (i : Axis g) : (N n ^ 4)⁻¹ ≤ v n j i :=
  h.toLarge.vOne_lo i _

lemma v_hi (i : Axis g) : v n j i ≤ N n ^ (-0.999 : ℝ) :=
  h.toLarge.vOne_hi i (h.scale i)

lemma v_le_one (i : Axis g) : v n j i ≤ 1 := by
  lcash only [h.v_hi i, h.N_huge]

lemma K_lo (i : Axis g) : T g n ^ 2 ≤ K n j i := by
  unfold K
  lcash only [h.v_le_one i, v_pos h.pos j i]

lemma K_hi (i : Axis g) : K n j i ≤ T g n ^ 3 := by
  unfold K
  lcash only [h.v_lo i, h.g_le, h.T_lo, h.N_lo, h.huge]

lemma ratio_lo (i : Axis g) :
    (n : ℝ)^3 ≤ cnt g n i / K n j i := by
  cases i using Fin.cases with
  | zero =>
    rw [cast_cnt_zero, K, v_zero]
    lcash only [h.scale_lo (j 0), h.g_le, h.huge, N_pos n, T_pos g n]
  | succ i =>
    rw [cast_cnt_succ, K, v_succ]
    have small : (g : ℝ) + 3 ≤ 2 * n := by
      lcash only [h.g_le, (growth h.huge).1, (growth h.huge).2]
    lcash only [h.scale_lo (j i.succ), small, N_pos n, T_pos g n, h.pos]

lemma ratio_hi (i : Axis g) :
    cnt g n i / K n j i ≤ N n ^ (0.0001 / ((g:ℝ)+1)) := by
  cases i using Fin.cases with
  | zero =>
    rw [cast_cnt_zero, K, v_zero]
    lcash only [h.scale_hi (h.scale 0), scaleOne_pos h.pos (j 0), h.N_huge, T_pos g n]
  | succ i =>
    rw [cast_cnt_succ, K, v_succ]
    lcash only [h.scale_hi (h.scale i.succ), scaleOne_pos h.pos (j i.succ), h.N_huge, T_pos g n]

lemma ratio_prod_hi (S : Finset (Axis g)) :
    (∏ i ∈ S, cnt g n i / K n j i) ≤ N n ^ (0.0001 : ℝ) := by
  have hS := S.card_le_univ
  rw [show Fintype.card (Axis g) = g+1 from Fintype.card_fin _] at hS
  refine le_trans (Finset.prod_le_prod₀
    (fun i _ => div_nonneg (by positivity) (K_pos h.pos j i).le)
    (fun i _ => h.ratio_hi i)) ?_
  rw [Finset.prod_const]
  rw [← Real.rpow_mul_natCast (N_pos n).le]
  apply Real.rpow_le_rpow_of_exponent_le (by lcash only [h.N_huge])
  lcash only [hS]

lemma ell_bounds {W d : ℝ} (hW : W ∈ Set.Icc 1 (n:ℝ)) (hd : d ∈ Set.Icc 1 (n:ℝ)) :
    ell W d n j ∈ Set.Icc ((N n ^ 2)⁻¹) (N n ^ (-1.999 : ℝ)) := by
  unfold ell ellOne
  constructor
  · lcash only [hW.1, hW.2, hd.1, hd.2, h.scale_lo (j 0), h.huge, h.N_lo]
  · have w : √(W * d) ≤ n := by lcash only [hW.1, hW.2, hd.1, hd.2]
    lcash only [w, h.scale_hi' (h.scale 0), power h.huge h.N_lo, h.N_huge]

lemma mass_lo : T g n ^ (-0.1 : ℝ) ≤ mass n j := by
  unfold mass
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h.v_lo i)) (by positivity))
  rw [Finset.prod_const, Finset.card_univ,
    show Fintype.card (Axis g) = g+1 from Fintype.card_fin _]
  unfold T
  lcash only [h.fac, h.huge, h.N_lo, Nat.factorial_pos (g+2)]

lemma mass_hi : mass n j ≤ 1 := by
  unfold mass
  refine le_trans (div_le_div_of_nonneg_right
    (Finset.prod_le_prod₀ (fun i _ => (v_pos h.pos j i).le) (fun i _ => h.v_le_one i))
    (by positivity)) ?_
  rw [Finset.prod_const_one]
  lcash only [Nat.factorial_pos (g+2)]

lemma sd_lo : T g n ^ (-0.1 : ℝ) ≤ sd n j := by
  unfold sd
  lcash only [h.mass_lo, h.g_le, h.huge, h.N_lo, h.T_lo]

lemma sd_hi : sd n j ≤ 1 := by
  unfold sd
  lcash only [h.mass_hi]

lemma lam_lo : T g n ^ (0.9 : ℝ) ≤ lam n j := by
  unfold lam
  lcash only [h.mass_lo, h.sd_hi, sd_pos h.pos j, T_pos g n]

end LargeJ
end OAI.NumberTheory.BSD.RADCOM.Find
