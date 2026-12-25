/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Filter

/-- We let `t` get arbitrarily large. The explicit lower bound lets one extra
power of `P` absorb numerical constants (see `Param.mul_P_pow_le`). -/
structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t

def large : Filter Param := comap Param.t atTop

namespace Param

def C : ℕ := 20000000
def B : ℕ := 200000000

/-- To keep huge natural number powers opaque. -/
opaque pow2Aux (n : ℕ) : { x : ℕ // x = 2 ^ n } := ⟨_, rfl⟩

def r (u : Param) : ℕ := pow2Aux u.t

theorem r_eq (u : Param) : u.r = 2 ^ u.t := (pow2Aux _).2

def X (u : Param) : ℝ := u.r

def P (u : Param) : ℝ := u.X ^ 100

def h (u : Param) : ℝ := Real.log u.X

def L (u : Param) : ℝ := u.h * 100

variable (u : Param)

theorem r_pos : 0 < u.r := by rw [r_eq]; exact Nat.two_pow_pos _

instance : NeZero u.r := ⟨u.r_pos.ne'⟩

def D (u : Param) : ℕ := pow2Aux ((100 * B) * u.t)

theorem D_dyadic : u.D = 2 ^ ((100 * B) * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `D_dyadic` or `D_real`
to avoid unification hazards. -/
theorem D_eq : u.D = u.r ^ (100 * B) := by
  rw [r_eq, ← pow_mul, D_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem D_real : (u.D : ℝ) = u.X ^ ((100 * B) : ℕ) := by
  rw [D_eq, Nat.cast_pow]
  rfl

theorem D_pos : 0 < u.D := by rw [D_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.D := ⟨u.D_pos.ne'⟩

def d (u : Param) : ℕ := pow2Aux (10000 * u.t)

theorem d_dyadic : u.d = 2 ^ (10000 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `d_dyadic` or `d_real`
to avoid unification hazards. -/
theorem d_eq : u.d = u.r ^ 10000 := by
  rw [r_eq, ← pow_mul, d_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem d_real : (u.d : ℝ) = u.X ^ (10000 : ℕ) := by
  rw [d_eq, Nat.cast_pow]
  rfl

theorem d_pos : 0 < u.d := by rw [d_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.d := ⟨u.d_pos.ne'⟩

def W (u : Param) : ℕ := pow2Aux (6000100 * u.t)

theorem W_dyadic : u.W = 2 ^ (6000100 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `W_dyadic` or `W_real`
to avoid unification hazards. -/
theorem W_eq : u.W = u.r ^ 6000100 := by
  rw [r_eq, ← pow_mul, W_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem W_real : (u.W : ℝ) = u.X ^ (6000100 : ℕ) := by
  rw [W_eq, Nat.cast_pow]
  rfl

theorem W_pos : 0 < u.W := by rw [W_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.W := ⟨u.W_pos.ne'⟩

abbrev Γ (u : Param) := ZMod u.D × ZMod u.D

abbrev Box (u : Param) := Fin u.d → Fin u.W

theorem X_pos : 0 < u.X := by unfold X; exact_mod_cast u.r_pos

theorem P_pos : 0 < u.P := pow_pos u.X_pos _

/-! ### Size of the parameters

Since `t ≥ exp 1e100`, we have `P = 2 ^ (100 * t) ≥ 2 ^ 20`. One extra
factor of `P` absorbs the coefficients below. The exponential `exp P`
dominates `P ^ k` for `k ≤ 10 ^ 40`. -/

theorem t_ge : 10 ^ 100 ≤ u.t := by
  have h : (10 : ℝ) ^ 100 ≤ u.t :=
    le_trans (by norm_num) ((Real.add_one_le_exp (1e100 : ℝ)).trans u.t_big)
  exact_mod_cast h

theorem X_eq : u.X = 2 ^ u.t := by rw [X, r_eq]; push_cast; rfl

theorem one_lt_X : 1 < u.X := by
  rw [X_eq]
  exact one_lt_pow₀ (by norm_num) (by have := u.t_ge; positivity)

theorem P_eq : u.P = 2 ^ (100 * u.t) := by rw [P, X_eq, ← pow_mul, mul_comm]

/-- `P` is at least `2 ^ k` for every `k ≤ 10 ^ 100`. -/
theorem two_pow_le_P {k : ℕ} (hk : k ≤ 10 ^ 100) : (2 : ℝ) ^ k ≤ u.P := by
  rw [P_eq]
  exact pow_le_pow_right₀ (by norm_num) (hk.trans (u.t_ge.trans (by omega)))

theorem one_lt_P : 1 < u.P := lt_of_lt_of_le (by norm_num) (u.two_pow_le_P (k := 1) (by norm_num))

/-- A constant up to `10 ^ 6` times `P ^ a` is at most `P ^ b` for `a < b`. -/
theorem mul_P_pow_le {c : ℝ} (hc : c ≤ 1000000) {a b : ℕ} (hab : a < b) :
    c * u.P ^ a ≤ u.P ^ b := by
  have ha := pow_nonneg u.P_pos.le a
  calc c * u.P ^ a ≤ u.P * u.P ^ a :=
        mul_le_mul_of_nonneg_right
          (hc.trans (le_trans (by norm_num) (u.two_pow_le_P (k := 20) (by norm_num)))) ha
    _ = u.P ^ (a + 1) := by ring
    _ ≤ u.P ^ b := pow_le_pow_right₀ u.one_lt_P.le hab

/-- Reciprocal form of `mul_P_pow_le`: `c / P ^ b ≤ 1 / P ^ a` for `a < b`. -/
theorem div_P_pow_le {c : ℝ} (hc : c ≤ 1000000) {a b : ℕ} (hab : a < b) :
    c / u.P ^ b ≤ 1 / u.P ^ a := by
  rw [div_le_div_iff₀ (pow_pos u.P_pos _) (pow_pos u.P_pos _), one_mul]
  exact u.mul_P_pow_le hc hab

/-- The term `P ^ (k + 1) / (k + 1)!` in the exponential series bounds `P ^ k`
from above since `(k + 1)! ≤ 2 ^ ((k + 1) ^ 2) ≤ P` for `k ≤ 10 ^ 40`. -/
theorem P_pow_le_exp {k : ℕ} (hk : k ≤ 10 ^ 40) : u.P ^ k ≤ Real.exp u.P := by
  have hf : ((k + 1).factorial : ℝ) ≤ u.P := by
    have h1 : (k + 1).factorial ≤ 2 ^ ((k + 1) * (k + 1)) :=
      (Nat.factorial_le_pow _).trans (by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    have hk1 : k + 1 ≤ 10 ^ 40 + 1 := by omega
    have h2 : (k + 1) * (k + 1) ≤ 10 ^ 100 := (Nat.mul_le_mul hk1 hk1).trans (by norm_num)
    exact (by exact_mod_cast h1 : ((k + 1).factorial : ℝ) ≤ 2 ^ ((k + 1) * (k + 1))).trans
      (u.two_pow_le_P h2)
  have := Real.pow_div_factorial_le_exp u.P u.P_pos.le (k + 1)
  rw [div_le_iff₀ (by positivity)] at this
  calc u.P ^ k = u.P ^ (k + 1) / u.P := by field_simp [u.P_pos.ne']; ring
    _ ≤ u.P ^ (k + 1) / (k + 1).factorial :=
        div_le_div_of_nonneg_left (pow_pos u.P_pos _).le (by positivity) hf
    _ ≤ Real.exp u.P := by rw [div_le_iff₀ (by positivity)]; exact this

theorem h_pos : 0 < u.h := Real.log_pos u.one_lt_X

theorem L_pos : 0 < u.L := mul_pos u.h_pos (by norm_num)

theorem tendsto_t : Tendsto t large atTop := tendsto_comap

theorem tendsto_r : Tendsto r large atTop := by
  rw [show r = (fun n : ℕ => 2 ^ n) ∘ t from funext r_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp tendsto_t

theorem tendsto_X : Tendsto X large atTop := tendsto_natCast_atTop_atTop.comp tendsto_r

theorem tendsto_h : Tendsto h large atTop := Real.tendsto_log_atTop.comp tendsto_X

theorem tendsto_P : Tendsto P large atTop :=
  (tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_X

theorem tendsto_L : Tendsto L large atTop :=
  tendsto_h.atTop_mul_const' (by norm_num)

end Param

variable {u : Param}

def IsEdge (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def horiz (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i

end OAI.NumberTheory.ShaFiniteness
