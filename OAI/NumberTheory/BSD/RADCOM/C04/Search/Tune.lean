/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ParamsLarge

/-! Fine tuning search.

We use k fixed accuracy parameter (η=1/k); scalar errors in k are
sandwiched by small negative powers. n (large-compared-to-k) and T
(exponential-in-n) then have plenty of room. The hypotheses here
will be imposed for the finite estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Real Filter

variable {g n k : ℕ} {j : Axis g → ℕ}

structure Fine (g k : ℕ) : Prop where
  big : exp 1e100 ≤ k
  axes : (g : ℝ) ≤ log k
  fact : ((g+2).factorial : ℝ) ≤ log k

structure Env (g n k : ℕ) : Prop extends Large g n, Fine g k where
  small : exp k ≤ n

structure EnvJ (n k : ℕ) (j : Axis g → ℕ) : Prop extends Env g n k, LargeJ n j

lemma fine_eventually (g : ℕ) : ∀ᶠ k in atTop, Fine g k := by
  have h : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1e100)),
    h.eventually (eventually_ge_atTop (g : ℝ)),
    h.eventually (eventually_ge_atTop ((g+2).factorial : ℝ))]
    with k a b c using ⟨a,b,c⟩

lemma Fine.eventually (h : Fine g k) (j : Axis g → ℕ) :
    ∀ᶠ n in atTop, EnvJ n k j := by
  filter_upwards [eventually_largeJ j, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp k))] with n a b using { h, a with small := b }

def η (k : ℕ) : ℝ := 1 / k
/-- Accuracy power with decay exponent r. -/
def δ (k : ℕ) (r : ℝ) : ℝ := (k : ℝ) ^ (-r)

lemma Env.bank (h : Env g n k) :
    exp 1e100 ≤ k ∧ exp k ≤ n ∧ exp n ≤ T g n ∧ (g : ℝ) ≤ log k :=
  ⟨h.big, h.small, by lcash only [h.N_lo, h.T_lo], h.axes⟩

lemma Env.rich (h : Env g n k) : exp 1e100 ≤ k ∧ exp k ≤ T g n := by exact ⟨h.big, by lcash only [h.bank]⟩

lemma Env.reserve (h : Env g n k) : (k:ℝ)^10000 ≤ T g n := power h.big h.rich.2

lemma Env.gap (h : Env g n k) : (k:ℝ)^10000 ≤ n := power h.big h.small

lemma Fine.axis_bound (h : Fine g k) : (g:ℝ)+1 ≤ 2*(k:ℝ)^(0.001:ℝ) := by
  have a : 1 ≤ (k:ℝ)^(0.001:ℝ) := by lcash only [h.big]
  linarith only [a, h.axes, (growth h.big).2]

/-- A product of at most one factor of k per axis fits below n. -/
lemma Env.kpow (h : Env g n k) {i : ℕ} (hi : i ≤ g+1) : (k:ℝ)^i ≤ n := by
  apply le_trans _ h.small
  have p : 0 < (k:ℝ) := (exp_pos _).trans_le h.big
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_pow]
  have a : (i:ℝ) ≤ 2*(k:ℝ)^(0.001:ℝ) := le_trans (by exact_mod_cast hi : (i:ℝ) ≤ (g:ℝ)+1) h.axis_bound
  apply le_trans (mul_le_mul_of_nonneg_left (growth h.big).2 (by positivity))
  lcash only [a, (growth h.big).1]

namespace Fine
variable (h : Fine g k)
include h

lemma kpos : 0 < k := by lcash only [h.big]
lemma ηpos : 0 < η k := by lcash only [h.big] unfold [η]
lemma ηlt : η k < 1 := by lcash only [h.big] unfold [η]

end Fine

/-- Factor count T^6 (power of 2). -/
def sizeExp (g n : ℕ) := tStage g n * 6
def sizeN (g n : ℕ) : ℕ := 2 ^ sizeExp g n

/-- Horizon in ticks per candidate. -/
def horizon (g n : ℕ) : ℕ := Tn g n ^ 5

lemma size_pos (g n : ℕ) : 0 < sizeN g n := pow_pos (by decide) _

lemma horizon_pos (g n : ℕ) : 0 < horizon g n := pow_pos (Tn_pos g n) _

@[lcash_rule lhs]
lemma cast_size (g n : ℕ) : (sizeN g n : ℝ) = T g n ^ 6 := by
  rw [sizeN, sizeExp, pow_mul, ← Tn_eq_pow, Nat.cast_pow, cast_Tn]

@[lcash_rule lhs]
lemma cast_horizon (g n : ℕ) : (horizon g n : ℝ) = T g n ^ 5 := by
  rw [horizon, Nat.cast_pow, cast_Tn]

abbrev Factor (g n : ℕ) := Fin (sizeN g n)
instance instNeZeroSizeN : NeZero (sizeN g n) := ⟨(size_pos g n).ne'⟩

/-- Information capacity. -/
def seats (g n k : ℕ) (I : ℝ) : ℕ :=
  if T g n ^ (1.5 : ℝ) ≤ I then ⌊(1 - δ k 0.9) * k * I⌋₊ else 0

lemma Env.seats_lo (h : Env g n k) (I : ℝ) :
    (1 - δ k 0.9) * k * I - T g n ^ (1.6 : ℝ) ≤ seats g n k I := by
  unfold seats
  split
  · have a := Nat.lt_floor_add_one ((1 - δ k 0.9) * k * I)
    have b : 1 ≤ T g n ^ (1.6 : ℝ) := by lcash only [h.T_huge]
    linarith
  · rename_i e
    have a : (k:ℝ) ^ 10000 ≤ T g n := h.reserve
    lcash only [e, a, h.big] unfold [δ]

/-- Information suitable for trials. -/
def Trial (g n : ℕ) (I : ℝ) : Prop :=
  T g n ^ (1.5 : ℝ) ≤ I ∧ I ≤ T g n ^ (2.5 : ℝ)

lemma Trial.of_seats {I : ℝ} (hi : I ≤ T g n ^ (2.5 : ℝ)) (p : 0 < seats g n k I) :
    Trial g n I := by
  unfold seats at p
  split at p
  · exact ⟨by assumption, hi⟩
  · omega

def dt (g n : ℕ) (I : ℝ) : ℝ := 2 * I / sizeN g n

namespace Trial
variable {I : ℝ}

lemma pos (t : Trial g n I) : 0 < I :=
  (rpow_pos_of_pos (T_pos g n) _).trans_le t.1

lemma dt_pos (t : Trial g n I) : 0 < dt g n I :=
  div_pos (mul_pos (by norm_num) t.pos) (Nat.cast_pos.mpr (size_pos ..))

lemma count (t : Trial g n I) (h : Env g n k) :
    (seats g n k I : ℝ) ≤ (1 - δ k 0.9) * k * I := by
  rw [seats, ite_eq_left t.1]
  have a : δ k 0.9 ≤ 1 := by
    unfold δ
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.kpos) (by norm_num)
  exact Nat.floor_le (mul_nonneg (mul_nonneg (sub_nonneg.mpr a) (by positivity)) t.pos.le)

end Trial
end OAI.NumberTheory.BSD.RADCOM.Find.Search
