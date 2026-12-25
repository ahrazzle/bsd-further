/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Pas.CRT

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Recess
open Real Filter

variable {K : Type} [Field K] [NumberField K] {q : Nat.Primes}

def fee (K : Type) [Field K] [NumberField K] (q : Nat.Primes) (N n : ℕ) :=
  adelicCost K + (N : ℝ) ^ 2 + n * log q.val

lemma fee_nonneg (N n : ℕ) : 0 ≤ fee K q N n := by
  have := rdLog_nonneg K
  unfold fee adelicCost
  positivity

def err (q : Nat.Primes) (n : ℕ) := (q.val : ℝ)⁻¹ ^ n

structure Hit (q : Nat.Primes) (N n : ℕ) (x : FinEmb K q → K) (z y : K) : Prop where
  arch : ∀ σ : Arch K, ‖σ y‖ ≤ exp (fee K q N n)
  aim : ∀ v : FinEmb K q, ‖v (y - x v)‖ ≤ err q n
  away : ∀ p ≠ q, ∀ v : FinEmb K p, ‖v (y-z)‖ ≤ 1
  recess : ∀ p ≠ q, p.val ≤ N → ∀ v : FinEmb K p, ‖v (y-z)‖ < 1

/-- Approximate place targets; tails approx z. -/
lemma hit (N n : ℕ) (x : FinEmb K q → K) (z : K)
    (hx : ∀ v w : FinEmb K q, (∀ a, ‖v a‖ = ‖w a‖) → x v = x w) :
    ∃ y, Hit q N n x z y := by
  let d := N.factorial * q.val^n
  have qpos := q.prop.pos
  have dne : d ≠ 0 := by unfold d; positivity
  obtain ⟨y,arch,aim,away⟩ := Pas.approx_prime d dne x z hx
  have nn p (m : ℕ) : ‖(m : Cp p)‖ ≤ 1 := by
    rw [cp_norm_nat]; simpa using Padic.norm_int_le_one (p:=p.val) m
  refine ⟨y,?_,?_,fun p ne v => (away p ne v).trans (nn ..),?_⟩
  · intro σ
    refine (arch σ).trans (exp_le_exp.mpr ?_)
    unfold d fee
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,←add_assoc]
    gcongr
    have := log_le_log (by positivity)
      (by exact_mod_cast N.factorial_le_pow : (N.factorial:ℝ) ≤ N^N)
    rw [log_pow] at this
    rw [pow_two]
    exact this.trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
  · intro v
    refine (aim v).trans ?_
    simp only [d, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,cp_norm_p,err]
    exact mul_le_of_le_one_left (by positivity) (nn ..)
  · intro p ne le v
    exact (away p ne v).trans_lt (cp_norm_nat_lt.mpr
      (dvd_mul_of_dvd_left (Nat.dvd_factorial p.prop.pos le) _))

lemma err_nonneg (n) : 0 ≤ err q n := by unfold err; positivity
lemma err_lt {n} (h : 0 < n) : err q n < 1 := pow_lt_one₀ (by positivity)
  (inv_lt_one_of_one_lt₀ (by exact_mod_cast q.prop.one_lt : (1:ℝ) < q.val)) h.ne'

variable {N n : ℕ} {x : FinEmb K q → K} {y z : K}

lemma Hit.bound (h : Hit q N n x z y) (unit : z = 0 ∨ z = 1) {p} (ne : p ≠ q) (v : FinEmb K p) :
    ‖v y‖ ≤ 1 := by
  rw [←sub_add_cancel y z,map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (h.away p ne v) (by rcases unit with rfl|rfl <;> simp))

end OAI.NumberTheory.RankCircuits.Crystal.Recess
