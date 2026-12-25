/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import OAI.NumberTheory.RankCircuits.Place.Divisor
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter Real

def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + log (finrank ℚ K)) ^ 2 + rdLog K

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

lemma diffLog_nonneg (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    0 ≤ diffLog K p := by
  rw [diffLog, cp_norm_int]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
    (by positivity)

lemma Unram.diffLog_eq (h : Unram K p) : diffLog K p = 0 := by
  rw [diffLog, cp_norm_int_unit.mpr h]; simp

lemma cofinite_unram (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Unram K p := by
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact cp_norm_nat_unit.mp hp

lemma rdLog_sum (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K = ∑ p ∈ s, diffLog K p := by
  have h := rat_product_formula (discr K)
  simp only [Rat.cast_intCast] at h
  rw [finsum_eq_sum_of_support_subset _ (s := s)] at h
  · rw [rdLog, eq_neg_of_add_eq_zero_left h]
    simp [diffLog, ← Finset.sum_div]
  · intro p hp
    by_contra hn
    exact hp (by beta_reduce; rw [cp_norm_int_unit.mpr (hs p hn), log_one])

end OAI.NumberTheory.RankCircuits
