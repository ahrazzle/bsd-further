/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Cash.L
public import OAI.NumberTheory.RankCircuits.XTrop.Tactic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-!
Facts about `v x`, where `v` is an absolute value on a field, registered for `cash`, `lcash` and
`xtrop +cash`.
-/

public section

namespace OAI.NumberTheory.RankCircuits.Mist

@[cash_rule rhs]
lemma normNonneg {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg _

/-- A size `a` is recovered from the logarithm of its ratio to a size `b` with the same zeros. -/
lemma eq_mul_exp_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = 0 ↔ b = 0) :
    a = b * Real.exp (Real.log (a / b)) := by
  rcases hb.eq_or_lt with z|pos
  · rw [← z, zero_mul, h.mpr z.symm]
  · have ha' : 0 < a := ha.lt_of_ne' (h.not.mpr pos.ne')
    rw [Real.exp_log (div_pos ha' pos), mul_div_cancel₀ _ pos.ne']

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K)

class Ultra : Prop where
  na : IsNonarchimedean v

namespace Abs

@[cash_rule rhs] lemma basic : 0 ≤ v x ∧ (v x = 0 ↔ x = 0) :=
  ⟨v.nonneg _, v.eq_zero⟩
@[cash_rule] lemma zero : v 0 = 0 := map_zero _
@[cash_rule] lemma one : v 1 = 1 := map_one _
@[cash_rule] lemma neg : v (-x) = v x := v.map_neg _
@[cash_rule] lemma mul : v (x*y) = v x * v y := map_mul _ _ _
@[cash_rule] lemma div : v (x/y) = v x / v y := map_div₀ _ _ _
@[cash_rule] lemma inv : v x⁻¹ = (v x)⁻¹ := map_inv₀ _ _
@[cash_rule] lemma pow (n : ℕ) : v (x^n) = v x ^ n := map_pow _ _ _

end Abs

namespace Ultra

variable [Ultra v]

@[cash_rule lhs] lemma nat (n : ℕ) : v (n:K) ≤ 1 := na.apply_natCast_le_one (by simp) (map_one _)
@[cash_rule lhs] lemma int (n : ℤ) : v (n:K) ≤ 1 :=
  na.apply_intCast_le_one (by simp) (map_one _) v.map_neg
@[cash_rule lhs] lemma num (n : ℕ) [Nat.AtLeastTwo n] : v (OfNat.ofNat n) ≤ 1 :=
  nat v n

@[cash_rule lhs] lemma add :
    (v (x+y) ≤ v x ∨ v y = v (x+y)) ∧
    (v y ≤ v (x+y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x+y) = v x) := by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h]; exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [na.add_eq_max_of_ne v.map_neg h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩

@[cash_rule lhs] lemma sub :
    (v (x-y) ≤ v x ∨ v y = v (x-y)) ∧
    (v y ≤ v (x-y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x-y) = v x) := by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)

end Ultra
end OAI.NumberTheory.RankCircuits.Mist
