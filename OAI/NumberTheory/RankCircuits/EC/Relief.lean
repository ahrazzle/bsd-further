/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.World

/-!
# Paying for bad-place losses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable (E : Base) (w : World)

def relief : World → ℝ
  | .inf _ => 1
  | @World.fin p _ => if p ∈ E.bad then 1 else 0

def allow (t : ℝ) : ℝ := Real.exp (E.relief w * t)

def Clear (t : ℝ) (x : ℂ) : Prop := ∀ w : World, w.v x ≤ E.allow w t

structure TwoWay (t : ℝ) (x : ℂ) : Prop where
  ne : x ≠ 0
  clear : E.Clear t x
  inv_clear : E.Clear t x⁻¹

@[simp, cash_rule] lemma relief_inf (g) : E.relief (.inf g) = 1 := rfl

lemma relief_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.relief (.fin e) = if p ∈ E.bad then 1 else 0 := rfl

@[cash_rule lhs] lemma relief_fin_cases {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    (E.relief (.fin e) = 1 ∧ p ∈ E.bad) ∨
    (E.relief (.fin e) = 0 ∧ p ∉ E.bad) := by rw [relief_fin]; split <;> simp_all

@[cash_rule lhs] lemma relief_cases :
    E.relief w = 1 ∨ (E.relief w = 0 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl rfl
  | fin =>
    rw [relief_fin]; split
    · exact .inl rfl
    · exact .inr ⟨rfl,inferInstance⟩

@[cash_rule lhs] lemma allow_cases (t) :
    (E.allow w t = Real.exp t ∧ E.relief w = 1) ∨
    (E.allow w t = 1 ∧ E.relief w = 0) := by
  rcases E.relief_cases w with h|⟨h,-⟩ <;> simp [allow,h]

@[cash_rule lhs] lemma relief_eq_or : E.relief w = 1 ∨ E.relief w = 0 :=
  (E.relief_cases w).imp id And.left

/-- The two cases of `allow_cases` as conditions that can be used one at a time. -/
@[cash_rule lhs] lemma allow_clauses (t) :
    (E.allow w t = Real.exp t ∨ E.allow w t = 1) ∧
    (E.allow w t = Real.exp t ∨ E.relief w = 0) ∧
    (E.allow w t = 1 ∨ E.relief w = 1) := by
  rcases E.allow_cases w t with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨.inl h,.inl h,.inr k⟩
  · exact ⟨.inr h,.inr k,.inl h⟩

@[simp] lemma allow_inf (g) (t) : E.allow (.inf g) t = Real.exp t := by simp [allow]

lemma allow_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (t) :
    E.allow (.fin e) t = if p ∈ E.bad then Real.exp t else 1 := by
  simp only [allow,relief_fin]; split <;> simp

lemma allow_pos (t) : 0 < E.allow w t := Real.exp_pos _

@[simp] lemma allow_zero : E.allow w 0 = 1 := by lcash only

lemma allow_add (s t) : E.allow w (s+t) = E.allow w s * E.allow w t := by lcash only

lemma allow_mono {s t} (h : s ≤ t) : E.allow w s ≤ E.allow w t := by lcash only [h]

lemma one_le_allow {t} (h : 0 ≤ t) : 1 ≤ E.allow w t := by lcash only [h]

lemma loss_le_allow {r t} (ht : 0 ≤ t) (h : r ≤ Real.exp t) : w.loss r ≤ E.allow w t := by
  cases w with
  | inf => simpa using h
  | fin => simpa using E.one_le_allow _ ht

end OAI.NumberTheory.RankCircuits.EC.Base
