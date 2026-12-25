/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Pack

/-!
The solver tracks signs relative to a chosen scale. Adding a term small
compared with that scale to a nonnegative term gives a sum that is either
nonnegative or itself small compared with the scale.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic

open OAI.NumberTheory.RankCircuits.Growth

variable (k : Kit)

/-- In signed mode: x has indicated sign (false = nonnegative). Else x vanishes. -/
def Good (signed minus : Bool) (x : k.K) : Prop :=
  cond signed (cond minus (x ≤ 0) (0 ≤ x)) (x = 0)

def Cmp (g x y : k.K) : Prop := x ≼ₐ[g] y

/-- Atom used in linear case splits (signed case). -/
def Promo (minus : Bool) (t x : k.K) : Prop := (t ≼ x) ∧ ¬ Good k true minus x

namespace X.D

/-- A prescribed sign or zero, modulo terms small compared with `t`. -/
def Cone (signed : Bool) (t : k.K) (minus : Bool) (x : k.K) : Prop :=
  Good k signed minus x ∨ x ≺ t

namespace Cone

variable {signed : Bool} {t x y : k.K}

private theorem mixed (hx : Good k signed false x) (hy : y ≺ t) : Cone k signed t false (x+y) := by
  cases signed with
  | false =>
    change x = 0 at hx
    rw [hx, zero_add]
    exact Or.inr hy
  | true =>
    change 0 ≤ x at hx
    rcases le_total 0 (x+y) with h | h
    · exact Or.inl h
    · have : |x+y| ≤ |y| := by
        rw [abs_of_nonpos h]
        exact (neg_le_neg (le_add_of_nonneg_left hx)).trans (neg_le_abs _)
      exact Or.inr ((Grow.of_abs_le this).trans_much hy)

theorem add (hx : Cone k signed t false x) (hy : Cone k signed t false y) : Cone k signed t false (x+y) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    cases signed with
    | false =>
      change x = 0 at hx; change y = 0 at hy
      show x+y = 0; rw [hx, hy, add_zero]
    | true => exact add_nonneg hx hy
  · exact mixed k hx hy
  · rw [add_comm]
    exact mixed k hy hx
  · exact Or.inr (Much.add hx hy)

end Cone
end X.D

end OAI.NumberTheory.RankCircuits.Tropic
