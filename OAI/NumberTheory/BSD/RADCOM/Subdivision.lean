/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Induction on a real interval

Take one initial step of length less than d, then steps of length exactly d.
When every sufficiently short step works, one can start at either endpoint.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Subdivision

variable {a b d : ℝ}

/-- Start somewhere in the first strip, then take steps of length `d`. -/
lemma march (hd : 0 < d) {P : ℝ → Prop} (hab : a ≤ b)
    (start : ∀ x, a ≤ x → x < a + d → P x)
    (step : ∀ x, a ≤ x → P x → P (x + d)) :
    P b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / d)
  rw [div_lt_iff₀ hd] at hn
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_neg] at hn
    exact (not_lt_of_ge hab hn).elim
  | succ n ih =>
    push_cast at hn
    by_cases h : a ≤ b - d
    · simpa using step (b - d) h (ih h (by linarith))
    · exact start b hab (by linarith)

/-- Extend a property from the left endpoint by positive steps of length at most d. -/
theorem advance {P : ℝ → Prop} (hd : 0 < d) (hab : a ≤ b) (start : P a)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b → y - x ≤ d → P x → P y) :
    P b := by
  refine march (P := fun x => x ≤ b → P x) hd hab ?_ ?_ le_rfl
  · intro x hx near hxb
    rcases hx.eq_or_lt with rfl | lt
    · exact start
    exact step a x le_rfl lt hxb (by linarith) start
  · intro x hx ih hy
    have hxy : x < x + d := lt_add_of_pos_right _ hd
    exact step x (x + d) hx hxy hy (by linarith) (ih (hxy.le.trans hy))

/-- Build from the right endpoint by reversing the interval. -/
theorem retreat {P : ℝ → Prop} (hd : 0 < d) (hab : a ≤ b) (finish : P b)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b → y - x ≤ d → P y → P x) :
    P a := by
  have back := advance (P := fun x => P (-x)) hd (neg_le_neg hab) (by simpa using finish) (by
    intro x y hx hxy hy gap prev
    exact step (-y) (-x) (le_neg.mp hy) (neg_lt_neg hxy) (neg_le.mp hx) (by linarith) prev)
  simpa using back

end OAI.NumberTheory.BSD.RADCOM.Subdivision
