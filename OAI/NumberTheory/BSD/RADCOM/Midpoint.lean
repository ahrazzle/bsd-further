/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

/-- A bounded function cannot double its excess over a fixed level at every point. -/
theorem le_of_double {X : Type*} {P : X → Prop} {f : X → ℝ} {B k : ℝ}
    (bd : ∀ x, P x → f x ≤ B)
    (step : ∀ x, P x → ∃ y, P y ∧ 2 * f x ≤ f y + k) {x} (hx : P x) : f x ≤ k := by
  let m := sSup (f '' {u | P u})
  have ub {u} (hu : P u) : f u ≤ m :=
    le_csSup ⟨B, by rintro _ ⟨v, hv, rfl⟩; exact bd _ hv⟩ ⟨u, hu, rfl⟩
  have h : m ≤ (m + k) / 2 := by
    refine csSup_le ⟨_, x, hx, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, h⟩ := step u hu
    linarith only [h, ub hv]
  linarith only [ub hx, h]

/-- A bound of the form x ≤ c * b forces x ≤ 0 when every admissible
coefficient c can be halved. The sign of b does not matter. -/
theorem nonpos_of_halving {P : ℝ → Prop} {c x b : ℝ} (initial : P c)
    (half : ∀ r, P r → P (r / 2)) (bound : ∀ r, P r → x ≤ r * b) : x ≤ 0 := by
  -- Every common lower bound doubles, and c * b bounds them all above.
  let lower (z : ℝ) := ∀ r, P r → z ≤ r * b
  refine le_of_double (P := lower) (f := id) (B := c * b)
    (fun z hz => hz c initial) ?_ bound
  intro z hz
  refine ⟨2 * z, ?_, (add_zero _).ge⟩
  intro r hr
  linarith only [hz _ (half r hr)]

/-- A nonempty family of errors closed under halving admits an arbitrarily small error. -/
theorem exists_lt_of_halving {P : ℝ → Prop} {c ε : ℝ} (initial : P c)
    (half : ∀ r, P r → P (r / 2)) (hε : 0 < ε) : ∃ r < ε, P r := by
  by_contra! h
  apply hε.not_ge
  exact nonpos_of_halving (b := 1) initial half fun r hr => by
    rw [mul_one]
    exact le_of_not_gt fun lt => h r lt hr

/-- A bound by the interval length times the drop of f forces g to be nondecreasing.
Bisect the interval. The two drops of f add to the original drop, while both
lengths halve. No monotonicity or continuity assumption on f is needed. -/
theorem le_of_drop_bound (g f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (inc : ∀ s t, a ≤ s → s ≤ t → t ≤ b → g s - g t ≤ (t - s) * (f s - f t)) :
    g a ≤ g b := by
  let bound (r : ℝ) := ∀ s t, a ≤ s → s ≤ t → t ≤ b →
    g s - g t ≤ r * ((t - s) * (f s - f t))
  have base : bound 1 := by simpa only [bound, one_mul] using inc
  have half (r) (h : bound r) : bound (r / 2) := by
    intro s t hs hst ht
    have hx : s ≤ (s + t) / 2 := by linarith
    have hy : (s + t) / 2 ≤ t := by linarith
    linear_combination h s _ hs hx (hy.trans ht) + h _ t (hs.trans hx) hy ht
  exact sub_nonpos.mp (nonpos_of_halving base half fun _ h => h a b le_rfl hab le_rfl)

/-- Bounded midpoint convexity implies the secant inequality, including coincident endpoints. -/
theorem secant_of_midpoint {f : ℝ → ℝ} {x y z B : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (bd : ∀ u, x ≤ u → u ≤ z → f u ≤ B)
    (mid : ∀ t u, 0 ≤ t → x ≤ u → t + (t + u) ≤ z → 2 * f (t + u) ≤ f u + f (t + (t + u))) :
    (z - x) * (f y - f x) ≤ (y - x) * (f z - f x) := by
  let g r := (z - x) * (f r - f x) - (r - x) * (f z - f x)
  have hxz := sub_nonneg.mpr (hxy.trans hyz)
  have gm t u (ht : 0 ≤ t) (hu : x ≤ u) (hle : t + (t + u) ≤ z) :
      2 * g (t + u) ≤ g u + g (t + (t + u)) := by
    dsimp [g]
    linear_combination (z - x) * mid t u ht hu hle
  have gx : g x = 0 := by simp [g]
  have gz : g z = 0 := by simp [g]
  apply sub_nonpos.mp
  refine le_of_double (P := (· ∈ Icc x z)) (f := g)
    (B := (z - x) * (B - f x) + (z - x) * |f z - f x|) ?_ ?_ ⟨hxy, hyz⟩
  · rintro u ⟨l, r⟩
    unfold g
    rw [sub_eq_add_neg (_ * _), ← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right (bd u l r) _) hxz)
      ((mul_le_mul_of_nonneg_left (neg_le_abs _) (sub_nonneg.mpr l)).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_right r _) (abs_nonneg _)))
  rintro u ⟨l, r⟩
  rcases le_total (u - x) (z - u) with h | h
  · have m := gm (u - x) x (sub_nonneg.mpr l) le_rfl (by linarith)
    rw [sub_add_cancel, gx] at m
    exact ⟨u - x + u, ⟨by linarith, by linarith⟩, m.trans_eq (add_comm ..)⟩
  · have m := gm (z - u) (u - (z - u)) (sub_nonneg.mpr r) (by linarith) (by linarith)
    rw [add_sub_cancel, sub_add_cancel, gz] at m
    exact ⟨u - (z - u), ⟨by linarith, by linarith⟩, m⟩

end OAI.NumberTheory.BSD.RADCOM
