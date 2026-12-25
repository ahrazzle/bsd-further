/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.LinearCombination

/-!
# Slopes of bounded convex sequences

A sequence with a positive lower bound on all its increments would exceed
its own supremum. Apply this first to a convex sequence, whose slopes
increase, and then to the sequence of slopes itself.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- A uniform lower bound on the increments of a sequence bounded above is nonpositive. -/
private theorem nonpos_of_le_increments
    (F : ℕ → ℝ) (hub : ∃ C, ∀ n, F n ≤ C)
    {c : ℝ} (h : ∀ n, c ≤ F (n + 1) - F n)
    : c ≤ 0 := by
  obtain ⟨C, hC⟩ := hub
  have bounded : BddAbove (Set.range F) := ⟨C, Set.forall_mem_range.mpr hC⟩
  -- Subtracting c from the supremum still gives an upper bound.
  have bound : iSup F ≤ iSup F - c := by
    refine ciSup_le fun n => ?_
    linear_combination h n + le_ciSup bounded (n + 1)
  linear_combination bound

/-- A convex sequence bounded above is nonincreasing. On the tail starting
at k, the first slope is a lower bound for all the increments. -/
theorem antitone_of_bounded_convex
    (F : ℕ → ℝ) (hed : ∀ n, F (n + 1) + F (n + 1) ≤ F n + F (n + 2))
    (hub : ∃ C, ∀ n, F n ≤ C) : Antitone F := by
  obtain ⟨C, hC⟩ := hub
  have mono : Monotone fun n => F (n + 1) - F n := monotone_nat_of_le_succ fun n => by
    linear_combination hed n
  refine antitone_nat_of_succ_le fun k => sub_nonpos.mp ?_
  exact nonpos_of_le_increments (fun n => F (k + n)) ⟨C, fun n => hC _⟩
    (fun n => mono (Nat.le_add_right k n))

/-- In particular, the first slope is nonpositive. -/
theorem nat_slope_nonpos
    (F : ℕ → ℝ) (hed : ∀ n, F (n + 1) + F (n + 1) ≤ F n + F (n + 2))
    (hub : ∃ C, ∀ n, F n ≤ C) : F 1 ≤ F 0 :=
  antitone_of_bounded_convex F hed hub (Nat.zero_le 1)

/-- A sequence bounded above cannot have uniformly positive second differences. -/
theorem nat_curvature_nonpos
    (F : ℕ → ℝ) (c : ℝ) (hc : ∀ n, c + F (n + 1) + F (n + 1) ≤ F n + F (n + 2))
    (hub : ∃ C, ∀ n, F n ≤ C)
    : c ≤ 0 := by
  obtain h | hp := le_or_gt c 0
  · exact h
  have anti := antitone_of_bounded_convex F (by
    intro n
    linear_combination hc n + hp.le) hub
  apply nonpos_of_le_increments (fun n => F (n + 1) - F n)
    ⟨0, fun n => sub_nonpos.mpr (anti (Nat.le_succ n))⟩
  intro n
  linear_combination hc n

end OAI.NumberTheory.BSD.RADCOM
