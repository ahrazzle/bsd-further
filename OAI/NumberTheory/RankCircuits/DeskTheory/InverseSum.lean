/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.BSD.RADCOM.ST.PNT

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Filter PNT
open scoped Topology

namespace Reciprocal

def window (x y t : ℝ) := ∑ p ∈ primesOC (t+x) (t+y), logp p / p.val

/-- The primes in a moving log window, weighted by `log p / p`, approach the length of the
window. This is the log density of the primes, applied to the interval `(x, y]`. -/
theorem tendsto_window (pnt : Basic) (x y : ℝ)
    : Tendsto (window x y) atTop (𝓝 (max 0 (y - x))) := by
  unfold window
  simp only [BSD.RADCOM.primesOC_eq_logWindow]
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), ← mul_one (y - x)]
    exact (BSD.RADCOM.logDensity_of_pnt pnt).tendsto_interval h measurableSet_Ioc
      Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  · -- The window is empty when `y ≤ x`.
    simp [max_eq_left (sub_nonpos.mpr h), Set.Ioc_eq_empty h.not_gt, BSD.RADCOM.logWindow]

end Reciprocal

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
