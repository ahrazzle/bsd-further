/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.EC.Cos
public import OAI.NumberTheory.RankCircuits.Window.End.Large
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Model
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace
import OAI.NumberTheory.RankCircuits.EC.Existence
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Nonvanishing

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window Filter

open BSD.RADCOM

/-- If the rank exceeded the analytic order, a family of `a + 1` independent
points would violate the cell bound on large separated grids. -/
theorem arithmetic_of_window
    (rh : Zeta.RH ℚ)
    (hw : ∀ e : EC.Env, CellTests {p | p ∉ e.bad} e.θ e.r) : Arithmetic := by
  refine ⟨rh, ?_⟩
  intro W a B G m neg htr ramps
  by_contra! tooLarge
  have rank : ((a + 1 : ℕ) : Cardinal) ≤ Module.rank ℤ (W.weier ℚ).toAffine.Point := by
    simpa [Cardinal.succ_natCast] using Order.succ_le_of_lt tooLarge
  obtain ⟨P, hP⟩ := Module.le_rank_iff.mp rank
  obtain ⟨e, ha, hb, size⟩ := EC.exists_env_of_independent W.disc (Nat.succ_pos a) P hP
  have trace_eq : e.tr = W.tr := by
    rw [EC.Model.tr, ha, hb]
    rfl

  -- Changing the finite exceptional set only affects bounded shifts.
  let S : Set Nat.Primes := {p | p ∉ e.bad}
  have hS : Sᶜ.Finite := e.bad.finite_toSet.subset fun _ h => not_not.mp h
  have angle (p) (hp : p ∈ S) :
      2 * Real.sqrt p.val * Real.cos (e.θ p) = (W.tr p : ℝ) := by
    rw [← trace_eq]
    exact (e.clean_good p hp).hasse_cos
  have trace : m.R.Trace e.tr := trace_eq.symm ▸ htr
  -- The scalar estimate controls the window on all good primes and on S.
  -- The elliptic estimate on S then identifies the constant term of the trace kernel.
  have hz := (kernelFacts (ramps.scalar B.good B.cofinite)).bounded
  obtain ⟨mixed, approx⟩ := m.trace_control neg trace hz hS
  have scalar := kernelFacts (ramps.scalar S hS)
  have large := (hw e).largeBounds hS (fun p hp => ⟨(e.clean_good p hp).1,
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, _, angle p hp⟩)
    scalar mixed approx
  have bound := large.rank_le scalar (elliptic_difference S angle (ramps.elliptic S hS))
  exact Nat.not_succ_le_self a (size.symm.trans_le bound)

end OAI.NumberTheory.RankCircuits.HW
