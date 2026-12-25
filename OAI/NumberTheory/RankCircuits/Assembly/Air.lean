/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Deliver
public import OAI.NumberTheory.RankCircuits.Collision.Compass
public import OAI.NumberTheory.RankCircuits.EC.Cos

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Collision Window Classical

def AirBudget (z : Archive) :=
  Budgets (airspace z) z.E.θ z.rankR

/-- The analytic bound uses the same primes as the budget. -/
lemma AirBudget.tests {z : Archive} (b : AirBudget z) :
    CellTests (airspace z) z.E.θ z.E.r :=
  Budgets.deliver b z.rankR_pos _ le_rfl

theorem sharp_air (z : Archive) (p : Nat.Primes) (hp : p ∉ z.E.bad) : Real.sin (z.E.θ p) ≠ 0 := by
  have t := (z.E.clean_good p hp).hasse_cos
  intro h
  have c := Real.sin_eq_zero_iff_cos_eq.mp h
  have i := p.prop.irrational_sqrt

  rcases c with c | c <;> rw [c] at t
  · exact i ⟨(z.E.tr p : ℚ) / 2, by push_cast; linarith only [t]⟩
  · exact i ⟨-(z.E.tr p : ℚ) / 2, by push_cast; linarith only [t]⟩
