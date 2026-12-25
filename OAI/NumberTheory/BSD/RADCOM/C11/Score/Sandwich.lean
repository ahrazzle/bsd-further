/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Column

public section
namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet MeasureTheory Filter
open scoped Topology

variable {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]

structure Sandwich (L : Label X.End α) (D : Deg C.Cut ℝ) (lo hi : α → ℝ) : Prop where
  lower : (∫ x, lo x ∂L.law) ≤ D.deg X.full
  event {E} : MeasurableSet E → D.deg (L.cut E) ≤ ∫ x in E, hi x ∂L.law
  bound {U} : D.Reg U → ∀ t, D.score t U ≤ ∫ x, (hi x - t)⁺ ∂L.law

end OAI.NumberTheory.BSD.RADCOM.Label
