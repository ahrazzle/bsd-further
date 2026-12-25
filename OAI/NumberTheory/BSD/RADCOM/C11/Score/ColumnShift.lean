/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Column
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeBox

/-!
# Central column degree shift

A column shift relates two lawful scalar charts. It changes neither
regularity nor poles, in particular none of the induced notions of
integrality (also in the free extension).

Its label propagates throughout the free frames via their interval
presentations. Then all rational arrows are equivariant (by considering
their graphs, also for free frames).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]
variable {α : Type} [MeasurableSpace α] [Nonempty α] {X : C.Ob}

structure ColumnShift (L : Label X.End α) (c d : Chart X.columnShell ℝ) (g : α → ℝ) : Prop where
  law : c.Law
  law' : d.Law
  columns : c.Columns
  columns' : d.Columns
  integral : L.Integral c X.oneCol
  shifted (A : X.Col) : (L.column A).Shifted (c.D A) (d.D A) g

def free (L : Label X.End α) (A : X.columnShell.Free) : Label A.obj.End α :=
  ((L.column A.base).pull A.slice.i.src A.slice.i).push A.obj A.slice.p

end OAI.NumberTheory.BSD.RADCOM.Label
