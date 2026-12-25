/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor

/-! # Tensoring an object onto a column frame -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col
variable {G : Sheet} [G.Tensor] {X : G.Ob} (A : X.Col) (Y : G.Ob)

def tensorLeft : (Y * X).Col where
  I := A.I
  stack := A.stack.tensorLeft Y
  part i := by rw [Stack.tensorLeft_part, A.part]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col
