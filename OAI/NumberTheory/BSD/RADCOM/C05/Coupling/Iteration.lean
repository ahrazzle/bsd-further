/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.BSD.RADCOM.KB

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet

variable [UPTheory]

/-- Rank ultrapower (extension) over ℕ. -/
abbrev UPow (U : Ultrafilter ℕ) (C : Sheet) [C.Length] : Sheet := UP U (fun _ => C)

end OAI.NumberTheory.BSD.RADCOM.C05
