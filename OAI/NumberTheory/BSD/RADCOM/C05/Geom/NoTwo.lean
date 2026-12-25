/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-!
# No two-torsion in sheet fibers
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Doubling is injective on each object. -/
def NoTwo (C : Sheet) : Prop := ∀ (X : C.Ob), ∀ x ∈ X.full, x + x = 0 → x = 0

end OAI.NumberTheory.BSD.RADCOM.Sheet
