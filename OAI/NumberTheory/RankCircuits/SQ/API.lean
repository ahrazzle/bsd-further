/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Passage
public import OAI.NumberTheory.RankCircuits.Square.STA.Radial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

variable {z : Station} {s : Slot}

namespace Fixture

/-- Local automatic flight away from `z.q` on the default swatch. -/
theorem flies_base (a : Fixture z) {p : HPrime} (hne : p ≠ z.q)
    {A} (ha : z.OkLocal (p := p) A) (s : Slot) :
    z.Flies s p (a.base p) (a.base p) A := by
  by_cases hr : z.k.Ram p
  · apply z.flies_sep ha le_rfl _ le_rfl s
    rw [a.base_at,ite_eq_left (show p ≠ z.q ∧ z.k.Ram p from ⟨hne,hr⟩)]
    split
    · exact Mode.shape_max _
    · exact le_rfl
  · exact z.flies_coherent ha (z.coherent_unram hr _) le_rfl le_rfl s

end Fixture

end OAI.NumberTheory.RankCircuits.SQ
