/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Seed
public import OAI.NumberTheory.BSD.RADCOM.ST.LogChebot
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
import OAI.NumberTheory.BSD.RADCOM.C04.First.CanvasProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.Charge
import OAI.NumberTheory.BSD.RADCOM.C04.First.DigitProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.DrawingProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.SlotProof

/-!
# Building a valid first system in stages
-/

namespace OAI.NumberTheory.BSD.RADCOM.First
open OAI.NumberTheory.HeckeWeil.AR

variable [LogChebot] [AngleAPI.{1, 0}] [CutAPI.{1}] (T : First) [T.Seed]

/-- Maximal rank and other component laws. -/
public theorem valid_of_seed : T.Valid :=
  have := T.slots_of_seed
  have := T.drawing_of_seed
  { T.canvas_of_seed, T.local_of_seed, T.radices_of_seed with
    toSlots := inferInstance
    toAct := inferInstance }

end OAI.NumberTheory.BSD.RADCOM.First
