/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LitReady
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Lift

/-- Second ambient realized in W. -/
def Bay.Receives (B : Bay) (W : Coh) [W.Zonal] : Prop := ∃ R : Receiver W B.cost, R.InTune B.δ

end OAI.NumberTheory.BSD.RADCOM.C04.FA
