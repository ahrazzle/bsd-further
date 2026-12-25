/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Condition
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Witness
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor

/-! Producing the fine label. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

section
variable
  [UPTheory]
  {ι : Type*} [Small.{1} ι]
  {U : Ultrafilter ι} {W V D : Coh} [W.Here] [V.Strict]
  {F : W.Strong V} {L : Joint U V D} {G : QGroup} {a : ℕ} {I : Type} [Fintype I]
  {c : CalBase D a I (ZSeq G ι)}

structure FineWitness (p : c.Packs F L) (l : c.FineLabel) : Prop where
  wit (J) : p.P.Wit (l.cut J)
  hor (q m J) : (p.H q m * p.P).Graph (p.H q m * p.P) (l.proj J * c.B.id)

end

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
