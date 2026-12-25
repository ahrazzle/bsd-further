/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Base
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Price
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Graph
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Tight
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Sat
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Slice
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Stable

/-! Bundle the proofs of the pack calculus. -/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh

universe u

public instance family [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] (F : W.Strong V) (L : Joint U V D) :
    Family F L := by
  have : Laws F L := laws
  have : Graph.Laws F L := lawsGraph
  have : Tight.Laws F L := lawsTight
  have : Isom.Laws F L := lawsIsom
  have : Same.Laws F L := lawsSame
  have : NL.Laws F L := lawsNL
  have : Sat.Laws F L := lawsSat
  have : Sliced.Laws F L := lawsSliced
  exact ⟨‹_›, lawsWit, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, lawsSliceOK, lawsStable, lawsTotal⟩

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
