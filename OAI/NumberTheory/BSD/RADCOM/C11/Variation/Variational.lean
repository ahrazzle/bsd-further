/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Pipeline
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
import OAI.NumberTheory.BSD.RADCOM.C05.EI.AdvancedProof
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Compare
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Threshold
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellEnergy

/-! Conclusion of the variation theorem in a cell. -/

namespace OAI.NumberTheory.BSD.RADCOM.Variation
universe u

public theorem variational (kb : KnotTheorem.{u}) : Variational.{u} := by
  intro L D _ _ _ c β e hb hf he hd
  exact ⟨
    Deg.ThresholdBound.eiGood (Cell.threshold kb hb hf he hd) (hb.system hf) (β.qe_symm he),
    fun _ => Cell.compare kb hb hf hd
  ⟩

end OAI.NumberTheory.BSD.RADCOM.Variation
