/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Signature
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Transport
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.ChartTheory
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeReplacement
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.RawProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TiltProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BundleProof
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Component
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FractionProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.CutProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.ArrowProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FormComplete

/-! Limit construction service. -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Core] {V : Coh}

abbrev Ultra.core (L : Ultra U W V) [V.Strict] [V.Metric] [V.G.FreeShape] : V.Core where
  free := inferInstance
  toTiltCompat := L.tiltCompat

namespace Limit

variable [FreeUl U] [V.Core]
theorem complete (L : Ultra U W V) : Complete L := by
  have := L.bundleLaws
  have := Ultra.fractionLaws (L := L)
  have := Ultra.cutLaws (L := L)
  have := Ultra.ArrowProofs.laws (L := L)
  have := Ultra.PlaceProofs.laws (L := L)
  have := L.formComplete
  exact { formComplete := this, torComplete := V.torComplete }

omit [UPTheory] in
public theorem theory [Envelope.Available] [FreeReplacement] : Theory.{u} where
  complete := complete
  exists_limit U _ W _ := by
    obtain ⟨V, _, _, _, ⟨L⟩⟩ := Ultra.exists_ultra U W
    have := L.core
    exact ⟨V, this, ⟨{ complete L with toUltra := L }⟩⟩

end Limit
end OAI.NumberTheory.BSD.RADCOM.Coh
