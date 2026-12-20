module
import OAI.NumberTheory.HeckeWeil.Flats.Induction
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

namespace OAI.NumberTheory.HeckeWeil.Flats
open OAI.NumberTheory.Transcendence
open Schanuel.TensorPrice

theorem fromLine [Press.FeedbackAPI] [SpeedAPI] [DiagonalAPI] [BarrierAPI]
    (laws : ∀ {K S : Type} [Field K], (K →+* ℂ) → ∀ p : Price K S,
      Tensor.WireGeometry.WireLaws p.d) : API := by
  let := @OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates laws
  exact inductionAPI Laws.line

#print axioms fromLine
#print axioms inductionAPI
#print axioms Laws.line
end OAI.NumberTheory.HeckeWeil.Flats
