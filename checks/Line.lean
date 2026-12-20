module
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

open OAI.NumberTheory.Transcendence
open Tensor Schanuel.TensorPrice

example (laws : ∀ {K S : Type} [Field K], (K →+* ℂ) → ∀ p : Price K S, WireGeometry.WireLaws p.d) :
    ∃ p : Price ℚ (EuclideanSpace ℝ (Fin 1)), p.d = dist := by
  let := @OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates laws
  exact Laws.line

#print axioms OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates
#print axioms OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.line
