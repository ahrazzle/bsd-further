module
import OAI.NumberTheory.HeckeWeil.Flats.Proof
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import Lean.Util.CollectAxioms

namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

-- State the conclusion independently of Euc.Flat and use the assembled proof.
example (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : Price ℚ (EuclideanSpace ℝ (Fin k)), p.d = dist :=
  flat k hk

open Lean in
run_cmd do
  for thm in [``flat, ``Laws.line] do
    let used ← collectAxioms thm
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {thm}"
    logInfo m!"{thm} uses {used}"

end OAI.NumberTheory.HeckeWeil.Flats
