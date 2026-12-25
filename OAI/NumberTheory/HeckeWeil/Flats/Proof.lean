/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Frame
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.HeckeWeil.Flats.Barrier
import OAI.NumberTheory.HeckeWeil.Flats.Diag.Close
import OAI.NumberTheory.HeckeWeil.Flats.Press.Iteration
import OAI.NumberTheory.HeckeWeil.Flats.Press.Finale
import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Result
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Euc

/-- A Euclidean wire price in each positive dimension. -/
public theorem flat (k : ℕ) (hk : 1 ≤ k) : Flat k := by
  let := Laws.hwAssembled
  induction k, hk using Nat.le_induction with
  | base => exact Laws.line
  | succ k hk flat =>
    by_contra fail
    -- Only the compression, radix and box bounds require a large scale.
    obtain ⟨c, e, ⟨compressed, radix⟩, boxes⟩ :=
      (((Press.Tune.compressed k fail).and (Speed.Assemble.large k)).and
        (Speed.Box.boxes hk fail)).exists_scale hk
    exact Barrier.no_trip c (e.symm ▸ flat)
      (Diag.diagonal c (Press.feedback compressed (Scale.deploy c))
        (Speed.Assemble.speed radix boxes))

end OAI.NumberTheory.HeckeWeil.Flats
