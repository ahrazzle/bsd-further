/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.ST.ScoutBridge
import OAI.NumberTheory.BSD.RADCOM.ST.CycloLift
import OAI.NumberTheory.BSD.RADCOM.ST.ScoutDensity
import OAI.NumberTheory.BSD.RADCOM.ST.PNT
import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop

open OAI.NumberTheory.RankCircuits.XL.North OAI.NumberTheory.RankCircuits.XL.Seed

namespace OAI.NumberTheory.BSD.RADCOM
open Chebot

/--
Recover unrestricted prime counts from modularity's cyclic character
calculation. The auxiliary cyclotomic coordinate leaves at most one
uncontrolled lift in each fiber, while the fiber sizes are unbounded.
-/
public theorem logChebot : LogChebot := by
  classical
  have := swoop.2.1
  apply logChebot_of_scout
  intro G _ _ π lc surj g
  refine exact_density logDensity_pWeight (fun i N => ?_) g
  obtain ⟨H, _, _, τ, r, bad, ht, hs, hr, comm, size, unique, dark⟩ := cycloLift π lc surj N
  obtain ⟨m, w, lo, hw, le⟩ :=
    approximate (f := π ∘ fr) (t := τ ∘ fr) r hr bad
      (fun p => comm (fr p))
      unique
      (fun h hh => of_score _ h (Scout.score τ ht hs h (dark h hh)))
      i
  exact ⟨_, m, w, Nat.cast_lt.mpr size, lo, hw, le⟩

end OAI.NumberTheory.BSD.RADCOM
