/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Arithmetic

import OAI.NumberTheory.EllipticRank.Production
import OAI.NumberTheory.EllipticRank.Desk.Premium
import OAI.NumberTheory.EllipticRank.Down.Test
import OAI.NumberTheory.RankCircuits.SQ.Endgame.Close
import OAI.NumberTheory.RankCircuits.SQ.VF.Close
import OAI.NumberTheory.RankCircuits.VF.Forge.Solver
import OAI.NumberTheory.RankCircuits.MW.Breeze.Coupons
import OAI.NumberTheory.EllipticRank.Oscillator.Completion
import OAI.NumberTheory.RankCircuits.Tunnel.Stand

namespace OAI.NumberTheory.EllipticRank
open OAI.NumberTheory.RankCircuits

public theorem arithmetic : Arithmetic := by
  obtain ⟨rh, setup⟩ := production Desk.luxury
  have := SQ.Eng.engine
  have := SQ.vfSweep
  have := VF.Forge.solver
  have := Tunnel.stood
  exact Down.arithmetic rh setup (fun h => Down.activate h) MW.Breeze.coupons

end OAI.NumberTheory.EllipticRank
