/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Assembly
public import OAI.NumberTheory.RankCircuits.XL.EC.Turn
public import OAI.NumberTheory.RankCircuits.XL.Seed.Auxiliary
public import OAI.NumberTheory.RankCircuits.XL.Seed.Bloom

public section
namespace OAI.NumberTheory.RankCircuits.XL.Assembly

/-- Modularity from the Artin input. -/
theorem modularity_of_might : Seed.Might → Modularity := by
  intro h
  have : Gal.TW := Seed.auxiliary
  have : EC.Spinnaker := EC.spinnaker
  have : Seed.Octagon := Seed.octagon
  exact combine

end OAI.NumberTheory.RankCircuits.XL.Assembly
