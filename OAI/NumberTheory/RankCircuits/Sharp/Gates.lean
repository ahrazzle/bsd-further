/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Payload
public import OAI.NumberTheory.RankCircuits.Sharp.Tripods
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.NumberTheory.RankCircuits.Sharp.Test.Transmission
import OAI.NumberTheory.RankCircuits.Sharp.Realize.Console
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Complete
import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Rebate
import OAI.NumberTheory.RankCircuits.W.Layers
import OAI.NumberTheory.RankCircuits.Analytic.DES.Response
import OAI.NumberTheory.RankCircuits.Analytic.Gaussian
import OAI.NumberTheory.RankCircuits.Place.Split
import OAI.NumberTheory.RankCircuits.DeskTheory.Soil
import OAI.NumberTheory.RankCircuits.DeskTheory.Graft
import OAI.NumberTheory.RankCircuits.W.Rules
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Proof Protocols NumberField

/-- A single cost bound supplies the packets and the calibration used in both rank arguments. -/
public theorem gates [PrismAPI] [Spectrum.WAPI] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
        {S : Scene}, Tripods S → ∀ P : Setup F S, Laws P → Harvest P ∧
          ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
            (ι : K →+* F), Payload P ι C ∧ Zeta.RH ℚ := by
  have games : ConsoleSupply := by
    intro F _ _ S T P _ K _ _ _
    exact Console.supply K T P
  obtain ⟨C, c, g⟩ := transmission Tint.encoderLocal Encoder.digitSupply Encoder.layouts games
  have pc := Studio.cutRate_pos C c
  refine ⟨paint (Studio.cutRate C c) + 1, by unfold paint; linarith, ?_⟩
  intro F _ _ _ S t P laws
  have r : Harvest P := {
    high := fun _ _ s _ t => Fieldwork.high Zeta.basic s t
    highSub := Fieldwork.highSub Zeta.basic
    low := fun _ _ s _ t _ h => Fieldwork.low Zeta.basic s t h
  }
  obtain ⟨p, _, v, ρ, h⟩ := pad_exists_split F 0
  have ga := GScan.gaussian_of_place P ⟨p, v⟩ ρ h
  have rebate : Analytic.Rebates P := WPrism.rebates
  have de := DES.destruction P
  refine ⟨r, ?_⟩
  intro K _ _ _ _ ι
  have studio : Studio P ι C := ⟨c, g F S t P laws ι⟩
  exact ⟨studio.cut.payload pc le_rfl, studio.calibrate.2⟩

end OAI.NumberTheory.RankCircuits.Sharp
