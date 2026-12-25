/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Ambient.Score
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.RankCircuits.Sharp.Gates
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.IField
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Spin
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Sensors
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Crown

public section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Sharp Spectrum
open Sharp.Protocols

theorem fees [PrismAPI] [WAPI] (host : Hospitality) :
    (∃ K0, 10^12 ≤ K0 ∧ Uniform K0) ∧ Zeta.RH ℚ := by
  obtain ⟨K,_,_,_,i,lift⟩ := common_field
  have tc : NumberField.IsTotallyComplex K := tc_of_i i
  obtain ⟨k, pk, g⟩ := gates
  let D := k + 8 * lint K + k * lint K ^ 6
  let K0 := max (D * 100000000) (10^12)
  have pd : D ≤ K0 / 100000000 := (le_div_iff₀ (by norm_num)).2 (le_max_left ..)
  have supply (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (j : ∃ x : F, x^2 = -1) {d} (h : ConcertHost F d) :
      Score h.desk.setup K0 ∧ Zeta.RH ℚ := by
    have tf : NumberField.IsTotallyComplex F := tc_of_i j
    obtain ⟨ι⟩ := lift j
    have l : Laws h.desk.setup :=
      @Laws.mk _ _ _ _ _ h.estate.probing h.estate.grading h.estate.angular h.estate.sensors
    obtain ⟨r, p⟩ := g h.tripods _ l
    exact ⟨⟨l, r, Payload.packets pk pd (p ι).1 (fun u => (p u).1)⟩, (p ι).2⟩
  obtain ⟨h⟩ := host K i 1
  exact ⟨⟨K0,le_max_right .., fun F _ _ _ j _ x => (supply F j x).1⟩,(supply K i h).2⟩

end OAI.NumberTheory.EllipticRank.Casting
