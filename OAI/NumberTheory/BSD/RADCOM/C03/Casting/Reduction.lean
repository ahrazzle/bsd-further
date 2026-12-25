/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Service
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Assembly
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.PrintPower
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FreshProof

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

public theorem theory [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]
    [Carpet.RealizationTheory] : Theory where
  cast S h := by
    obtain ⟨U, P, D, pat⟩ := exists_pattern S h
    obtain ⟨W, strict, metric, dense, trimmed, free, compat, ⟨p⟩⟩ := D.printExists S.pos
    obtain ⟨lin⟩ := p.hasLinear
    exact ⟨
      W,
      { free := free, toTiltCompat := (Coh.InfPlaces.of_infinite p.place p.coprime).tiltCompat },
      lin,
      p.place,
      dense,
      trimmed,
      p.scaled,
      p.weight,
      p.coprime,
      p.supply pat
    ⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
