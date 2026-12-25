/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Stage
public import OAI.NumberTheory.BSD.RADCOM.C13.Translate

namespace OAI.NumberTheory.BSD.RADCOM.C13
open Mix

public theorem stage
    [Construction] [Coh.HorizontalAPI] [EnergyService] [TransferAPI] [Translate]
    : Stage where
  exists_mix i _ Q R K _ A h p a := by
    obtain ⟨M, hc, lanes⟩ := Construction.extend A a.1
    obtain ⟨aux, cal, aligned⟩ := a.2 M lanes
    have he := M.energy_of_aux aux
    have ht := TransferAPI.transfer M h.sat
    exact ⟨M, hc, he, ht, Translate.translates i Q R K M h p cal aligned⟩

end OAI.NumberTheory.BSD.RADCOM.C13
