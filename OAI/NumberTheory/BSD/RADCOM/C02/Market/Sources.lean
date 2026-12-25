/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Supply
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.NumberTheory.RankCircuits.Sharp.Gates
import OAI.NumberTheory.RankCircuits.Spindle.Prism
import OAI.NumberTheory.RankCircuits.W.Rules

open OAI.NumberTheory.RankCircuits Real NumberField
open Sharp Protocols

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

public theorem prism : PrismAPI := OAI.NumberTheory.RankCircuits.prismAPI
public theorem wapi [PrismAPI] : Spectrum.WAPI := Spectrum.wapi_of_prism

public theorem supplied [PrismAPI] [Spectrum.WAPI] : Supplied := by
  obtain ⟨C, c, produce⟩ := gates
  refine ⟨C, c, ?_⟩
  intro K _ _ _ S t P laws
  obtain ⟨r, p⟩ := produce t P laws
  refine ⟨r, ?_⟩
  intro F _ _ _ _ ι
  have payload := (p ι).1
  refine ⟨HR.rad F, ?_⟩
  intro b narrow m pos w hw B ne small g hg
  have wide : HR.rad F ≤ exp w := hw.trans (by linarith [add_one_le_exp w])
  obtain ⟨x, tag, uses, e, bound⟩ := payload b narrow m pos w wide B ne small g hg
  refine ⟨x, tag, uses, e, bound.trans ?_⟩
  have := b.mu_pos
  unfold load
  gcongr 5
  nlinarith only [(disc m).2, rdLog_nonneg F]

end OAI.NumberTheory.BSD.RADCOM.Rostrum
