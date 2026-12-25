/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Book
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arena

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Sheet

variable {S : Scene} {K : Type} [Field K] [NumberField K] {B : XCfg.Costs S K}
variable {p : Nat.Primes} {v : FinEmb K p}

/-- On every configuration with arbitrary prior tests, a quadratic
readout prices nearly as high as a full readout, when certified by
a well-scored slot substitution earning nearly the full cap. -/
structure Bank (A : XArena B v) : Prop where
  earn
    {C : Frame S} {F : Fleet} {I G : Type} [Fintype I]
    {J : Stencil C F G} {L : Desk C I G} (good : J.Good) (fit : J.Fits L)
    {α : Type} [Finite α] [Nonempty α] {c : XCfg S K α} {ts} (g : XValid c ts)
    {f : I → α → Cp p} (held : ∀ i, c.Holds (S.core 0) (f i))
    (unit : ∀ i k, ‖f i k‖ ≤ 1) :
    A.cost c (ts + Full L f) + J.credit ≤ A.cost c (ts + Ask J L f) + L.cap

end OAI.NumberTheory.EllipticRank.Apex
