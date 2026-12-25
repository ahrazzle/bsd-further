/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Paired
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Link
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Second
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLim
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.MapsHN
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open Join OAI.NumberTheory.HeckeWeil.AR Filter OAI.NumberTheory.ShaFiniteness
open scoped Topology ENNReal

/-- Conclusions on specified cuts of a pairing. -/
structure Pairing.Transfers
    {L R : Type*} [RankLat L] [RankLat R] [FTh L] [FTh R]
    (p : Pairing L R) (h : L → ℝ≥0∞) (h' : R → ℝ≥0∞) (δ : SectorData L) (δ' : SectorData R)
    : Prop where
  good : GoodCost h'
  cost : p.TransfersCost h h'
  sectors (q F s) : p.TransfersLocal h (δ q F s) (δ' q F s)

/-- Trial induced by a map between arithmetic registers. -/
abbrev liftTrial
    [FlagTheory.{1}]
    {ι κ : Type} (l : Filter ι) (k : ι → κ)
    {K : κ → NF} (A B : ∀ n, Arith.{1} (Tape.weight (K n))) (G : ∀ n, (A n).X → (B n).X)
    (Λ : ι → ℝ) (C : ∀ i, (B (k i)).L)
    : Trial l k where
  L n := (A n).L
  R n := (B n).L
  G n := Find.canonLift (G n)
  C := C
  scale := Λ

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
