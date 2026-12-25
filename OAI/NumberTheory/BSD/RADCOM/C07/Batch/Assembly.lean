/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Carry
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rates
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Signal
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Subset
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Realize

/-!
# Batch service via Kit laws
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Kit Cones Eul

variable [FrameLaw] [Coh.MarkerAPI] [Pen.Laws] [VMark.PECTheory] [Coh.HJetAPI]
  [GramTheory] [VMark.TwoPair] [LoomTheory] [CostTheory] [PacketRF.Pricing] [SlotTheory]
  [PhaseV.MaskTheory]

private theorem done
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [W.RRegular P]
    (k : Kit T W P)
    : k.engine.Furnished k.K k.Y := by
  have runs := k.short.rounds k.extern
    (fun _ _ h => Kit.Active.timed (k := k) h) (fun _ _ h => Kit.Active.panel (k := k) h)
  refine ⟨runs.laws k.extern k.natural, ?_⟩
  intro _ _ _ _ _ t e l _ hv hm ht _ hl hs
  exact SignalAux.read (k := k) (a := ⟨t, e, l⟩) ⟨hv, .singleton ht, Finset.singleton_nonempty _⟩
    ⟨Finset.mem_singleton_self _, hl⟩ hm hs

public theorem batchService : BatchService where
  engine P _ K good Y hy tag := by
    let k : Kit _ _ P := ⟨K, good, Y, hy, tag⟩
    exact ⟨k.engine, done k⟩

end OAI.NumberTheory.BSD.RADCOM.Trials
