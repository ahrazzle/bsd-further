/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Stage
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Service
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Seed
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.JointTheory
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Synthesis
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.InputProof

namespace OAI.NumberTheory.BSD.RADCOM.C06

public theorem stage
    [Sheet.UPTheory] [Coh.NSatTheory] [LitMult.Arithmetic] [Transfer.Service]
    [PacketRF.VMarkSeed] [Paired.Theory] [SplittingTheory]
    [SF.JointTheory] [Pen.Laws] [Pen.WordService]
    : Stage where
  build T _ _ _ W P _ _ _ _ _ _ _ sep input := by
    obtain ⟨_, sep⟩ := sep
    have := C05.couplingInput T
    have := Coh.NSatTheory.sat W
    have := SplittingTheory.splitting W
    constructor
    · refine Ori.tests_of_anchors _ _ (Ori.anchors_of_seed _ _ ?_)
      refine Paired.Theory.seed T W P (fun h => (input h).1) ?_
      intro h y _ hy
      obtain ⟨good, K, q, hK, hq⟩ := input h
      obtain ⟨a, m, f, mk⟩ := Transfer.Service.lift T good sep hq .M y hy
      exact ⟨K, a.vmark y m, hK, f.vmark_strong mk⟩
    · obtain ⟨good, K, q, hK, hq⟩ := input .E
      exact ⟨K, hK, fun s _ => Transfer.Service.lift T good sep hq .E s⟩

end OAI.NumberTheory.BSD.RADCOM.C06
