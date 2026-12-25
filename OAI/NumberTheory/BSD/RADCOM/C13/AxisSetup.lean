/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Numeric
public import OAI.NumberTheory.BSD.RADCOM.C13.Translate
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Move.Calibrate
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Range
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform

/-!
# Setting up a translation along an aligned axis
-/

namespace OAI.NumberTheory.BSD.RADCOM.C13
open Translation Cube Mix Cones

private lemma axes {d} (hd : 0 < d) : PhaseV.Axes (Y d) :=
  ⟨Y_nonempty hd, Y_mod⟩

public theorem translate
    [OpenBank] [LoomTheory] [MarkerAPI] [PacketAPI] [DisplaceAPI] [Grade]
    [VMark.PECTheory] [Pen.Laws] [Match.Service] [CostTheory] [Amp.Service]
    [EvalTheory] [Vertical.Service] [PhaseRF.PushThm] [RFTransport] [JetLaw]
    [Coh.HJetAPI] [Coh.MarkerAPI] [VMark.JointTheory] [PhaseV.MaskTheory]
    : Translate where
  translates := by
    intro T _ _ _ W D _ _ _ _ _ _ Ps _ _ _ G i _ Q R K n M _ _ _ setup h cal aligned
    have k : 0 ≤ K := by
      obtain ⟨_, hv⟩ := h.primed (axes (Nat.succ_pos 0))
      exact hv.full.K_nonneg
    refine ⟨Trial.bound T.E K, Trial.one_le_bound .., ?_⟩
    intro j d hd
    obtain ⟨v, hv⟩ := h.primed (axes hd)
    obtain ⟨o, ho⟩ := aligned j color_va
    obtain ⟨V, hV⟩ :=
      Vertical.Service.exists_vertical i (va_notMem_Y d) hv.toActions hv.toMasks hv.ready
        (fun _ h => h.isRF)
        ho.valid
    have stock : Stock i Q R K M j o (d := d) v V (Q.push i.n) (v.push i) := {
      toSetup := setup
      pos := hd
      goodQ := h.good
      goodQ' := h.good.pushT i.n
      before := hv
      finalStage := {
        toValid := hv.toValid.push i
        toMasks := hv.toMasks.push hv.toValid i
        toCalibration := hv.toCalibration.push hv.toValid hv.toMasks (fun _ => setup.good) h.good i
        ready := by
          intro _ ha
          rw [PhaseV.push_phase]
          exact (hv.ready ha).push i
      }
      phase := fun _ => v.push_phase i _
      cal := cal
      renewal := ho
      vertical := hV
      push := by intros; rfl
    }
    obtain ⟨balance, q, model, hq⟩ :=
      OpenBank.exists_opened i Q R K M j o v V (Q.push i.n) (v.push i) stock
    intro w wp t
    obtain ⟨b, opened⟩ := hq wp t
    refine ⟨b, opened.vertical, ?_⟩
    intro p posts A Ap
    let x := Inputs.mk T W D Ps G i Q R K n M j o d v V (Q.push i.n) (v.push i) p
    let r := Trial.Route.mk x q w A t b wp Ap stock posts model balance opened
    exact r.joint k

end OAI.NumberTheory.BSD.RADCOM.C13
