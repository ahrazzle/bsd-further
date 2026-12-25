/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.PadSupply
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Distinguish
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RigGuard
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Step
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.FlatProof.Service
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.RepsDefs
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vertical

/-!
# Intermediate steps of BToC

* Stage: construct graded plane sequences, realizable. In centered
  system, with pads and vanishing unary energy.
* Vertical: construct partial plane limit.
* Horizontal: along Vertical, construct realization with agreement.
  When padded and vanishing unary, also get stronger Final and Padded.
* Seal: use agreement to complete plane law (no degree gain on
  tensor rectangles).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Filter Topology Sheet Diag

variable {β : Beta}

/-- vanishing unary energy at fixed probes -/
@[expose]
def Plane.Vanish
    {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    (u : Ultrafilter ℕ)
    {X : ℕ → C.Ob} (w : ∀ i, Plane β (X i))
    : Prop :=
  ∀ p : Unit → PProbe,
    Tendsto (fun i => (((w i).words.chart p).lat ((X i).word Unit).oneCol).energy) u (𝓝 0)

/-- Potentially with pad (if `central`). -/
@[expose]
def Plane.Realizable
    [UPTheory]
    {G : QGroup} {W T D : Coh} [W.Here] [T.Here] [D.Here]
    {ι : Type 1} {U : Ultrafilter ι} {Φ : CoreAction W G} {F : W.Strong T} {L : Joint U T D}
    {X : D.G.Ob} (w : Plane β X)
    (e : β.Euler (Fin 2)) (R : Rig F L Φ) (central : Prop)
    : Prop :=
  ∃ (r : Realize G F L PProbe),
    r.Sim w.words PProbe.translate β e.correction ∧ (central → r.Padded R X w.words.distinguish)

end OAI.NumberTheory.BSD.RADCOM.C11
