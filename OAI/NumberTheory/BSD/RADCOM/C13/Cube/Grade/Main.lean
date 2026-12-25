/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sow
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sprout
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Single
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Joint
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Energy
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Tensor
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Transfer
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck.Relay
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Base
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle

/-!
# Conservation on cubes from seeds
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation Calibration.Dawn

variable [EvalTheory]

namespace Scene

variable (s : Scene)

private theorem fromP_cal {X X₀} (h : s.A.gen.FlatCut X) (k : s.fromP X X₀)
    : Calibration.From s.m s.ta s.tw s.A.gen (s.o.J.gen.obj 0) s.g X X₀ where
  lex := h.toLexCut
  diag {a w} ha hw := by
    have := k ha hw HMat.Width.zero
    dsimp only at this
    rwa [zero_add] at this

variable [PhaseV.ProfileTheory] [VMark.JointTheory] [VMark.PECTheory] [Coh.MarkerAPI]
variable [Coh.HJetAPI] [Eul.GramTheory] [Pen.Laws]

private theorem to_cal
    {ε} (u : Tiling s ε)
    {p p'} (hp : ∀ k, s.fromP (p k) (s.profilePrefix (u.f k)))
    (good : Good s.m s.A s.H s.F s.ta s.tw s.B.nuLo ε ⟨u.n, p, p', u.q⟩)
    {τ e L Y}
    (safe : Safe s.B s.ta s.tw e L) (hy : s.fromP Y (s.cut τ e L)) (hflat : s.A.gen.FlatCut Y)
    : Cal s.m s.A s.ta s.tw (cutGram s.A.gen s.Q'.g) Y ε ⟨u.n, p, p', u.q⟩ := by
  have hm := s.panel.core
  have hgen : s.A.gen.IsMixed s.m.markers {va} (s.m.tail s.ta s.tw) :=
    ⟨hm.ex.gen, hm.linear.gen, hm.disjoint, hm.tail, hm.supp, hm.dom⟩
  have pk (k) := s.fromP_cal (good.lift k).left.flat (hp k)
  have cell (k) :=
    Calibration.transfer hgen s.marks s.axis.goodQ'.good_g s.relay.source_mixed s.relay.iso
      (s.fromP_cal hflat hy) (pk k) (pk (k + 1)) (s.qualified u k safe τ)
  exact ⟨fun k => (cell k).left_meet, fun ha hw i k _ => (cell k).cell ha hw i⟩

variable [TilingTheory] [PhaseRF.PushThm] [PhaseRF.KernelTheory] [PhaseRF.PrSlotTheory]

private theorem works : Stable s.s s.M s.o.J s.p s.B s.ta s.tw s.A s.F s.g := by
  -- At each scale the same partition calibrates every safe lifted cut.
  have cells (n : ℕ) :
      ∃ P, Good s.m s.A s.H s.F s.ta s.tw s.B.nuLo (rate n) P ∧
        ∀ ⦃τ e L Y⦄, Safe s.B s.ta s.tw e L → s.fromP Y (s.cut τ e L) → s.A.gen.FlatCut Y →
          Cal s.m s.A s.ta s.tw (cutGram s.A.gen s.Q'.g) Y (rate n) P := by
    obtain ⟨u⟩ := TilingTheory.tiles s (rate_pos n)
    obtain ⟨p, p', hp, good⟩ := s.partition u
    exact ⟨_, good, fun _ _ _ _ safe hy hf => s.to_cal u hp good safe hy hf⟩
  choose P good cal using cells
  have t := Conservation.tensor s.base
  have raw : RawSeq s.m s.F s.ta s.tw s.Cov s.B.nuLo P :=
    ⟨s.base.toAmbient, s.base.entry, fun n => t.raw (good n)⟩
  have out := raw.output
  refine ⟨⟨?_, primaryR s.base.toAmbient⟩, ?_⟩
  · intro S hs
    obtain ⟨_, r⟩ := raw.spectator hs
    exact r.strong r.output
  intro τ e L X Y safe hy lift
  have pair := s.base.pairing s.axis.goodQ' (s.axis.cal.gram rfl)
  exact raw.primary out s.base t pair good lift fun n => cal n safe hy lift.left.flat

end Scene

public theorem grade
    [TilingTheory] [PhaseRF.PushThm] [PhaseRF.KernelTheory] [Pen.Laws] [VMark.JointTheory]
    [VMark.PECTheory] [PhaseV.ProfileTheory] [Coh.MarkerAPI] [Coh.HJetAPI] [Eul.GramTheory]
    [PhaseRF.PrSlotTheory] : Grade where
  prepare := by
    intro _ x B ta tw axis gen ok bh bal ta_pos tw_pos
    have vt := axis.vertical
    obtain ⟨A, F, h⟩ :=
      DeckBuild.full x.M ok.spread ⟨vt.mixed B B.mass, vt.bun ..⟩
    have cmp : ((x.s.vertical B B.mass).gen.prod x.o.J.gen).Iso
        (x.V.pen B B.mass).gen (x.V.cmp B B.mass) := by
      rw [gen]; exact vt.cmp_iso ..
    obtain ⟨g, relay⟩ := h.relay axis.finalStage.toActions axis.renewal.valid.neutral B cmp
      (fun {_ _} => vt.cmp_id B B.mass) ta_pos tw_pos
    have panel := h.panel bal axis.pos ta_pos tw_pos
    refine ⟨_, F, g, h.deck bal, panel, relay, ?_⟩
    exact Scene.works ⟨x, B, ta, tw, _, _, g, axis, ok, ta_pos, tw_pos, bh, panel, relay⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
