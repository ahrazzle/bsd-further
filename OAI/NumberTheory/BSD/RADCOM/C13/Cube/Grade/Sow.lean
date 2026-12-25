/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Main
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Scene
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Form
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Over
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Range
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Base
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Basic

/-!
# Calibrated seeds on the marker-only system
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

open Calibration.Dawn Cones

namespace Scene

variable (s : Scene)

variable {ε} (u : Tiling s ε) (k : ℕ) {e L} (safe : Safe s.B s.ta s.tw e L)

private abbrev bank (safe : Safe s.B s.ta s.tw e L) : Bank where
  T := s.T
  W := s.D
  Ps := s.Ps
  G := s.G
  y := Y s.d
  K := s.K
  v := s.s
  Y := s.Q'
  good _ := s.axis.good
  valid := s.axis.finalStage.toValid
  masks := s.axis.finalStage.toMasks
  tests := s.axis.goodQ'
  cal := s.axis.finalStage.toCalibration
  B := s.B
  w := s.B.mass
  f := u.f k
  g := u.f (k + 1)
  le := u.mono k.le_succ
  le_top := (u.test _).le
  e := e
  L := L
  nonneg := safe.pos.le
  slope := safe.slope

variable (τ : ℕ → s.T.E.dyadic)

private abbrev tgt : Target (s.bank u k safe) where
  z := zs s.p
  p := offset s.p τ
  room := room s.p
  valid := offset_valid s.ok.spread _
  signed _ _ := SignedTag.plus _

include safe in
public theorem qualified [Pen.Laws] [PhaseV.ProfileTheory] [VMark.JointTheory]
    [VMark.PECTheory] [Coh.MarkerAPI] [Coh.HJetAPI] [Eul.GramTheory]
    : Calibration.Calibrated s.P s.Q'.g s.m s.ta s.tw (s.cut τ e L) (s.profilePrefix (u.f k))
      (s.profilePrefix (u.f (k + 1))) ε (quat (u.q k)) := by
  let x := s.tgt u k safe τ
  let D := tail s.p s.ta s.tw
  have law := x.form
  have hd : D ⊆ x.F.dom := x.dom.symm ▸ safe.event_tail s.ok.spread τ
  refine ⟨law.pixel.over hd, ?_⟩
  intro a w ha hw i
  let b := s.m.diag a w
  have spot : x.Spot b := by
    refine ⟨?_, safe.legal s.ok.spread τ (fun j => (ha j).le) (fun j => (hw j).le)⟩
    rw [show x.axes = s.m.markers from (marks_markers s.p).symm]
    exact diag_dp s.ok.spread (fun j => s.ta_pos.trans (ha j)) (fun j => s.tw_pos.trans (hw j))
  have pair : x.Pair (s.m.Y i) (s.m.Z i) := ⟨y_mem i, mate_y s.p i⟩
  have fine : (x.F.over D).Fine :=
    ⟨s.relay.source_mixed.ex, s.relay.source_mixed.linear, mixedDom.nonempty ..⟩
  have y : (s.bank u k safe).Y.g.Valid := s.axis.goodQ'.good_g.toValid

  change CellCal _ _ _ _ _ _ (x.rank b)
    (Calibration.gram (x.F.over D) (s.bank u k safe).Y.g x.X x.l x.r b)
    (Calibration.layer (x.F.over D) (s.bank u k safe).Y.g x.l x.r b)
  rw [Calibration.gram_over hd law.fine fine y law.pixel,
    Calibration.layer_over hd law.fine fine y law.pixel.left law.pixel.right]
  have hm : s.m.Z i % 8 = 0 := by
    change (8 * _) % 8 = 0
    simp
  exact x.cell spot pair (s.marks.diagonal_diag_Y a w i) (s.marks.diagonal_diag_Z a w i)
    hm ⟨_, fun _ => rfl⟩ (u.close k).2

end Scene

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
