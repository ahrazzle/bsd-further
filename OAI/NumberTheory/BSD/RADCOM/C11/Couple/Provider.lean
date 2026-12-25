/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatProvider
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Assign.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Match
import OAI.NumberTheory.BSD.RADCOM.C11.XY.Anchor
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecProvider
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.APIPf
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Initial
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Finish
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Upgrade
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.SelMoment

/-!
# Existence of the word families

Combining unary interpolation with the transverse upgrade and
extension to all words.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC GrAssign AG AG.Space

public theorem exists_opStep
    [CodeFacts] [PathFacts] [UPTheory]
    {u : Ultrafilter ℕ} {C D : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB] [D.Ab] [D.Tensor]
    [D.Rectangle] [D.Biexact] [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB]
    [D.Compatible KB] [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
    {F : (UP u (fun _ => C)).Map D}
    [F.Total] [F.PP] [F.Sym] [F.LengthPreserving] [F.Linear KB]
    {β : Beta} {S : Finset TBin} [Nonempty S]
    {s : ℕ → Sample C β} {P : ∀ n, PiData (s n).W} {w : Step F β} {L : Label w.l.tgt.End GVal}
    (hs : Sample.ValidSeq u S s) (hw : w.Valid s)
    (hp : PiData.ValidSeq u S s P) (hl : GradeStep S s w L)
    : ∃ A p Q, OpStep S s w L A p Q := by
  obtain ⟨A, ha, d⟩ := Assign.exists_assign hs hw hp hl
  have pv n := (hp.valid n).plane
  have law n := (hw.seq.plane.stage n).law
  -- Interpolate on the letter assignment. Its determinant moment is zero.
  let sel := L.gradeSel S
  have h : XY.Sharp A.letter (fun n => (P n).point) sel (fun t => t.val) :=
    ⟨⟨ha.setup_letter, d⟩, hl.coupled.sel_det⟩
  obtain ⟨b, hb⟩ := XY.exists_long _ ha.setup_letter.symm
  obtain ⟨Q, minim, norm, transfer, predict⟩ := XY.anchor_gauge (U := h.U) (h.grid hb)
  have c (p) (hc : sel.Commutes p) (hk : A.letter.Keeps p) : Q.Comm p :=
    transfer p (h.transfer_U hb p hc hk)
  have comm E : Q.Comm (L.event E) := c _ (fun _ => L.event_commute ..) (ha.keeps_letter E)
  have pred : h.Predicts b Q := fun i a n hn => predict i a n hn (hb.one_le.trans hn)
  have m (v) := h.matched hb pred (fun t => c _ (sel.commutes_event t)
    (ha.setup_letter.keeps t)) (w := v)
  have read : Q.ReadLetter w.cen := by
    refine ⟨hw.cen, hw.scalars_cen, minim, norm, fun p a v hv hz => ?_⟩
    exact (hw.cen.transverse p).reading ha.setup_letter
      (fun _ => comm _)
      (fun _ => hl.coupled.letter_integral p _)
      (m v hv)
      (fun _ _ _ ht h =>
        ha.letter_transverse hw hl
          (fun n => (pv n).fine (law n))
          (fun n => (pv n).integral_point (law n))
          comm (m v hv) a ht h hz)
      d minim.reflects hv
  obtain ⟨R, xr, rich⟩ := read.extend
  choose p xp valid int using fun n => (pv n).extend (law n)
  exact ⟨A, p, R, ha.opStep hl xp xr m hw valid int rich⟩

end OAI.NumberTheory.BSD.RADCOM.C11
