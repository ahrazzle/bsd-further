/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.JointService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Center
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Joint conservation
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open QMat (unitRow)

variable
  {T : Tower} {W : Coh} [W.Linear KB]
  {d : ℕ} {M : Marks d} {A H B : Pen T W.C} {L X Y : HMat ℕ → W.G.Cut} {ta tw : ℚ}
  {a w t : Fin d → ℚ} {i : Fin d} {b Q x y : HMat ℕ} {ν : ℝ} {P : ℕ → Partition W}

namespace Run
variable (h : Run M B ta tw)
include h

theorem inf_conserved
    (hX : Lex B X) (hY : Lex B Y) (cX : Amp.Conserved M ta tw (B.cutDeg X))
    (cY : Amp.Conserved M ta tw (B.cutDeg Y))
    : Amp.Conserved M ta tw (B.cutDeg (X ⊓ Y)) := by
  intro a w ha hw
  refine h.constant (hX.inf hY) ha hw (h.lead_nonneg (hX.inf hY) ha hw ?_)
  refine ⟨B.cutDeg X (M.diag a w) + B.cutDeg Y (M.diag a w) - W.d (B.obj (M.diag a w)), fun t => ?_⟩
  have hb := h.center ha hw t
  rw [← cX ha hw t, ← cY ha hw t, sub_le_iff_le_add]
  exact (W.supermod (hX.reg hb) (hY.reg hb)).trans
    (add_le_add le_rfl
      (h.engine.interval.put ((hX.reg hb).sup (hY.reg hb)) (h.put ha hw t)
        |>.trans (h.conserved ha hw t).le))

theorem joint {N} (hn : Amp.Joint M B ta tw N) : Amp.Conserved M ta tw (B.cutDeg N) := by
  suffices Lex B N ∧ Amp.Conserved M ta tw (B.cutDeg N) from fun {_ _} ha => this.2 ha
  induction hn with
  | full => exact ⟨h.engine.rule.full.lex, h.full_conserved⟩
  | step _ y ih =>
    have hy : Flat B _ := ⟨y.reg, y.flat⟩
    exact ⟨ih.1.inf hy.lex, h.inf_conserved ih.1 hy.lex ih.2 y.conserved⟩

end Run

public theorem RawSeq.strong
    [Pen.Steps] [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat]
    (h : RawSeq M B ta tw Q ν P) (k : EnergyOutput M B ν P) :
    Strong M B ta tw ν :=
  ⟨h.toAmbient, k.energy, (k.run h.toAmbient).joint⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
