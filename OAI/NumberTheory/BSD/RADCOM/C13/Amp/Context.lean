/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.AmpDefs
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle

/-!
# Joint cuts for amplification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

/-- Combined hypotheses for amplification. -/
structure Context (M : Marks d) (B : Pen T W.C) (ta tw : ℚ) (ν ρ : ℝ) (N : HMat ℕ → W.G.Cut) : Prop
    extends Background M B ta tw ν ρ where
  joint : Joint M B ta tw N
  conservedN : Conserved M ta tw (B.cutDeg N)

lemma Joint.reg (h : Joint M B ta tw N) (bun : B.Bun) : B.RegCut N := by
  induction h with
  | full => exact bun.regCut_full
  | step _ y ih => exact ih.inf y.reg

namespace Context

variable (h : Context M B ta tw ν ρ N)
include h

lemma reg : B.RegCut N := h.joint.reg h.bun

lemma lex : B.gen.LexCut N :=
  Joint.rec (motive := fun X _ => B.gen.LexCut X) B.gen.lexCut_full
    (fun _ y ih => ih.inf y.flat.toLexCut) h.joint

lemma ex : B.gen.Ex := h.toEx.gen

lemma free : M.free ⊆ B.supp := h.supp ▸ M.free_subset_all

lemma free_slice {A} (ha : A ∈ B.dom) : (B.slice M.free A).dom = Pen.all M.free := by
  ext u
  change (u.Width _ ∧ u+A ∈ B.dom) ↔ u.Width M.free
  rw [h.dom_eq] at ha ⊢
  rw [and_iff_left_iff_imp, add_comm]
  exact mixedDom.add_free ha h.marks.disjoint

variable {a w : Fin d → ℚ} (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)
include ha hw

lemma diag : M.diag a w ∈ B.dom := h.dom_eq.ge (h.marks.diag_mem ha hw)

lemma center (t) : M.center a w t ∈ B.dom := h.dom_eq.ge (h.marks.center_mem ha hw t)

lemma put_diag : (W.slope (B.obj (M.diag a w))).put 0 = 0 := by simpa using h.put ha hw 0

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp
