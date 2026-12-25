/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.SeedProof
public import OAI.NumberTheory.BSD.RADCOM.C13.Reference
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.QInc
import OAI.NumberTheory.BSD.RADCOM.Mix.Joint
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation

/-! # Calibration of extensions of the chosen lanes -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open C12 C12.Axes
open scoped RealInnerProductSpace

variable {T : Tower} {W : Coh} {a : ℕ}
  [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB] {desk : Desk T W}

/-- Pure auxiliary frames realize the assigned vectors. -/
def Realizes (M : Mix T W a) (H : Oven T W PUnit) (d : desk.Realization) (o : Fin a → d.L) : Prop :=
  ∀ ⦃b : Frame a⦄, b.mark = ∅ → Exhibits H d o (M.pen b) (row a)

variable [T.Laws] [Pen.Laws] [Eul.GramTheory]
  {H : Oven T W PUnit} {d : desk.Realization} {o : Fin a → d.L} {M : Mix T W a} [M.Laws]

theorem Realizes.calibrated (h : M.Realizes H d o) (ho : Ortho o) :
    M.Calibrated desk.Y.c where
  neutral hm := (h hm).diag.neutral
  rank hm _ hu := ((h hm).diag.family.r hu).trans (h hm).diag.rk
  gram {b} hm := by
    have val (i) : d.vec (M.pen b) i = eval o (fun j => b.qinc i j) := by
      by_cases hi : i ∈ b.aux
      · rw [(h hm).value i (by rwa [M.supp_aux hm])]
        congr 1
        obtain ⟨l, hl, j, rfl⟩ := mem_μsupp.mp hi
        funext k
        rw [row_μ, b.qinc_μ hl, Pi.single_apply]
        simp only [eq_comm]
      · rw [d.off (h hm).diag (by rwa [M.supp_aux hm])]
        simp [eval, b.rows_qinc.eq_zero hi]
    apply HMat.ext
    apply QMat.ext
    intro i j
    change desk.hg (M.pen b) i j = _
    simp only [← d.gram (h hm).diag, val, ho.eval_pair, HMat.mat_cov, QMat.mul_apply_fintype,
      QMat.adj_apply]

theorem Realizes.auxEnergy (h : M.Realizes H d o) (hc : M.Calibrated desk.Y.c) : M.AuxEnergy where
  rank hq hm := hc.rank hm (hq.mem M)
  semi {b} _ hq hm := by
    have hs := (h hm).diag.semi_E (h hm).axis (hq.mem M)
    rw [Desk.hg, hc.gram hm] at hs
    rw [hq.inner_gram_eq hm (fun i _ j _ => b.re_cov_qinc i j)]
    exact hs

variable [M.Linear] [H.Laws]

theorem realizes_of_lanes (hh : Hot desk.Y H)
    (h : ∀ l, Exhibits H d o (M.pen ⟨∅, {l}⟩) (row a)) : M.Realizes H d o := by
  rintro ⟨i, s⟩ hm
  change i = ∅ at hm
  subst i
  induction s using Finset.induction with
  | empty => exact Exhibits.of_one hh M.isOne
  | @insert l s hl ih =>
    have hd : (Frame.mk ∅ {l}).Apart ⟨∅, s⟩ := by simp [Frame.apart_iff, hl]
    have e : Frame.mk ∅ {l} ⊔ ⟨∅, s⟩ = ⟨∅, insert l s⟩ := Frame.ext (by simp) (by simp)
    rw [← e]
    exact (h l).joint ih (M.joint hd) (M.family (by simp))

end OAI.NumberTheory.BSD.RADCOM.Mix
