/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Desk
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I I' : Type} [Finite I] [Finite I']

/-- Swap PD blocks. -/
lemma pd_swap {A : HMat I} {M : QMat I I'} {B : HMat I'}
    (h : (A.block M B).PosDef) : (B.block M.adj A).PosDef := by
  have := h.select (Equiv.sumComm I' I).injective
  rwa [show (A.block M B).select (Equiv.sumComm I' I) = B.block M.adj A by hblock] at this

/-- PD criterion in both directions, packaged as equivalence. -/
lemma pd_dual (A : HMat I) (M : QMat I I') (B : HMat I') :
    A.PosDef ∧ (B - A⁻¹.pull M).PosDef ↔
      B.PosDef ∧ (A - B⁻¹.pull M.adj).PosDef := by
  change (A.PosDef ∧ (A.schur M B).PosDef) ↔
      (B.PosDef ∧ (B.schur M.adj A).PosDef)
  rw [← HMat.posDef_block_iff, ← HMat.posDef_block_iff]
  exact ⟨pd_swap, fun h => by simpa using pd_swap h⟩

namespace Pins

variable {P : Pins I} {X Y : HMat I} (R : Pins I)

/-- Precision criterion. -/
lemma legal_iff_precision :
    P.Legal X ↔ X.PosDef ∧ (P.base - X⁻¹).PosDef := by
  rw [legal_iff, floor]
  have := pd_dual P.base (1 : QMat I I) X
  rw [show (1 : QMat I I).adj = 1 by simp] at this
  rw [show X⁻¹.pull 1 = X⁻¹ by apply HMat.ext; simp only [qmat_simp],
      show P.base⁻¹.pull 1 = P.base⁻¹ by apply HMat.ext; simp only [qmat_simp]] at this
  exact this

/-- Positivity after removing a precision contribution. -/
lemma precision_sub_iff {A : HMat I} :
    (A - R.mat.cov).PosDef ↔ A.PosDef ∧ (R.res A⁻¹).PosDef := by
  rw [res, pd_dual, and_iff_right HMat.posDef_one]
  rw [show (1 : HMat R.J)⁻¹.pull R.mat.adj = R.mat.cov by
    have h1 : (1 : HMat R.J)⁻¹.mat = 1 := by
      simpa [qmat_simp] using (HMat.posDef_one (ι := R.J)).mul_inv
    apply HMat.ext; simp only [qmat_simp, h1]]

lemma precision_sub_pos (h : X.PosDef) (hR : (R.res X).PosDef) :
    (X⁻¹ - R.mat.cov).PosDef :=
  R.precision_sub_iff.mpr ⟨h.inv, h.inv_inv.symm ▸ hR⟩

lemma precision_add_pos (h : Y.PosDef) : (Y⁻¹ + R.mat.cov).PosDef :=
  h.inv.of_le (le_add_of_nonneg_right (QMat.cov_nonneg _))

lemma after_pos (h : X.PosDef) (hR : (R.res X).PosDef) :
    (R.after X).PosDef :=
  (R.precision_sub_pos h hR).inv

lemma before_pos (h : Y.PosDef) : (R.before Y).PosDef :=
  (R.precision_add_pos h).inv

lemma precision_after (h : X.PosDef) (hR : (R.res X).PosDef) :
    (R.after X)⁻¹ = X⁻¹ - R.mat.cov :=
  (R.precision_sub_pos h hR).inv_inv

lemma precision_before (h : Y.PosDef) :
    (R.before Y)⁻¹ = Y⁻¹ + R.mat.cov :=
  (R.precision_add_pos h).inv_inv

lemma before_after (h : X.PosDef) (hR : (R.res X).PosDef) :
    R.before (R.after X) = X := by
  rw [before, R.precision_after h hR, sub_add_cancel, h.inv_inv]

lemma after_before (h : Y.PosDef) :
    R.after (R.before Y) = Y := by
  rw [after, R.precision_before h, add_sub_cancel_right, h.inv_inv]

lemma res_before_pos (h : Y.PosDef) : (R.res (R.before Y)).PosDef :=
  ((R.precision_sub_iff (A := Y⁻¹ + R.mat.cov)).mp (by
    rw [add_sub_cancel_right]; exact h.inv)).2

lemma after_eq (h : X.PosDef) (hR : (R.res X).PosDef) :
    R.after X = X + (R.res X)⁻¹.push (X.mat * R.mat) := by
  apply HMat.ext
  apply QMat.inv_eq_of_mul_eq_one
  have h1 := hR.mul_inv
  change (X⁻¹ - R.mat.cov).mat * _ = _
  unfold res at h1 ⊢
  have h1' : (1 - R.mat.adj * (X.mat * R.mat)) * (1 - X.pull R.mat)⁻¹.mat = 1 := by
    simpa [qmat_simp, QMat.mul_assoc] using h1
  simp only [qmat_simp, QMat.mul_assoc, h.inv_mul, QMat.mul_assoc_of_eq h.inv_mul]
  have h2 : R.mat * ((1 - X.pull R.mat)⁻¹.mat * (R.mat.adj * X.mat)) -
      R.mat * (R.mat.adj * (X.mat * (R.mat * ((1 - X.pull R.mat)⁻¹.mat * (R.mat.adj * X.mat))))) =
      R.mat * (R.mat.adj * X.mat) := by
    have := congrArg (fun M => R.mat * (M * (R.mat.adj * X.mat))) h1'
    simpa [qmat_simp, QMat.mul_assoc] using this
  calc _ = 1 + (R.mat * ((1 - X.pull R.mat)⁻¹.mat * (R.mat.adj * X.mat)) -
        R.mat * (R.mat.adj * (X.mat * (R.mat * ((1 - X.pull R.mat)⁻¹.mat * (R.mat.adj * X.mat)))))) -
        R.mat * (R.mat.adj * X.mat) := by abel
    _ = 1 := by rw [h2, add_sub_cancel_right]

lemma before_eq (h : Y.PosDef) :
    R.before Y = Y - (1 + Y.pull R.mat)⁻¹.push (Y.mat * R.mat) := by
  have hR : (1 + Y.pull R.mat).PosDef :=
    HMat.posDef_one.of_le (le_add_of_nonneg_right (HMat.pull_nonneg h.nonneg _))
  apply HMat.ext
  apply QMat.inv_eq_of_mul_eq_one
  have h1' : (1 + R.mat.adj * (Y.mat * R.mat)) * (1 + Y.pull R.mat)⁻¹.mat = 1 := by
    simpa [qmat_simp, QMat.mul_assoc] using hR.mul_inv
  have h2 : R.mat * ((1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * Y.mat)) +
      R.mat * (R.mat.adj * (Y.mat * (R.mat * ((1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * Y.mat))))) =
      R.mat * (R.mat.adj * Y.mat) := by
    have := congrArg (fun M => R.mat * (M * (R.mat.adj * Y.mat))) h1'
    simpa [qmat_simp, QMat.mul_assoc] using this
  simp only [qmat_simp, QMat.mul_assoc, h.inv_mul, QMat.mul_assoc_of_eq h.inv_mul]
  calc _ = 1 + R.mat * (R.mat.adj * Y.mat) -
        (R.mat * ((1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * Y.mat)) +
          R.mat * (R.mat.adj * (Y.mat * (R.mat * ((1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * Y.mat)))))) := by abel
    _ = 1 := by rw [h2, add_sub_cancel_right]

lemma res_before_eq (h : Y.PosDef) :
    R.res (R.before Y) = (1 + Y.pull R.mat)⁻¹ := by
  have hR : (1 + Y.pull R.mat).PosDef :=
    HMat.posDef_one.of_le (le_add_of_nonneg_right (HMat.pull_nonneg h.nonneg _))
  rw [res, R.before_eq h]
  have h1' : (1 + Y.pull R.mat)⁻¹.mat + R.mat.adj * (Y.mat * (R.mat * (1 + Y.pull R.mat)⁻¹.mat)) = 1 := by
    simpa [qmat_simp, QMat.mul_assoc] using hR.mul_inv
  apply HMat.ext
  have h2 : R.mat.adj * (Y.mat * (R.mat * ((1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * (Y.mat * R.mat))))) =
      R.mat.adj * (Y.mat * R.mat) - (1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * (Y.mat * R.mat)) := by
    have := congrArg (· * (R.mat.adj * (Y.mat * R.mat))) h1'
    simp only [qmat_simp, QMat.mul_assoc] at this
    exact eq_sub_of_add_eq' this
  have h3 : (1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * (Y.mat * R.mat)) = 1 - (1 + Y.pull R.mat)⁻¹.mat := by
    have h1'' : (1 + Y.pull R.mat)⁻¹.mat + (1 + Y.pull R.mat)⁻¹.mat * (R.mat.adj * (Y.mat * R.mat)) = 1 := by
      simpa [qmat_simp, QMat.mul_assoc] using hR.inv_mul
    exact eq_sub_of_add_eq' h1''
  simp only [qmat_simp, QMat.mul_assoc]
  rw [h2, h3]; abel

omit [Finite I] in
lemma res_le_one (h : 0 ≤ X) : R.res X ≤ 1 :=
  sub_le_self _ (HMat.pull_nonneg h _)

lemma before_mono (h : X.PosDef) (hxy : X ≤ Y) :
    R.before X ≤ R.before Y :=
  (R.precision_add_pos (h.of_le hxy)).inv_anti (by gcongr; exact h.inv_anti hxy)

section Map

variable (f : I ↪ I') {X' Y' : HMat I'}

omit [Finite I'] in
lemma pull_map (X' : HMat I') :
    X'.pull (R.map f).mat = (X'.select f).pull R.mat := by
  change X'.pull ((QMat.select f).adj * R.mat) = _
  apply HMat.ext; simp only [qmat_simp, QMat.mul_assoc]

omit [Finite I'] in
lemma res_map (X' : HMat I') : (R.map f).res X' = R.res (X'.select f) := by
  rw [res, res, R.pull_map]

lemma before_map (h : Y'.PosDef) :
    ((R.map f).before Y').select f = R.before (Y'.select f) := by
  rw [before_eq _ h, R.before_eq (h.select f.injective), R.pull_map]
  change (_ - (1 + (Y'.select f).pull R.mat)⁻¹.push
    (_ * ((QMat.select f).adj * R.mat))).select f = _
  apply HMat.ext; simp only [qmat_simp, QMat.mul_assoc]

lemma after_map (h : X'.PosDef) (hR : (R.res (X'.select f)).PosDef) :
    ((R.map f).after X').select f = R.after (X'.select f) := by
  have h' : ((R.map f).res X').PosDef := by rwa [R.res_map]
  rw [after_eq _ h h', R.after_eq (h.select f.injective) hR, R.res_map]
  change (_ + (R.res (X'.select f))⁻¹.push (_ * ((QMat.select f).adj * R.mat))).select f = _
  apply HMat.ext; simp only [qmat_simp, QMat.mul_assoc]

end Map

end Pins

namespace PinSplit

variable {P R Q : Pins I} (t : PinSplit P R Q) {X Y : HMat I}
include t

lemma base_eq : Q.base = P.base - R.mat.cov := by
  rw [Pins.base, Pins.base, t.cov, sub_add_eq_sub_sub]

lemma base_pos_iff :
    Q.base.PosDef ↔ P.base.PosDef ∧ (R.res P.floor).PosDef := by
  rw [t.base_eq]
  exact R.precision_sub_iff

lemma floor_after (h : P.base.PosDef) :
    Q.floor = R.after P.floor := by
  rw [Pins.after, Pins.floor, Pins.floor, h.inv_inv, t.base_eq]

lemma legal_after (h : P.Legal X) (hR : (R.res X).PosDef) :
    Q.Legal (R.after X) := by
  rw [Pins.legal_iff_precision]
  refine ⟨R.after_pos h.pos hR, ?_⟩
  rw [R.precision_after h.pos hR, t.base_eq, sub_sub_sub_cancel_right]
  exact (Pins.legal_iff_precision.mp h).2

lemma legal_before (h : Q.Legal Y) : P.Legal (R.before Y) := by
  rw [Pins.legal_iff_precision]
  refine ⟨R.before_pos h.pos, ?_⟩
  rw [R.precision_before h.pos, add_comm, sub_add_eq_sub_sub, ← t.base_eq]
  exact (Pins.legal_iff_precision.mp h).2

end PinSplit

end OAI.NumberTheory.BSD.RADCOM.C10
