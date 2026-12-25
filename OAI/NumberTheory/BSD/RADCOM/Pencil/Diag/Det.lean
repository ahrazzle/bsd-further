/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-! Determinant of a positive diagonal width. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {A : HMat ℕ} {s : Finset ℕ}

/-- The determinant on the support is the product of the diagonal entries. -/
lemma DP.detP_restr (ha : A.DP s) : (A.restr s).detP = ∏ i ∈ s, A.diagonal i := by
  rw [ha.pd.restr.detP_eq, ha.diag.restr_eq, det_diag]
  calc
    _ = ∏ i : s, A.diagonal i :=
      Finset.prod_congr rfl fun i _ => abs_of_pos (ha.pos i.property)
    _ = _ := Finset.prod_attach ..

end OAI.NumberTheory.BSD.RADCOM.HMat
