/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
public import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of matrix operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

open scoped ContDiff

variable {ι κ γ δ : Type} {n : WithTop ℕ∞}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace QMat

@[fun_prop] theorem contDiff_adj : ContDiff ℝ n (adj : QMat ι κ → QMat κ ι) :=
  adjₗᵢ.contDiff

@[fun_prop] theorem contDiff_mul :
    ContDiff ℝ n (fun p : QMat ι κ × QMat κ γ => p.1 * p.2) :=
  (mulL.contDiff.comp contDiff_fst).clm_apply contDiff_snd

@[fun_prop] theorem contDiffAt_inv [Finite ι] {X : QMat ι ι} (h : IsUnit X) :
    ContDiffAt ℝ n Inv.inv X :=
  contDiffAt_ringInverse ℝ h.unit

@[fun_prop] theorem contDiff_tr [Finite ι] :
    ContDiff ℝ n (tr : QMat ι ι → ℝ) :=
  trL.contDiff

def hermL : QMat ι ι →L[ℝ] HMat ι where
  toFun := herm
  map_add' X Y := HMat.ext (by simp; module)
  map_smul' t X := HMat.ext (by simp; module)
  cont := continuous_herm

@[fun_prop] theorem contDiff_herm :
    ContDiff ℝ n (herm : QMat ι ι → HMat ι) :=
  hermL.contDiff

end QMat

namespace HMat

@[fun_prop] theorem contDiff_mat :
    ContDiff ℝ n (mat : HMat ι → QMat ι ι) :=
  matL.contDiff

theorem herm_mat (A : HMat ι) : A.mat.herm = A :=
  ext (by simp; module)

theorem contDiff_iff_mat {f : E → HMat ι} :
    ContDiff ℝ n f ↔ ContDiff ℝ n (fun x => (f x).mat) := by
  refine ⟨fun h => contDiff_mat.comp h, fun h => ?_⟩
  simpa only [Function.comp_def, herm_mat] using QMat.contDiff_herm.comp h

theorem contDiffAt_iff_mat {f : E → HMat ι} {x : E} :
    ContDiffAt ℝ n f x ↔ ContDiffAt ℝ n (fun x => (f x).mat) x := by
  refine ⟨fun h => contDiff_mat.contDiffAt.comp x h, fun h => ?_⟩
  simpa only [Function.comp_def, herm_mat] using QMat.contDiff_herm.contDiffAt.comp x h

@[fun_prop] theorem contDiff_scalar : ContDiff ℝ n scalar :=
  scalarL.contDiff

@[fun_prop] theorem contDiff_pull :
    ContDiff ℝ n (fun p : HMat ι × QMat ι κ => p.1.pull p.2) := by
  rw [contDiff_iff_mat]; simp only [mat_pull]; fun_prop

@[fun_prop] theorem contDiff_quad :
    ContDiff ℝ n (fun p : HMat ι × QCol ι => p.1.quad p.2) := by
  unfold quad; fun_prop

@[fun_prop] theorem contDiff_block :
    ContDiff ℝ n (fun p : HMat ι × QMat ι κ × HMat κ => block p.1 p.2.1 p.2.2) :=
  blockL.contDiff

@[fun_prop] theorem contDiff_aug :
    ContDiff ℝ n (fun p : HMat ι × QCol ι × ℝ => aug p.1 p.2.1 p.2.2) := by
  unfold aug; fun_prop

variable [Finite ι]

@[fun_prop] theorem contDiffAt_inv {A : HMat ι} (h : IsUnit A.mat) :
    ContDiffAt ℝ n Inv.inv A := by
  rw [contDiffAt_iff_mat]
  exact (QMat.contDiffAt_inv h).comp _ contDiff_mat.contDiffAt

theorem PosDef.contDiffAt_inv {A : HMat ι} (h : A.PosDef) :
    ContDiffAt ℝ n Inv.inv A :=
  HMat.contDiffAt_inv h.isUnit

end HMat

namespace QMat

@[fun_prop] theorem contDiff_cov : ContDiff ℝ n (cov : QMat ι κ → HMat ι) := by
  rw [HMat.contDiff_iff_mat]; simp only [HMat.mat_cov]; fun_prop

end QMat

end OAI.NumberTheory.BSD.RADCOM
