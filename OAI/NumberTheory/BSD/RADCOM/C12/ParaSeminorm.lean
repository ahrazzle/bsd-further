/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Para
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos
import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym

/-! # Representing lattice quadratic functions by seminorms -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Para

open OAI.NumberTheory.BSD.RADCOM.Energy
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem exists_seminorm {f : (ι → ℤ) → ℝ} (h : Para f) (hf : ∀ x, 0 ≤ f x)
    : ∃ p : Seminorm ℝ (ι → ℝ), ∀ x, f x = p (fun i => x i) ^ 2 := by
  obtain ⟨A, r⟩ := h.represent
  have hA : 0 ≤ A := SymMat.nonneg_of_ev_int (fun x => (r x) ▸ hf x)
  obtain ⟨M, hM⟩ := SymMat.exists_gram hA
  let L := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp M.mulVecLin
  refine ⟨(normSeminorm ℝ (EuclideanSpace ℝ ι)).comp L, fun x => ?_⟩
  let v : ι → ℝ := fun i => x i
  change f x = ‖L v‖ ^ 2
  rw [r, SymMat.ev_eq, hM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  rfl

theorem exists_seminorm_prod {f : (ι → ℤ) × (κ → ℤ) → ℝ} (h : Para f) (hf : ∀ x, 0 ≤ f x)
    : ∃ p : Seminorm ℝ ((ι → ℝ) × (κ → ℝ)), ∀ x y,
      f (x, y) = p ((fun i => x i), (fun i => y i)) ^ 2 := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ ℤ ℤ
  let e' := LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ
  obtain ⟨p, hp⟩ := (h.comp e.toLinearMap.toAddMonoidHom).exists_seminorm (fun _ => hf _)
  refine ⟨p.comp e'.symm.toLinearMap, fun x y => ?_⟩
  change f (x, y) = p (e'.symm _) ^ 2
  have z := hp (Sum.elim x y)
  have w
      : e' (fun i => ((Sum.elim x y i : ℤ) : ℝ)) = ((fun i => (x i : ℝ)), (fun i => (y i : ℝ))) :=
    rfl
  rw [← w, e'.symm_apply_apply]
  exact z

end OAI.NumberTheory.BSD.RADCOM.C11.Para

namespace OAI.NumberTheory.BSD.RADCOM
variable {ι κ : Type*}

theorem of_scaled_integers_prod
    (P : (ι → ℝ) → (κ → ℝ) → Prop) (hclosed : IsClosed {u : (ι → ℝ) × (κ → ℝ) | P u.1 u.2})
    (h : ∀ (r : ℝ),
      0 < r → ∀ (x : ι → ℤ) (y : κ → ℤ), P (r • (fun i => (x i : ℝ))) (r • (fun i => (y i : ℝ))))
    (x : ι → ℝ) (y : κ → ℝ)
    : P x y := by
  refine of_scaled_integers
    (fun z : ι ⊕ κ → ℝ => P (fun i => z (.inl i)) (fun i => z (.inr i)))
    ?_ ?_ (Sum.elim x y)
  · have hc : Continuous (fun z : ι ⊕ κ → ℝ => ((fun i => z (.inl i)), (fun i => z (.inr i)))) := by
      fun_prop
    exact hclosed.preimage hc
  · exact fun r hr z => h r hr (fun i => z (.inl i)) (fun i => z (.inr i))

end OAI.NumberTheory.BSD.RADCOM
