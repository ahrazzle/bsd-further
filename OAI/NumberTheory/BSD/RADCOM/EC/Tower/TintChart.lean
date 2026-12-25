/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Tint

/-!
# Linear chart by ray squares

Express the orthogonal tint projection as a finite sum of squares of
allowed rows, with continuous linear coefficients rational on allowed widths.
-/

noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

local notation "V" => HMat ℕ
local notation "D" => HMat ℕ →L[ℝ] ℝ

private def cr (i j : ℕ) : D where
  toFun x := (x i j).re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_re.comp ((QMat.continuous_entry i j).comp continuous_mat)

private def ci (i j : ℕ) : D where
  toFun x := (x i j).imI
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_imI.comp ((QMat.continuous_entry i j).comp continuous_mat)

/-- Fixed finite expansion of the tint projection by allowed squares,
with continuous linear coefficients rational on allowed widths. -/
public lemma exists_chart (s : Finset ℕ) :
    ∃ (J : Type) (_ : Fintype J) (v : J → QRow ℕ) (c : J → HMat ℕ →L[ℝ] ℝ),
      (∀ j, (v j).Cols s) ∧ (∀ j, ∃ k, (v j).Ray k) ∧
      (∀ (x : HMat ℕ), x.Allowed → ∀ j, ∃ r : ℚ, c j x = (r : ℝ)) ∧
      ∀ x, tintProj s x = ∑ j, c j x • (v j).sq := by
  classical
  -- Use one square for each independent coordinate. Its diagonal contributions
  -- are subtracted from the coefficients of the two corresponding unit rows.
  let active (i j : ℕ) := color i = color j ∧ (i < j ∨ (j < i ∧ color i = .M))
  let u (i j : ℕ) : ℍ := if i < j then 1 else qi
  let w (i j : ℕ) := QMat.scalar (u i j) * QMat.unitRow j
  let v (i j : ℕ) := QMat.unitRow i + w i j
  let a (i j : ℕ) : D := if active i j then (if i < j then cr i j else ci i j) else 0
  let d (i : ℕ) : D := cr i i - ∑ j : ↥s, (a i j + a j i)
  let S := Finset.univ.filter fun p : ↥s × ↥s => active p.1 p.2
  refine ⟨↥s ⊕ ↥S, inferInstance,
    Sum.elim (fun i => QMat.unitRow i.val) (fun p => v p.val.1 p.val.2),
    Sum.elim (fun i => d i) (fun p => a p.val.1 p.val.2), ?_, ?_, ?_, ?_⟩
  · rintro (i | ⟨⟨i,j⟩,_⟩)
    · exact QMat.cols_unitRow i.property
    · exact (QMat.cols_unitRow i.property).add ((QMat.cols_unitRow j.property).mul _)
  · rintro (i | ⟨⟨i,j⟩,hp⟩)
    · exact ⟨color i, QMat.Graded.unitRow _⟩
    · have h : active i j := (Finset.mem_filter.mp hp).2
      have hu : u i j ∈ (color i).coeff := by
        unfold u
        split
        · exact one_mem _
        next hn => simp [(h.2.resolve_left hn).2]
      have hw : (w i j).Ray (color i) :=
        (QMat.Graded.scalar hu).mul (by rw [h.1]; exact QMat.Graded.unitRow _)
      exact ⟨color i, (QMat.Graded.unitRow _).add hw⟩
  · intro x hx
    have rat (i j) : ∃ q : ℚ, a i j x = (q : ℝ) := by
      obtain ⟨⟨p,hp⟩, ⟨q,hq⟩, _⟩ := mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hx.mem i j))
      unfold a
      split_ifs
      · exact ⟨p, hp.symm⟩
      · exact ⟨q, hq.symm⟩
      · exact ⟨0, by simp⟩
    rintro (i | p)
    · obtain ⟨⟨r,hr⟩, _⟩ := mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hx.mem i i))
      choose q hq using rat
      refine ⟨r - ∑ j : ↥s, (q i j + q j i), ?_⟩
      change d i x = _
      simp [d, hq, hr]
      rfl
    · exact rat _ _
  · intro x
    let A (i j : ℕ) := a i j x • QMat.single i j (u i j)
    let R (i : ℕ) := (QMat.unitRow i).sq.mat
    have square (i j : ℕ) :
        a i j x • (v i j).sq.mat = (A i j + (A i j).adj) + a i j x • (R i + R j) := by
      have hu : star (u i j) * u i j = 1 := by unfold u; split <;> simp
      have hw : (w i j).adj * w i j = R j := by
        unfold w R
        rw [QMat.adj_mul, QMat.adj_scalar, QMat.mul_assoc, ← QMat.mul_assoc (QMat.scalar _),
          ← QMat.scalar_mul, hu, QMat.scalar_one, QMat.one_mul, mat_sq]
      have eq : (QMat.unitRow i).adj * w i j = QMat.single i j (u i j) := by
        rw [QMat.single_eq, QMat.adj_unitRow, QMat.mul_assoc]
      have eq' := congrArg QMat.adj eq
      rw [QMat.adj_mul, QMat.adj_adj] at eq'
      unfold v
      rw [mat_sq, QMat.adj_add, QMat.add_mul,
        QMat.mul_add, QMat.mul_add, hw, eq, eq']
      simp only [A, R, mat_sq, QMat.adj_smul]
      module
    have cell (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) :
        A i j + (A j i).adj + (if i = j then cr i i x • R i else 0) =
          QMat.single i j (tintProj s x i j) := by
      have er (m n) : cr m n x = (x m n).re := rfl
      have ei (m n) : ci m n x = (x m n).imI := rfl
      have diag : R i = QMat.single i i 1 := by simp [R, mat_sq, QMat.single_eq]
      apply QMat.ext
      intro k l
      rcases eq_or_ne i j with rfl|hne
      · have hd : (x i i).imI = 0 := by rw [← x.coe_diagonal i]; rfl
        simp [A, a, active, diag, tintProj_entry, hi, QMat.single_apply, er]
        cases color i <;> split <;> simp [Color.tint, hd, ← Quaternion.coe_mul_eq_smul]
      · rw [ite_eq_right hne, add_zero]
        simp only [A, QMat.adj_smul, QMat.adj_single, QMat.add_apply, QMat.smul_apply,
          QMat.single_apply, tintProj_entry]
        split
        · by_cases h : color i = color j
          · rw [ite_eq_left ⟨hi,hj,h⟩]
            unfold a active u
            rw [← h]
            rcases hne.lt_or_gt with lt|lt <;> cases color i <;>
              simp [lt, lt.not_gt, er, ei, ← x.star_apply i j, Color.tint,
                ← Quaternion.coe_mul_eq_smul, add_comm]
          · simp [a, active, h, Ne.symm h]
        · simp
    apply mat_injective
    let F (p : ↥s × ↥s) := a p.1 p.2 x • (v p.1 p.2).sq
    rw [Fintype.sum_sum_type]
    change _ = (∑ i : ↥s, d i x • (QMat.unitRow i.val).sq + ∑ p : ↥S, F p.val).mat
    have nz (p) (h : F p ≠ 0) : p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by by_contra hn; exact h (by simp [F,a,hn])⟩
    rw [Finset.univ_eq_attach S, Finset.sum_attach, Fintype.sum_subset nz, Fintype.sum_prod_type]
    simp only [mat_add, mat_sub, mat_sum, mat_smul, F, square, d, sub_apply,
      sum_apply, add_apply, sub_smul, Finset.sum_smul,
      add_smul, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j : ↥s => (A i j).adj),
      Finset.sum_comm (f := fun i j : ↥s => a i j x • R j)]
    have he := QMat.sum_single (on_tintProj s x).1 (on_tintProj s x).2
    have hh : (∑ i : ↥s, ∑ j : ↥s, QMat.single i.val j.val (tintProj s x i j)) =
        (tintProj s x).mat := by
      simpa only [Finset.univ_eq_attach, ← Finset.sum_attach s] using he
    rw [← hh]
    simp only [← cell _ _ (Subtype.property _) (Subtype.property _), Finset.sum_add_distrib,
      Subtype.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, R]
    abel

end OAI.NumberTheory.BSD.RADCOM.HMat
