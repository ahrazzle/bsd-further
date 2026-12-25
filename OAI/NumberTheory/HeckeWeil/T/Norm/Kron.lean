/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Op

/-!
# Matrix tensor products

The weighted column bound of a tensor product factors by columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical Kronecker

variable {K X Y X' Y' : Type} [Field K] [Finite X] [Finite X']

lemma mv_kron (A : Matrix Y X K) (B : Matrix Y' X' K) (T) (i) :
    mv (A ⊗ₖ B) T i =
      mv A (fun x => mv B (fun x' => T (x, x')) i.2) i.1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  simp_rw [mv_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    mul_assoc, ← Finset.mul_sum]

lemma mv_kron_tmul (A : Matrix Y X K) (B : Matrix Y' X' K) (T) (T') :
    mv (A ⊗ₖ B) (tmul T T') = tmul (mv A T) (mv B T') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  ext i
  rw [mv_kron]
  simp_rw [tmul, mv_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Sum of scores, on product. -/
def pairScore {X Y : Type} (s : X → ℝ) (t : Y → ℝ) : X × Y → ℝ := fun i => s i.1 + t i.2

lemma pairScore_zero (X Y : Type) :
    pairScore (0 : X → ℝ) (0 : Y → ℝ) = 0 := by ext; simp [pairScore]

namespace Tariff

variable (C : Tariff K) [Finite Y] [Finite Y']

lemma marks_tmul (s : X → ℝ) (t : Y → ℝ) (T U) :
    C.marks (pairScore s t) (tmul T U) = C.marks s T + C.marks t U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp_rw [marks_eq]
  rw [soft_prod, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine soft_congr fun i => ?_
  rw [← soft_const_add]
  refine soft_congr fun j => ?_
  simp [pairScore, scalar_mul]; ac_rfl

omit [Finite Y] in
lemma toll_add_le {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} {a b}
    (h : ∀ x, C.marks t (fun y => A y x) + a ≤ ↑(s x) + b) :
    C.columnToll s t A + a ≤ b := by
  cases a with
  | bot => simp
  | coe a =>
    have g : C.columnToll s t A ≤ b + ↑(-a) := by
      refine (C.toll_le_iff ..).mpr fun x => ?_
      rw [← add_assoc]
      refine le_trans ?_ (add_le_add (h x) le_rfl)
      rw [add_assoc, ← WithBot.coe_add]; simp
    refine (add_le_add g le_rfl).trans ?_
    rw [add_assoc, ← WithBot.coe_add]; simp

lemma toll_kron (s : X → ℝ) (t : Y → ℝ) (s' : X' → ℝ) (t' : Y' → ℝ)
    (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.columnToll (pairScore s s') (pairScore t t') (A ⊗ₖ B) =
      C.columnToll s t A + C.columnToll s' t' B := by
  apply le_antisymm
  · refine (C.toll_le_iff ..).mpr fun x => ?_
    change C.marks _ (tmul (fun y => A y x.1) (fun y => B y x.2)) ≤ _
    rw [C.marks_tmul, pairScore, WithBot.coe_add, add_add_add_comm (↑(s x.1) : WithBot ℝ)]
    exact add_le_add (C.column_le ..) (C.column_le ..)
  · refine C.toll_add_le fun x => ?_
    rw [add_comm]
    refine C.toll_add_le fun z => ?_
    rw [add_comm, add_left_comm, ← add_assoc, ← WithBot.coe_add, ← C.marks_tmul]
    exact C.column_le (pairScore s s') (pairScore t t') (A ⊗ₖ B) (x, z)

lemma feeOp_kron (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.columnFee (A ⊗ₖ B) ≤ C.columnFee A + C.columnFee B := by
  simpa only [feeOp_eq, pairScore_zero] using (C.toll_kron 0 0 0 0 A B).le

lemma feeOp_kron_one [DecidableEq X'] (A : Matrix Y X K) :
    C.columnFee (A ⊗ₖ (1 : Matrix X' X' K)) ≤ C.columnFee A :=
  (C.feeOp_kron ..).trans (add_le_of_nonpos_right (C.feeOp_one))

end Tariff

end OAI.NumberTheory.HeckeWeil.T
