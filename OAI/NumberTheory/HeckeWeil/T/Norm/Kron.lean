/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Op

/-!
# Matrix tensor products

Operator cost (even with scores) for tensor products, via slices in
each direction for the upper bound. Also the auxiliary norming functional.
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
def pairScore {X Y : Type} (s : X → ℝ) (t : Y → ℝ) : X × Y → ℝ :=
  fun i => s i.1 + t i.2

lemma pairScore_zero (X Y : Type) :
    pairScore (0 : X → ℝ) (0 : Y → ℝ) = 0 := by ext; simp [pairScore]

namespace Tariff

variable (C : Tariff K) [Finite Y] [Finite Y']

lemma marks_first {I : Type} [Fintype I] (s : I → ℝ) (t : X → ℝ) (T : I × X → K) :
    C.marks (pairScore s t) T = soft C.c (fun i => C.marks t (fun x => T (i, x)) + ↑(s i)) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_prod]
  refine soft_congr fun i => ?_
  rw [marks_eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact soft_congr fun _ => by rw [add_assoc, pairScore, WithBot.coe_add]; ac_rfl

lemma marks_second {I : Type} [Fintype I] (s : X → ℝ) (t : I → ℝ) (T : X × I → K) :
    C.marks (pairScore s t) T = soft C.c (fun i => C.marks s (fun x => T (x, i)) + ↑(t i)) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_prod']
  refine soft_congr fun i => ?_
  rw [marks_eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact soft_congr fun _ => by rw [add_assoc, pairScore, WithBot.coe_add]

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

lemma toll_add_le {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} {a b}
    (h : ∀ T, C.marks t (mv A T) + a ≤ C.marks s T + b) :
    C.toll s t A + a ≤ b := by
  cases a with
  | bot => simp
  | coe a =>
    have g : C.toll s t A ≤ b + ↑(-a) := by
      refine (C.toll_le_iff ..).mpr fun T => ?_
      rw [← add_assoc]
      refine le_trans ?_ (add_le_add (h T) le_rfl)
      rw [add_assoc, ← WithBot.coe_add]; simp
    refine (add_le_add g le_rfl).trans ?_
    rw [add_assoc, ← WithBot.coe_add]; simp

lemma toll_kron (s : X → ℝ) (t : Y → ℝ) (s' : X' → ℝ) (t' : Y' → ℝ)
    (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.toll (pairScore s s') (pairScore t t') (A ⊗ₖ B) = C.toll s t A + C.toll s' t' B := by
  apply le_antisymm
  · let := Fintype.ofFinite X
    let := Fintype.ofFinite Y'
    refine (C.toll_le_iff ..).mpr fun T => ?_
    let U (i : X × Y') := mv B (fun x' => T (i.1, x')) i.2
    calc
      _ ≤ C.marks (pairScore s t') U + C.toll s t A := by
        rw [marks_second, marks_second, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
        refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun i => ?_
        rw [add_right_comm]
        simp_rw [mv_kron]
        exact add_le_add (C.marks_mv s t A _) le_rfl
      _ ≤ _ := by
        rw [add_comm (C.toll s t A), ← add_assoc]
        apply add_le_add _ le_rfl
        rw [marks_first, marks_first, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
        refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun i => ?_
        rw [add_right_comm]
        exact add_le_add (C.marks_mv s' t' B (fun x => T (i, x))) le_rfl
  · refine C.toll_add_le fun T => ?_
    rw [add_comm]
    refine C.toll_add_le fun U => ?_
    rw [add_comm, add_left_comm, ← add_assoc,
      ← C.marks_tmul, ← C.marks_tmul, ← mv_kron_tmul]
    exact C.marks_mv ..

lemma feeOp_kron (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.feeOp (A ⊗ₖ B) ≤ C.feeOp A + C.feeOp B := by
  simpa only [feeOp_eq, pairScore_zero] using (C.toll_kron 0 0 0 0 A B).le

lemma feeOp_kron_one [DecidableEq X'] (A : Matrix Y X K) :
    C.feeOp (A ⊗ₖ (1 : Matrix X' X' K)) ≤ C.feeOp A :=
  (C.feeOp_kron ..).trans (add_le_of_nonpos_right (C.feeOp_one))

end Tariff

end OAI.NumberTheory.HeckeWeil.T
