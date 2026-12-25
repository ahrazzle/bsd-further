/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Primitive
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.RatReal
import OAI.NumberTheory.BSD.RADCOM.HMat.LDLDet
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Inv
import OAI.NumberTheory.BSD.RADCOM.HMat.Complex
import Mathlib.Data.Matrix.ColumnRowPartitioned

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion
variable {ι κ : Type}

namespace QMat

lemma EntriesIn.of_qInt {X : QMat ι κ} (hx : X.EntriesIn qInt) : X.EntriesIn qRat :=
  fun i j => qInt_subset_qRat (hx i j)

variable [Finite ι] {X : QMat ι ι}

lemma EntriesIn.vol_nat (hx : X.EntriesIn qInt) :
    ∃ b : ℕ, X.vol = (b : ℝ) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨M, rfl⟩ := (exists_ofInt_iff X).mpr (fun i j => mem_qInt.mp (hx i j))
  refine ⟨M.det.natAbs ^ 2, ?_⟩
  rw [vol_ofInt]
  simp

end QMat

lemma ratReal_iff_mem_qRat {x : ℝ} : RatReal x ↔ (x : ℍ) ∈ qRat := by
  rw [mem_qRat]
  simp [RatReal, ← qcoe_ratCast]

namespace HMat

open QMat

lemma EntriesIn.coe_quad_mem {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ]
    {R : S} {A : HMat ι} {x : QCol ι} (ha : A.EntriesIn R) (hx : x.EntriesIn R) :
    (A.quad x : ℍ) ∈ R := by
  have h := (hx.adj.mul ha.mat).mul hx
  rwa [quad_mat, ← QMat.scalar_real, QMat.entriesIn_scalar] at h

variable {A : HMat ι} {v : QRow ι}

-- First cut off the maximal multiple of the prescribed rank-one matrix.
private lemma exists_slice [Finite ι] (hpd : A.PosDef) (hr : A.EntriesIn qRat)
    (hv : v.EntriesIn qRat) (hne : v ≠ 0) :
    ∃ (B : HMat ι) (t : ℝ), RatReal t ∧ 0 ≤ B ∧ ¬ B.PosDef ∧ B.EntriesIn qRat ∧
      B + t • v.sq = A := by
  let t := (A⁻¹.quad v.adj)⁻¹
  have hne' : v.adj ≠ 0 := fun e => hne (by rw [← adj_adj v, e, adj_zero])
  have hpos : 0 < A⁻¹.quad v.adj := hpd.inv hne'
  have he : 1 + -t * A⁻¹.quad v.adj = 0 := by
    rw [_root_.neg_mul, show t * A⁻¹.quad v.adj = 1 from inv_mul_cancel₀ hpos.ne', add_neg_cancel]
  have ht : RatReal t :=
    (ratReal_iff_mem_qRat.mpr (hr.inv.coe_quad_mem hv.adj)).inv
  refine ⟨A + (-t) • v.adj.cov, t, ht, (nonneg_update_iff hpd).mpr he.ge,
    mt (posDef_update_iff hpd).mp (not_lt.mpr he.le), ?_, ?_⟩
  · exact hr.add (hv.adj.cov.smul (ratReal_iff_mem_qRat.mp ht.neg))
  · simp

/-- Complete any integral row as an orthogonal frame for a rational form:
a square matrix of integral rows, in which the form is positive rational diagonal. -/
lemma PosDef.exists_integral_frame [Finite ι] (hpd : A.PosDef) (hr : A.EntriesIn qRat)
    (hv : v.EntriesIn qInt) (hne : v ≠ 0) :
    ∃ (i : ι) (X : QMat ι ι), IsUnit X ∧ X.EntriesIn qInt ∧ unitRow i * X = v ∧
      ∃ a : ι → ℝ, (∀ j, 0 < a j ∧ RatReal (a j)) ∧ (diag a).pull X = A := by
  classical
  cases nonempty_fintype ι
  -- Cut off rank one; decompose remainder over ℚ.
  obtain ⟨B, t, ht, hB, hB', hrB, e⟩ := exists_slice hpd hr hv.of_qInt hne
  obtain ⟨d, M, hd, hd0, hiff, hM, _, he⟩ := hrB.exists_eq_pull_diag hB
  -- We can use a vacant index for the prescribed row.
  obtain ⟨i, hi⟩ := not_forall.mp (mt hiff.mpr hB')
  have hz : d i = 0 := (not_lt.mp hi).antisymm (hd0 i)
  have h (j) : ∃ (r : QRow ι) (c : ℝ), r.EntriesIn qInt ∧ (j = i → r = v) ∧ RatReal c ∧
      c • r.sq = d j • (unitRow j * M).sq + if j = i then t • v.sq else 0 := by
    by_cases hj : j = i
    · exact ⟨v, t, hv, fun _ => rfl, ht, by simp [hj, hz]⟩
    -- Clear denominators on each remaining row.
    obtain ⟨n, hn, hrow⟩ := ((entriesIn_unitRow _ j).mul hM).exists_nat_smul_qInt
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hrow
    refine ⟨_, d j / (n : ℝ)^2, hrow, fun e => (hj e).elim,
      (ratReal_iff_mem_qRat.mpr (hd j)).div ((RatReal.natCast n).pow _), ?_⟩
    rw [ite_eq_right hj, add_zero, sq_smul, smul_smul, div_mul_cancel₀ _ (by positivity)]
  choose r a hint hv' ha heq using h
  -- Verify identity on stacking scaled rows; PD now forces invertibility
  -- and strict positivity on every axis.
  let X := stackRows Finset.univ r
  have hX (j) : unitRow j * X = r j := unitRow_mul_stackRows _ (Finset.mem_univ j)
  have hpull : (diag a).pull X = A := by
    rw [diag_pull, ← e, he, diag_pull]
    simp_rw [hX, heq, Finset.sum_add_distrib]
    simp
  rw [← hpull, posDef_pull_iff_of_card rfl, posDef_diag, ← isUnit_iff_isFullCol] at hpd
  exact ⟨i, X, hpd.2, entriesIn_stackRows (fun j _ => hint j), (hX i).trans (hv' i rfl),
    a, fun j => ⟨hpd.1 j, ha j⟩, hpull⟩

end HMat

/-! ### Complement for an integral square

For the grid and for interpolation it is useful to express any
integral sum of squares as part of an integral decomposition
of a scalar polarization.
The complement is explicit: Lagrange's identity for the rows, the rows
themselves once more, and the unit rows.
-/

namespace QMat

/-- Lagrange's identity, summed over the rows of `M`. -/
private lemma lagrange [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℤ) :
    ∃ (c : ℕ) (W : Matrix (ι × κ × κ) κ ℤ),
      M.transpose * M + M.transpose * M + W.transpose * W = c • (1 : Matrix κ κ ℤ) := by
  let e (i j : κ) : ℤ := if i = j then 1 else 0
  refine ⟨2 * ∑ k, ∑ i, (M k i).natAbs ^ 2,
    .of fun r l => M r.1 r.2.1 * e r.2.2 l - M r.1 r.2.2 * e r.2.1 l, ?_⟩
  ext a b
  have row (k : ι) : ∑ i, ∑ j, (M k i * e j a - M k j * e i a) * (M k i * e j b - M k j * e i b) =
      2 * (∑ i, M k i ^ 2) * e a b - 2 * (M k a * M k b) := by
    have h (i j) : (M k i * e j a - M k j * e i a) * (M k i * e j b - M k j * e i b) =
        M k i ^ 2 * (e j a * e j b) - M k i * e i b * (M k j * e j a) -
          M k i * e i a * (M k j * e j b) + e i a * e i b * M k j ^ 2 := by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rcases eq_or_ne a b with rfl | hab
    · simp [e]; ring
    · simp [e, hab, hab.symm]; ring
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, row, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  simp [e, Matrix.one_apply]
  ring

variable [Finite κ]

/-- A given integral square plus some integral square is a scalar. -/
lemma EntriesIn.exists_complement [Finite ι] {X : QMat ι κ} (hx : X.EntriesIn qInt) :
    ∃ (c n : ℕ) (U : QMat (Fin n) κ), U.EntriesIn qInt ∧ 0 < c ∧
      X.sq + U.sq = c • (1 : HMat κ) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨M, rfl⟩ := (exists_ofInt_iff X).mpr (fun i j => mem_qInt.mp (hx i j))
  obtain ⟨c, W, hW⟩ := lagrange M
  let U := Matrix.fromRows M (Matrix.fromRows (1 : Matrix κ κ ℤ) W)
  let f := (Fintype.equivFin (ι ⊕ κ ⊕ ι × κ × κ)).symm
  refine ⟨c + 1, _, ofInt (U.submatrix f id),
    fun i j => mem_qInt.mpr ⟨_, rfl⟩, by omega, HMat.ext ?_⟩
  have h : M.transpose * M + (U.submatrix f id).transpose * U.submatrix f id =
      (c + 1) • 1 := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
      Matrix.transpose_fromRows, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows, Matrix.transpose_one, Matrix.one_mul, add_smul, one_smul, ← hW]
    abel
  rw [HMat.mat_add, HMat.mat_sq, HMat.mat_sq, adj_ofInt, adj_ofInt, ← ofInt_mul, ← ofInt_mul,
    ← ofInt_add, h]
  refine ext fun i j => ?_
  rw [ofInt_apply, Matrix.smul_apply, Matrix.one_apply, HMat.mat_nat_smul, HMat.mat_one,
    nsmul_apply, one_apply]
  split <;> simp

end QMat
end OAI.NumberTheory.BSD.RADCOM
