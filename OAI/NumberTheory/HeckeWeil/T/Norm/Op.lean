/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Scalar

/-!
# Column costs

Compare weighted columns with a common bound. For the tariffs used to
construct prices these bounds control arbitrary matrix products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical

namespace Tariff

variable {K X Y : Type} [Field K] (C : Tariff K) [Finite X] [Finite Y]

omit [Finite Y] in
lemma toll_le_iff (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (c) :
    C.columnToll s t A ≤ c ↔ ∀ x, C.marks t (fun y => A y x) ≤ ↑(s x) + c := by
  rw [columnToll, C.charge_le (Real.iSup_nonneg fun _ =>
    div_nonneg (C.Fs_nonneg ..) (Real.exp_pos _).le)]
  have eq (x : X) : C.Fs t (fun y => A y x) / Real.exp (s x / C.lam) ≤ C.uncharge c ↔
      C.marks t (fun y => A y x) ≤ ↑(s x) + c := by
    rw [div_le_iff₀ (Real.exp_pos _), ← C.uncharge_strictMono.le_iff_le (a := C.marks ..),
      C.uncharge_marks, C.uncharge_add, ← C.charge_exp_div (s x),
      C.uncharge_charge (Real.exp_pos _).le, mul_comm]
  exact ⟨fun h x => (eq x).mp ((Finite.le_ciSup _ x).trans h),
    fun h => Real.iSup_le (fun x => (eq x).mpr (h x)) (C.uncharge_nonneg _)⟩

omit [Finite Y] in
lemma column_le (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (x) :
    C.marks t (fun y => A y x) ≤ ↑(s x) + C.columnToll s t A :=
  (C.toll_le_iff ..).mp le_rfl x

lemma toll_le_of_nonarch (h : ¬ C.arch) (A : Matrix Y X K)
    (s : X → ℝ) (t : Y → ℝ) {c : ℝ}
    (he : ∀ y x, C.scalar (A y x) + ↑(t y) ≤ ↑(c + s x)) :
    C.columnToll s t A ≤ ↑c := by
  let := Fintype.ofFinite Y
  refine (C.toll_le_iff ..).mpr fun x => ?_
  rw [marks_eq, C.c_nonarch h, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero,
    add_comm, ← WithBot.coe_add]
  exact Finset.sup_le fun y _ => he y x

omit [Finite X] [Finite Y] in
/-- Charge of the largest unweighted column magnitude. -/
irreducible_def columnFee (A : Matrix Y X K) : WithBot ℝ :=
  C.charge (C.columnNorm A)

omit [Finite X] [Finite Y] in
lemma feeOp_eq (A : Matrix Y X K) : C.columnFee A = C.columnToll 0 0 A :=
  by rw [columnFee]; exact (C.toll_zero_score A).symm

omit [Finite Y] in
lemma feeOp_le (A : Matrix Y X K) (c) :
    C.columnFee A ≤ c ↔ ∀ x, C.mass (fun y => A y x) ≤ c := by
  simp only [feeOp_eq, toll_le_iff, marks_zero_score, Pi.zero_apply, WithBot.coe_zero, zero_add]

lemma entry_toll (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (y) (x) :
    C.scalar (A y x) + ↑(t y) ≤ ↑(s x) + C.columnToll s t A := by
  exact (C.le_marks _ _ y).trans (C.column_le s t A x)

lemma le_feeOp (A : Matrix Y X K) (y) (x) : C.scalar (A y x) ≤ C.columnFee A := by
  simpa [columnFee] using C.entry_toll 0 0 A y x

@[simp] lemma toll_eq_bot {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} :
    C.columnToll s t A = ⊥ ↔ A = 0 := by
  constructor
  · intro h
    ext y x
    simpa [h] using C.entry_toll s t A y x
  · rintro rfl
    refine bot_unique ((C.toll_le_iff ..).mpr fun x => ?_)
    change C.marks t (0 : Y → K) ≤ _
    simp

lemma feeOp_ultra (h : ¬ C.arch) {A : Matrix Y X K} {c}
    (he : ∀ y x, C.scalar (A y x) ≤ c) : C.columnFee A ≤ c := by
  let := Fintype.ofFinite Y
  refine (C.feeOp_le ..).mpr fun x => ?_
  rw [mass_eq, C.c_nonarch h, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  exact Finset.sup_le fun _ _ => he _ _

lemma cold_scalar_nonpos (a : K) : (cold K).scalar a ≤ 0 := by
  by_cases h : a = 0
  · simp [h]
  · exact (cold_scalar h).le

lemma cold_feeOp_nonpos (A : Matrix Y X K) : (cold K).columnFee A ≤ 0 :=
  (cold K).feeOp_ultra not_false fun _ _ => cold_scalar_nonpos _

lemma cold_feeOp {A : Matrix Y X K} (h : A ≠ 0) : (cold K).columnFee A = 0 := by
  apply le_antisymm (cold_feeOp_nonpos A)
  contrapose! h
  ext y x
  by_contra ne
  exact h.not_ge ((cold_scalar ne).symm.le.trans ((cold K).le_feeOp A y x))

lemma mass_sparse {T : X → K} (h : ∀ x y, T x ≠ 0 → T y ≠ 0 → x = y)
    {c} (he : ∀ x, C.scalar (T x) ≤ c) : C.mass T ≤ c := by
  by_cases h0 : T = 0
  · simp [h0]
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
  rw [mass_eq, soft_single _ x]
  · exact he x
  · exact fun y hy => C.scalar_eq_bot.mpr (by_contra fun ne => hy (h y x ne hx))

lemma toll_diagonal [DecidableEq X] (s t : X → ℝ) (d : X → K) {c}
    (h : ∀ x, C.scalar (d x) + ↑(t x) ≤ ↑(s x) + c) :
    C.columnToll s t (Matrix.diagonal d) ≤ c := by
  refine (C.toll_le_iff ..).mpr fun x => ?_
  have e : (fun y => Matrix.diagonal d y x) = Pi.single x (d x) := by
    ext y
    by_cases h : y = x <;> simp [h]
  rw [e, C.marks_single]
  exact h x

lemma toll_one [DecidableEq X] (s : X → ℝ) : C.columnToll s s (1 : Matrix X X K) ≤ 0 := by
  rw [← Matrix.diagonal_one]
  exact C.toll_diagonal _ _ _ (by simp)

lemma feeOp_one [DecidableEq X] : C.columnFee (1 : Matrix X X K) ≤ 0 := by
  rw [C.feeOp_eq]
  exact C.toll_one _

lemma feeOp_sparse {A : Matrix Y X K}
    (hc : ∀ i j x, A i x ≠ 0 → A j x ≠ 0 → i = j)
    {c} (he : ∀ y x, C.scalar (A y x) ≤ c) :
    C.columnFee A ≤ c :=
  (C.feeOp_le ..).mpr fun x => C.mass_sparse (fun i j => hc i j x) (fun y => he y x)

end Tariff

end OAI.NumberTheory.HeckeWeil.T
