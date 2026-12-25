/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Outer.GoodOne
public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

open Gal
open scoped Matrix

variable {F : Type} [CommRing F]

lemma ch (x : Mat F) :
    x ^ 2 = x.trace • x - x.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

lemma trace_square (x : Mat F) :
    (x ^ 2).trace = x.trace ^ 2 - 2*x.det := by
  rw [ch]; simp [pow_two,mul_comm (2:F)]

/-- The skein identity for matrices. -/
lemma skein (x y z : Mat F) (hz : y*z = 1) :
    x.trace*y.trace = (x*y).trace + y.det*(x*z).trace := by
  have e := congrArg (fun r => (x*r*z).trace) (ch y)
  simp [pow_two,mul_sub,sub_mul,mul_assoc,hz] at e
  rw [e]
  ring

abbrev F3 := ZMod 3
abbrev Cube := (Mat F3)ˣ

def det3 : Cube →* F3 := Matrix.detMonoidHom.comp (Units.coeHom _)
def tr3 (x : Cube) : F3 := x.val.trace

lemma det3_eq (x : Cube) : det3 x = x.val.det := rfl

lemma tr3_conj (x y : Cube) : tr3 (x*y*x⁻¹) = tr3 y := by
  rw [tr3,Units.val_mul,Matrix.trace_mul_comm,← Units.val_mul, inv_mul_cancel_left]; rfl

lemma det3_conj (x y : Cube) : det3 (x*y*x⁻¹) = det3 y := by
  rw [map_mul,mul_comm,← map_mul, inv_mul_cancel_left]

def Scalar (x : Cube) := x = 1 ∨ x = -1

def Quarter (x : Cube) := det3 x = 1 ∧ tr3 x = 0

/-- Membership in `palm`, as a condition on matrices that can be computed. -/
private abbrev Core (m : Mat F3) := (m = 1 ∨ m = -1) ∨ m.det = 1 ∧ m.trace = 0

/-! Facts about `2 × 2` matrices over `F3`, checked by computation. -/

private lemma quarter_mul : ∀ m : Mat F3, m.det = 1 ∧ m.trace = 0 →
    ∀ n : Mat F3, n.det = 1 ∧ n.trace = 0 →
      m = n ∨ m = -n ∨ (m * n).det = 1 ∧ (m * n).trace = 0 := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
  decide +kernel

private lemma core_mul : ∀ m : Mat F3, Core m → ∀ n : Mat F3, Core n → Core (m * n) := by
  simp only [Core, Matrix.det_fin_two, Matrix.trace_fin_two]
  decide +kernel

private lemma core_three : ∀ m : Mat F3, m.det = 1 → ¬Core m → ∀ n : Mat F3, n.det = 1 → ¬Core n →
    Core (m * n) ∨ Core (m * !![n 1 1, -n 0 1; -n 1 0, n 0 0]) := by
  simp only [Core, Matrix.det_fin_two, Matrix.trace_fin_two]
  decide +kernel

private lemma cube_inside : ∀ m : Mat F3, m.det = 1 → ¬Core m → m ^ 3 = 1 ∨ m ^ 3 = -1 := by
  simp only [Core, Matrix.det_fin_two, Matrix.trace_fin_two]
  decide +kernel

private lemma square_outside : ∀ m : Mat F3, m.det = -1 →
    m ^ 2 = 1 ∨ (m ^ 2).det = 1 ∧ (m ^ 2).trace = 0 := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
  decide +kernel

variable {x y : Cube}

@[simp] lemma det3_neg (x : Cube) : det3 (-x) = det3 x := by
  simp [det3_eq,Matrix.det_neg]
@[simp] lemma tr3_neg (x : Cube) : tr3 (-x) = -tr3 x := by simp [tr3]

lemma neg_cube_ne (x : Cube) : -x ≠ x := by
  intro h
  have := congrArg (fun y : Cube => (y*x⁻¹).val 0 0) h
  simp at this
  exact (by decide : (-1:F3) ≠ 1) this

lemma Scalar.det (h : Scalar x) : det3 x = 1 := by rcases h with rfl|rfl <;> simp

lemma Quarter.neg (h : Quarter x) : Quarter (-x) := by simp [Quarter,h.1,h.2]

lemma Quarter.mul_self (h : Quarter x) : x*x = -1 := by
  apply Units.ext
  rw [Units.val_mul, ← pow_two,ch, ← det3_eq,show _ = _ from h.1,show x.val.trace = 0 from h.2]

  simp

lemma Quarter.inv (h : Quarter x) : x⁻¹ = -x := by
  rw [inv_eq_iff_mul_eq_one]; simp [h.mul_self]

lemma Quarter.not_scalar (h : Quarter x) : ¬Scalar x := by
  intro hx
  have := h.mul_self
  rcases hx with rfl|rfl <;> simp at this <;> exact neg_cube_ne _ this.symm

lemma Quarter.prod (h : Quarter x) (k : Quarter y) :
    x = y ∨ x = -y ∨ Quarter (x*y) :=
  (quarter_mul x.val h y.val k).imp Units.ext (Or.imp_left Units.ext)

lemma Quarter.anti (h : Quarter x) (k : Quarter y) (p : Quarter (x*y)) :
    y*x = -(x*y) := by
  rw [← p.inv, mul_inv_rev, k.inv,h.inv, neg_mul_neg]

private lemma core_iff : Core x.val ↔ Scalar x ∨ Quarter x := by
  simp only [Core, Scalar, Units.ext_iff]; rfl

def palm : Subgroup Cube where
  carrier := {x | Scalar x ∨ Quarter x}
  one_mem' := Or.inl (Or.inl rfl)
  mul_mem' := by
    intro x y hx hy
    exact core_iff.mp (core_mul x.val (core_iff.mpr hx) y.val (core_iff.mpr hy))
  inv_mem' := by
    rintro x (r | h)
    · left; rcases r with rfl | rfl <;> simp [Scalar]
    · right; rw [h.inv]; exact h.neg

private lemma mem_palm : x ∈ palm ↔ Core x.val := core_iff.symm

instance : palm.Normal := by
  constructor
  rintro x (r | h) y
  · left; rcases r with rfl | rfl <;> simp [Scalar]
  · right; rw [Quarter, det3_conj, tr3_conj]; exact h

lemma palm_det (h : x ∈ palm) : det3 x = 1 := h.elim Scalar.det And.left

lemma outside_square (d : det3 x = -1) : x^2 = 1 ∨ Quarter (x^2) :=
  (square_outside _ d).imp_left Units.ext

lemma inside_cube (d : det3 x = 1) (h : x ∉ palm) : Scalar (x^3) :=
  (cube_inside _ d (mem_palm.not.mp h)).imp Units.ext Units.ext

lemma palm_three (dx : det3 x = 1) (dy : det3 y = 1)
    (hx : x ∉ palm) (hy : y ∉ palm) : x*y ∈ palm ∨ x*y⁻¹ ∈ palm := by
  have e : y⁻¹.val = !![y.val 1 1, -y.val 0 1; -y.val 1 0, y.val 0 0] := by
    rw [← Matrix.adjugate_fin_two]
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [Matrix.mul_adjugate, ← det3_eq, dy, one_smul])
  simpa only [mem_palm, Units.val_mul, e] using
    core_three x.val dx (mem_palm.not.mp hx) y.val dy (mem_palm.not.mp hy)

end OAI.NumberTheory.RankCircuits.LT.Outer
