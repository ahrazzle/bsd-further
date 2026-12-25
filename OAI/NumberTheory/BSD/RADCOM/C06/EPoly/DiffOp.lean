/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Change notice: construct the symmetric-algebra action directly from commuting derivations. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Line
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Constant-coefficient differential operators

`DiffOp X` is the free commutative ℝ-algebra on the vector space X.
`d v` is the generator in direction v; `d v • p` is the directional derivative.
Chain and split rules use `DiffOp.push`, pushing the generators along a linear map.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Constant-coefficient differential operators, `A • p`. -/
def DiffOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := SymmetricAlgebra ℝ X

@[no_expose]
instance : CommRing (DiffOp X) := inferInstanceAs (CommRing (SymmetricAlgebra ℝ X))

@[no_expose]
instance : Algebra ℝ (DiffOp X) := inferInstanceAs (Algebra ℝ (SymmetricAlgebra ℝ X))

/-- `d v • p` differentiates p in the direction v. -/
def d : X →ₗ[ℝ] DiffOp X := SymmetricAlgebra.ι ..

namespace DiffOp

@[elab_as_elim]
theorem induction
    {motive : DiffOp X → Prop} (algebraMap : ∀ r, motive (algebraMap ℝ _ r)) (d : ∀ x, motive (d x))
    (add : ∀ A B, motive A → motive B → motive (A + B))
    (mul : ∀ A B, motive A → motive B → motive (A * B))
    (A)
    : motive A :=
  SymmetricAlgebra.induction _ _ algebraMap d mul add A

/-- Pushforward of generators. -/
def push (L : X →L[ℝ] Y) : DiffOp X →ₐ[ℝ] DiffOp Y := SymmetricAlgebra.lift (d.comp L.toLinearMap)

variable (A : DiffOp X) (L : X →L[ℝ] Y)

@[simp]
theorem push_d (x : X) : push L (d x) = d (L x) :=
  SymmetricAlgebra.lift_ι_apply (d.comp L.toLinearMap) x

@[simp]
theorem push_id : push (ContinuousLinearMap.id ..) A = A := by
  induction A using DiffOp.induction <;> simp [*]

open scoped IsMulCommutative in
private def repSpec
    : {f : SymmetricAlgebra ℝ X →ₐ[ℝ] Module.End ℝ (Poly X)
      // ∀ x, f (SymmetricAlgebra.ι ℝ X x) = Poly.directional x} := by
  let S := Algebra.adjoin ℝ (Set.range (Poly.directional (E := X)))
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℝ (by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact fun _ => Poly.directional_commute v w)
  let f := Poly.directional.codRestrict S.toSubmodule fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  refine ⟨S.val.comp (SymmetricAlgebra.lift f), fun x => ?_⟩
  rw [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

private def rep : DiffOp X →ₐ[ℝ] Module.End ℝ (Poly X) := (repSpec (X := X)).val

@[no_expose]
instance : Module (DiffOp X) (Poly X) := Module.compHom _ rep.toRingHom

instance : IsScalarTower ℝ (DiffOp X) (Poly X) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r p
  change rep _ p = _
  rw [rep.commutes]
  rfl

instance : SMulCommClass ℝ (DiffOp X) (Poly X) := IsScalarTower.to_smulCommClass

instance : SMulCommClass (DiffOp X) ℝ (Poly X) := .symm ..

end DiffOp

namespace Poly

open DiffOp

variable (p q : Poly X) (v : X)

private theorem d_eq_derivation : d v • p = directionalDerivation v p :=
  congrArg
    (fun f : Module.End ℝ (Poly X) => f p)
    (((repSpec (X := X)).property v).trans (directional_eq v))

theorem coeff_one_line (x : X) : (line x v p).coeff 1 = (d v • p) x := by
  rw [d_eq_derivation, directionalDerivation_apply]

@[simp]
theorem d_const (r : ℝ) : d v • algebraMap ℝ (Poly X) r = 0 :=
  (d_eq_derivation ..).trans ((directionalDerivation v).map_algebraMap r)

@[simp]
theorem d_one : d v • (1 : Poly X) = 0 :=
  (d_eq_derivation ..).trans ((directionalDerivation v).map_one_eq_zero)

@[simp]
theorem d_lin (L : X →L[ℝ] ℝ) : d v • lin L = algebraMap ℝ (Poly X) (L v) :=
  (d_eq_derivation ..).trans (directionalDerivation_lin v L)

theorem d_mul : d v • (p * q) = (d v • p) * q + p * (d v • q) := by
  simpa only [d_eq_derivation, smul_eq_mul, mul_comm, add_comm] using
    (directionalDerivation v).leibniz p q

/-- Polynomial dependence on argument and direction. -/
theorem isPoly_d
    {x v : Y → X} (hx : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (x y)))
    (hv : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (v y)))
    : IsPoly (fun y => (d (v y) • p) (x y)) := by
  simpa only [coeff_one_line] using p.isPoly_coeff_line hx hv 1

theorem d_aff (L : Y →L[ℝ] X) (x : X) (v : Y) : d v • aff L x p = aff L x (d (L v) • p) := by
  induction p using Poly.induction with
  | algebraMap r => simp
  | lin M => simp [aff_lin, smul_add]
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | mul p q hp hq => simp only [map_mul, d_mul, hp, hq, map_add]

/-- Chain rule. -/
theorem smul_aff (L : Y →L[ℝ] X) (x : X) (A : DiffOp Y)
    : A • aff L x p = aff L x (push L A • p) := by
  induction A using DiffOp.induction generalizing p with
  | algebraMap r => rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | d v => rw [d_aff, push_d]
  | add A B h k => rw [map_add, add_smul, add_smul, h, k, map_add]
  | mul A B h k => rw [map_mul, mul_smul, k, h, mul_smul]

theorem smul_comp (L : Y →L[ℝ] X) (A : DiffOp Y) : A • comp L p = comp L (push L A • p) := by
  rw [comp_eq_aff, smul_aff]

theorem smul_shift (A : DiffOp X) : A • shift v p = shift v (A • p) := by
  rw [shift_eq_aff, smul_aff, push_id]

/-- Transport an evaluation identity across a differential operator. -/
theorem push_smul_eval
    {p : Poly X} {q : Poly Y}
    (L : Y →L[ℝ] X) (x : X) (h : ∀ y, p (x + L y) = q y)
    (A : DiffOp Y) (y : Y)
    : (push L A • p) (x + L y) = (A • q) y := by
  have he : aff L x p = q := by ext; rw [aff_apply, h]
  rw [← he, smul_aff, aff_apply]

section Split

variable {p : Poly X}
variable (L : Y →L[ℝ] X) (M : Z →L[ℝ] X) (x : X)

/-- Split rule for evaluation on affine subspaces: finite sums. -/
theorem split_sum
    {ι : Type*} (s : Finset ι) (l : ι → Poly Y) (r : ι → Poly Z)
    (h : ∀ y z, p (x + L y + M z) = ∑ i ∈ s, l i y * r i z)
    (A : DiffOp Y) (B : DiffOp Z) (y : Y) (z : Z)
    : ((push L A * push M B) • p) (x + L y + M z) = ∑ i ∈ s, (A • l i) y * (B • r i) z := by
  have h₁ (y : Y) : (push M B • p) (x + L y + M z) = ∑ i ∈ s, l i y * (B • r i) z := by
    rw [push_smul_eval (q := ∑ i ∈ s, l i y • r i)]
    · rw [Finset.smul_sum, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm B, smul_apply]
    · intro z
      simp [h]
  rw [mul_smul, add_right_comm x, push_smul_eval (q := ∑ i ∈ s, (B • r i) z • l i)]
  · rw [Finset.smul_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm A, smul_apply, mul_comm]
  · intro y
    rw [add_right_comm, h₁, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, mul_comm]

end Split

end Poly
end OAI.NumberTheory.BSD.RADCOM.Eul
