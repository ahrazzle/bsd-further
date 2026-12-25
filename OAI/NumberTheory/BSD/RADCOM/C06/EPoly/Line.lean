/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Change notice: use derivation identities on the generators of Poly. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Poly
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Scalar restriction

`Poly.line x v p` is the ordinary polynomial `t ↦ p (x + t • v)`.
The directional derivative is polynomial because it is the coefficient of
degree one in this restriction.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul
namespace Poly

open Polynomial

private def scalarInv : Polynomial ℝ →ₐ[ℝ] Poly ℝ := aeval (lin (ContinuousLinearMap.id ..))

private theorem scalarInv_apply (p : Polynomial ℝ) (t : ℝ) : scalarInv p t = p.eval t := by
  rw [scalarInv, ← ev_apply, ← aeval_algHom_apply, coe_aeval_eq_eval, ev_apply, lin_apply]
  rfl

private theorem scalarInv_bijective : Function.Bijective scalarInv := by
  constructor
  · intro p q h
    apply Polynomial.funext
    intro t
    rw [← scalarInv_apply, ← scalarInv_apply, h]
  · have hlin (L : ℝ →L[ℝ] ℝ) : lin L ∈ scalarInv.range := by
      refine ⟨X * C (L 1), Poly.ext fun t => ?_⟩
      change scalarInv (X * C (L 1)) t = _
      rw [scalarInv_apply, eval_mul, eval_X, eval_C, lin_apply]
      simpa only [smul_eq_mul, mul_one] using (map_smul L t (1 : ℝ)).symm
    intro p
    show p ∈ scalarInv.range
    induction p using Poly.induction with
    | algebraMap r => exact scalarInv.range.algebraMap_mem r
    | lin L => exact hlin L
    | add p q hp hq => exact add_mem hp hq
    | mul p q hp hq => exact mul_mem hp hq

/-- Scalar polynomials are ordinary polynomials. -/
def scalar : Poly ℝ ≃ₐ[ℝ] Polynomial ℝ := (AlgEquiv.ofBijective scalarInv scalarInv_bijective).symm

@[simp]
theorem scalar_symm_apply (p : Polynomial ℝ) (t : ℝ) : scalar.symm p t = p.eval t :=
  scalarInv_apply ..

@[simp]
theorem eval_scalar (p : Poly ℝ) (t : ℝ) : (scalar p).eval t = p t := by
  rw [← scalar_symm_apply, AlgEquiv.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a line, `t ↦ p (x + t • v)`. -/
def line (x v : E) : Poly E →ₐ[ℝ] Polynomial ℝ :=
  scalar.toAlgHom.comp (aff (ContinuousLinearMap.toSpanSingleton ℝ v) x)

variable (x v : E) (p q : Poly E)

@[simp]
theorem eval_line (t : ℝ) : (line x v p).eval t = p (x + t • v) := by simp [line]

@[simp]
theorem coeff_zero_line : (line x v p).coeff 0 = p x := by simp [coeff_zero_eq_eval_zero]

theorem line_const (r : ℝ) : line x v (algebraMap _ _ r) = C r := by
  rw [AlgHom.commutes, algebraMap_eq]

theorem line_lin (L : E →L[ℝ] ℝ) : line x v (lin L) = C (L x) + X * C (L v) := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_add, eval_mul, eval_X, eval_C, eval_C, lin_apply, map_add, map_smul,
    smul_eq_mul]

/-- Line coefficients are polynomial in both arguments (or any polynomial parameters). -/
theorem isPoly_coeff_line
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x v : F → E} (hx : ∀ L : E →L[ℝ] ℝ, IsPoly (fun y => L (x y)))
    (hv : ∀ L : E →L[ℝ] ℝ, IsPoly (fun y => L (v y)))
    (n : ℕ)
    : IsPoly (fun y => (line (x y) (v y) p).coeff n) := by
  induction p using Poly.induction generalizing n with
  | algebraMap r =>
    simp only [line_const]
    exact IsPoly.const _
  | lin L =>
    simp only [line_lin, coeff_add, coeff_C, coeff_mul_C]
    refine IsPoly.add ?_ (IsPoly.mul (IsPoly.const _) (hv L))
    by_cases hn : n = 0
    · simpa [hn] using hx L
    · simpa [hn] using (IsPoly.const (X := F) 0)
  | add p q hp hq =>
    simp only [map_add, coeff_add]
    exact (hp n).add (hq n)
  | mul p q hp hq =>
    simp only [map_mul, coeff_mul]
    exact IsPoly.sum fun i _ => (hp _).mul (hq _)

private theorem coeff_one_mul (p q : Polynomial ℝ)
    : (p * q).coeff 1 = p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  simp [Finset.sum_range_succ, add_comm]

private theorem isPoly_coeff_one : IsPoly (fun x => (line x v p).coeff 1) :=
  p.isPoly_coeff_line IsPoly.lin (fun _ => IsPoly.const _) 1

def directionalDerivation (v : E) : Derivation ℝ (Poly E) (Poly E) :=
  Derivation.mk'
    {
      toFun p := (isPoly_coeff_one v p).poly
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp
    }
    fun p q => by
      apply Poly.ext
      intro x
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [smul_eq_mul, add_apply, mul_apply, IsPoly.poly_apply, map_mul, coeff_one_mul,
        coeff_zero_line]
      ring

theorem directionalDerivation_apply : directionalDerivation v p x = (line x v p).coeff 1 :=
  IsPoly.poly_apply ..

@[simp]
theorem directionalDerivation_lin (L : E →L[ℝ] ℝ)
    : directionalDerivation v (lin L) = algebraMap ℝ (Poly E) (L v) :=
  Poly.ext fun x => by simp [directionalDerivation_apply, line_lin, coeff_add, coeff_C]

private theorem derivation_ext
    {D D' : Derivation ℝ (Poly E) (Poly E)} (h : ∀ L : E →L[ℝ] ℝ, D (lin L) = D' (lin L))
    : D = D' :=
  Derivation.ext fun p => by
    induction p using Poly.induction
      <;> simp only [Derivation.map_algebraMap, map_add, Derivation.leibniz, *]

/-- The generator of the differential-operator action in direction `v`. -/
def directional : E →ₗ[ℝ] Module.End ℝ (Poly E) where
  toFun v := (directionalDerivation v).toLinearMap
  map_add' v w :=
    congrArg Derivation.toLinearMap
      (show directionalDerivation (v + w) = directionalDerivation v + directionalDerivation w from
        derivation_ext fun L => by simp)
  map_smul' r v :=
    congrArg Derivation.toLinearMap
      (show directionalDerivation (r • v) = r • directionalDerivation v from
        derivation_ext fun L => by simp [Algebra.smul_def])

theorem directional_eq : directional v = (directionalDerivation v).toLinearMap := by rfl

theorem directional_commute (w : E) : Commute (directional v) (directional w) := by
  have h : ⁅directionalDerivation v, directionalDerivation w⁆ = 0 :=
    derivation_ext fun L => by simp [Derivation.commutator_apply]
  exact sub_eq_zero.mp (congrArg Derivation.toLinearMap h)

end Poly

end OAI.NumberTheory.BSD.RADCOM.Eul
