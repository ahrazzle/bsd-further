/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Field

/-!
# Extending a partial derivation in characteristic zero
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

variable {K : Type} [Field K] [CharZero K]

private lemma smooth_injection (R : Type) [CommRing R] [IsDomain R] [Algebra R K]
    [FaithfulSMul R K] : Algebra.FormallySmooth R K := by
  let := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (FractionRing R) K
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth (FractionRing R) K :=
    .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  exact .comp _ (FractionRing R) _

/-- A derivation extends along `R ⊆ K`: smoothness makes `K ⊗ Ω[R] → Ω[K]` injective. -/
private lemma extend_derivation {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [FaithfulSMul R K] (d : Derivation ℤ R K) :
    ∃ δ : Derivation ℤ K K, ∀ x, δ (algebraMap R K x) = d x := by
  have := smooth_injection (K := K) R
  have hi : Function.Injective (KaehlerDifferential.mapBaseChange ℤ R K) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange ℤ R K x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨((d.liftKaehlerDifferential.liftBaseChange K).comp r).compDer (KaehlerDifferential.D ℤ K),
    fun x => ?_⟩
  have h : r (KaehlerDifferential.D ℤ K (algebraMap R K x)) = 1 ⊗ₜ KaehlerDifferential.D ℤ R x := by
    simpa using LinearMap.congr_fun hr (1 ⊗ₜ KaehlerDifferential.D ℤ R x)
  simp [h]

theorem extend_jet
    {B : Type} [CommRing B]
    (j : B →+* K) (hj : Function.Injective j)
    (Jet : B → B → Prop)
    (zero : Jet 0 0) (one : Jet 1 0) (add : ∀ {x y a b}, Jet x a → Jet y b → Jet (x + y) (a + b))
    (neg : ∀ {x a}, Jet x a → Jet (-x) (-a))
    (mul : ∀ {x y a b}, Jet x a → Jet y b → Jet (x * y) (x * b + a * y))
    (uniq : ∀ {a}, Jet 0 a → a = 0)
    : ∃ δ : Derivation ℤ K K, ∀ {x a}, Jet x a → δ (j x) = j a := by
  let R : Subring B := {
    carrier := {x | ∃ a, Jet x a}
    zero_mem' := ⟨_, zero⟩
    one_mem' := ⟨_, one⟩
    add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, add h k⟩
    neg_mem' := fun ⟨_, h⟩ => ⟨_, neg h⟩
    mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, mul h k⟩
  }
  have eq {x a b} (h : Jet x a) (k : Jet x b) : a = b := by
    rw [← sub_eq_zero, sub_eq_add_neg]
    exact uniq (by simpa using add h (neg k))
  choose D hD using fun x : R => x.2
  have : IsDomain B := hj.isDomain _
  let : Algebra R K := (j.comp R.subtype).toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    (hj.comp Subtype.val_injective)
  let d : Derivation ℤ R K := .mk'
    (AddMonoidHom.mk' (fun x => j (D x)) fun x y => by
      rw [← map_add, eq (hD (x + y)) (add (hD x) (hD y))]).toIntLinearMap
    fun x y => by
      change j (D (x * y)) = j x * j (D y) + j y * j (D x)
      rw [eq (hD (x * y)) (mul (hD x) (hD y)), map_add, map_mul, map_mul, mul_comm (j (D x))]
  obtain ⟨δ, hδ⟩ := extend_derivation d
  exact ⟨δ, fun {x a} h => (hδ ⟨x, a, h⟩).trans (congrArg j (eq (hD ⟨x, a, h⟩) h))⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
