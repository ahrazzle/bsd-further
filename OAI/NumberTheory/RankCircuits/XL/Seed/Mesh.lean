/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Stamp
public import OAI.NumberTheory.RankCircuits.Place

import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.Normal.Closure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Module

/-! Normal coordinates. -/

variable {K : Type} [Field K] [NumberField K]

def rails : Move (Deck K) (Arch K) where
  act g σ := σ.comp (g⁻¹.toAlgHom.toRingHom)
  one _ := RingHom.ext fun _ ↦ rfl
  mul _ _ _ := RingHom.ext fun _ ↦ rfl

lemma rails_apply (g : Deck K) (σ : Arch K) (x : K) :
    rails g σ x = σ (g⁻¹ x) := rfl

lemma rails_free (Q : Subgroup (Deck K)) (σ : Arch K) : rails.Free Q σ := by
  intro g _ h
  ext x
  apply σ.injective
  simpa [rails_apply] using (DFunLike.congr_fun h (g x)).symm

/-- Pair the embeddings of `K` into its Galois closure `L` with a normal element `θ` of `L`:
the coordinate of `x` at `σ` is the trace of `θ * σ x`. The conjugates of `θ` span `L`, so
nondegeneracy of the trace makes this injective. -/
lemma mesh_exists : ∃ f : K ≃ₗ[ℚ] (Arch K → ℚ), ∀ g : Deck K, ∀ x : K, ∀ σ,
    f (g x) σ = f x (rails g⁻¹ σ) := by
  let L := IntermediateField.normalClosure ℚ K ℂ
  have : Normal ℚ L := (Algebra.IsAlgebraic.isNormalClosure_normalClosure
    fun _ ↦ IsAlgClosed.splits _).normal
  have : IsGalois ℚ L := ⟨⟩
  let e : (K →ₐ[ℚ] L) ≃ Arch K :=
    (normalClosure.algHomEquiv ℚ K ℂ).trans (RingHom.equivRatAlgHom K ℂ).symm
  let b := IsGalois.normalBasis ℚ L
  let f : K →ₗ[ℚ] (Arch K → ℚ) := LinearMap.pi fun σ ↦
    Algebra.traceForm ℚ L (b 1) ∘ₗ (e.symm σ).toLinearMap
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let s := e.symm (Classical.arbitrary _)
    have h : (Algebra.traceForm ℚ L).flip (s x) = 0 := b.ext fun τ ↦ by
      have h : Algebra.trace ℚ L (b 1 * e.symm (e (τ⁻¹.toAlgHom.comp s)) x) = 0 := congrFun hx _
      rw [e.symm_apply_apply, ← Algebra.trace_eq_of_algEquiv τ, map_mul] at h
      change Algebra.trace ℚ L (b τ * s x) = 0
      rw [IsGalois.normalBasis_apply]
      simpa using h
    exact (map_eq_zero s).mp ((traceForm_nondegenerate ℚ L).2 _ (DFunLike.congr_fun h))
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq f hi
    (by rw [finrank_fintype_fun_eq_card]; exact (Embeddings.card K ℂ).symm), fun _ _ _ ↦ rfl⟩

def mesh : K ≃ₗ[ℚ] (Arch K → ℚ) := mesh_exists.choose

lemma mesh_deck (g : Deck K) (x : K) (σ : Arch K) :
    mesh (g x) σ = mesh x (rails g⁻¹ σ) := mesh_exists.choose_spec ..

def railBasis : Basis (Arch K) ℚ K := Basis.ofEquivFun mesh

lemma mesh_repr (x : K) (σ : Arch K) : railBasis.repr x σ = mesh x σ := rfl

lemma mesh_sum (x : K) : ∑ σ, mesh x σ • railBasis σ = x :=
  railBasis.sum_repr x

lemma mesh_trace (x : K) (σ : Arch K) :
    mesh x σ = Algebra.trace ℚ K (x * railBasis.traceDual σ) := by
  rw [← mesh_repr, ← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply]
  simp
