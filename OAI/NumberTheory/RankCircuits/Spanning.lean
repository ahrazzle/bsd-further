/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Selecting from a spanning family

If a family of vectors or functionals detects everything in a finite dimensional
space, then it spans, so finitely many of its members already do.
-/

public section

namespace OAI.NumberTheory.RankCircuits

/-- Finitely many members of a separating family of functionals already separate:
choose finitely many that span all of them. -/
theorem finite_tests
    {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (l : ι → (V →ₗ[K] K)) (sep : ∀ v, (∀ i, l i v = 0) → v = 0) :
    ∃ s : Finset ι, ∀ v, (∀ i ∈ s, l i v = 0) → v = 0 := by
  classical
  obtain ⟨t, ht, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) (Set.range l)).mp
    (IsNoetherian.noetherian _)
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp (Set.image_univ ▸ ht)
  refine ⟨s, fun v hv => sep v fun i => ?_⟩
  have le : Submodule.span K (s.image l : Set (V →ₗ[K] K)) ≤ LinearMap.ker (LinearMap.applyₗ v) :=
    Submodule.span_le.mpr (by simpa [Set.subset_def] using hv)
  exact le (e ▸ Submodule.subset_span ⟨i, rfl⟩)

/-- A separating family of functionals gives coordinates: every vector is recovered
linearly from the values of finitely many of them. -/
theorem finite_coordinates
    {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (l : ι → (V →ₗ[K] K)) (sep : ∀ v, (∀ i, l i v = 0) → v = 0) :
    ∃ (s : Finset ι) (u : s → V), ∀ v, ∑ i : s, l i v • u i = v := by
  classical
  obtain ⟨s, h⟩ := finite_tests l sep
  obtain ⟨g, hg⟩ := (LinearMap.pi fun i : s => l i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun v hv => h v fun i hi => congrFun hv ⟨i, hi⟩)
  refine ⟨s, fun i => g fun j => if i = j then 1 else 0, fun v => ?_⟩
  exact (g.pi_apply_eq_sum_univ _).symm.trans (LinearMap.congr_fun hg v)

open Matrix in
/-- A family of vectors in `ι → K` that is orthogonal to no nonzero vector contains the
rows of an invertible matrix: it spans, so it contains a basis. -/
theorem exists_det_ne_zero {K ι S : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : S → ι → K) (h : ∀ v : ι → K, (∀ s, v ⬝ᵥ f s = 0) → v = 0) :
    ∃ a : ι → S, (Matrix.of fun i => f (a i)).det ≠ 0 := by
  have span : Submodule.span K (Set.range f) = ⊤ := by
    by_contra ne
    obtain ⟨g, hg, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
    obtain ⟨v, rfl⟩ := (dotProductEquiv K ι).surjective g
    exact hg (by rw [h v fun s => le (Submodule.subset_span ⟨s, rfl⟩), map_zero])
  obtain ⟨b, mem, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range f)
  choose a ha using mem
  let e : ι ≃ Fin (Module.finrank K (Submodule.span K (Set.range f))) :=
    Fintype.equivFinOfCardEq (by rw [span, finrank_top, Module.finrank_fintype_fun_eq_card])
  refine ⟨a ∘ e, ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp ?_)).ne_zero⟩
  convert li.comp e e.injective
  exact funext fun i => ha _

end OAI.NumberTheory.RankCircuits
