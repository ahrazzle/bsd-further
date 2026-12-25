/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
Increment SpineConditioning PlacementConvexity PatchIncrement
TangentPrice PatchPrice EuclideanPrice

Citations in source comments (e.g. “manuscript”) as in those originals.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

/-!
# Intersecting submodularity of diagonal prices
-/

namespace DiagonalPrice

section Increments

variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)

/-- The price inequality for finite sets with nonempty intersection. -/
def IntersectingSubmodular : Prop :=
  ∀ ⦃A B : Finset α⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B

/--
Conditioning on more sites cannot increase the cost of a new site.
Monotonicity handles a site already present in the larger set.
-/
theorem price_increment_le_of_subset
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T) (hsub : IntersectingSubmodular δ)
    {I A : Finset α} (hI : I.Nonempty) (hIA : I ⊆ A)
    (z : α)
    : δ (insert z A) - δ A ≤ δ (insert z I) - δ I := by
  have h : I ⊆ A ∩ insert z I := Finset.subset_inter hIA (Finset.subset_insert ..)
  have h' := hsub (hI.mono h)
  rw [Finset.union_insert, Finset.union_eq_left.mpr hIA] at h'
  linarith only [h', hmono hI h]

end Increments

end DiagonalPrice

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace DiagonalPrice

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Joint convexity of diagonal prices along synchronized straight lines. -/
def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)),
    P.Nonempty
      → ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1
          → δ (P.image fun p ↦ a • p.1 + b • p.2)
            ≤ a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/--
On a homogeneous flat, interpolating a list indexed by the full product of
two vertex sets gives the subadditive inequality for their Minkowski sum.
-/
theorem price_add_le_of_jointConvex
    (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r → δ (S.image (r • ·)) = r * δ S)
    (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty)
    : δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT, Finset.product_image_snd hS]
    at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in
/-- Adding a singleton gives a translate, and adding its negative translates back. -/
theorem price_translate_of_add_le
    (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0)
    (S : Finset E) (hS : S.Nonempty)
    (v : E)
    : δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h :=
      hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _)) (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
        show ({0} : Finset E) = 0 by rfl]
      using h

end DiagonalPrice

end OAI.NumberTheory.Transcendence.TensorRate
