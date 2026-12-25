/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.DiagonalLaw
import OAI.NumberTheory.BSD.RADCOM.Midpoint
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Sphere

/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
PatchHull SegmentAdditivity TriangleAdditivity PriceContinuity MinkowskiDensity

Citations in source comments (e.g. “manuscript”) as in those originals.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

/-! # Adding a segment to a polytope

Take a copy of the vertex set and its translate. Gluing two such pairs
along their common translate doubles the displacement. Any shortfall in
the price increase would double too, but the two endpoints bound it.
-/

namespace DiagonalPrice

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

variable [NormedSpace ℝ E]

/-- Moving one extra site gives a convex price sublevel set. -/
private theorem price_union_of_subset_convexHull {δ : Finset E → ℝ}
    (hj : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    rw [Finset.union_insert, ← ih (fun _ hy ↦ hT (Finset.mem_insert_of_mem hy))]
    let U := S ∪ T
    let L := {w : E | δ (insert w U) ≤ δ U}
    have hSL : (S : Set E) ⊆ L := fun x hx ↦ by
      simp [L, Finset.insert_eq_of_mem (show x ∈ U from Finset.mem_union_left T hx)]
    refine le_antisymm ?_ (hmono (hS.mono Finset.subset_union_left) (Finset.subset_insert ..))
    suffices hCL : Convex ℝ L from convexHull_min hSL hCL (hT (Finset.mem_insert_self z T))
    intro x hx y hy a b ha hb hab
    let P := U.image (fun s ↦ (s, s))
    have h := hj (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) U) ≤ δ U
    calc
      _ ≤ a * δ (insert x U) + b * δ (insert y U) := h
      _ ≤ a * δ U + b * δ U :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/--
For a translation-invariant, monotone, intersecting-submodular price which is
subadditive for Minkowski addition and agrees with distance on pairs, adding
a segment of displacement `v` increases the price by exactly `‖v‖`.
-/
theorem price_add_segment
    (δ : Finset E → ℝ) (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty)
    (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  let A (w : E) := S ∪ (S + {w})
  let gap (w : E) := δ S + ‖w‖ - δ (A w)
  refine sub_nonpos.mp (BSD.RADCOM.le_of_double (P := fun _ : E => True)
    (f := gap) (B := δ S) (x := v) ?_ ?_ trivial)
  · intro w _
    -- The two endpoints alone cost ‖w‖.
    obtain ⟨x, hx⟩ := hS
    have pair : ({x, x + w} : Finset E) ⊆ A w :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hx,
        Finset.singleton_subset_iff.mpr (Finset.mem_union_right _
          (Finset.add_mem_add hx (Finset.mem_singleton_self _)))⟩
    have lower := hmono (Finset.insert_nonempty _ _) pair
    rw [hpair, dist_eq_norm', add_sub_cancel_left] at lower
    unfold gap
    linarith only [lower]
  · intro w _
    refine ⟨w + w, trivial, ?_⟩
    -- The middle translate is counted twice. Keep only the two outer copies.
    have mid : S + {w} ⊆ A w ∩ (A w + {w}) :=
      Finset.subset_inter Finset.subset_union_right
        (Finset.add_subset_add_right Finset.subset_union_left)
    have outer : A (w + w) ⊆ A w ∪ (A w + {w}) := by
      unfold A
      rw [← Finset.singleton_add_singleton, ← add_assoc]
      exact Finset.union_subset_union Finset.subset_union_left
        (Finset.add_subset_add_right Finset.subset_union_right)
    have ne := hS.add (Finset.singleton_nonempty w)
    have glue := hsubmod (ne.mono mid)
    have middle := hmono ne mid
    have ends := hmono (hS.mono Finset.subset_union_left) outer
    rw [htrans (A w) (hS.mono Finset.subset_union_left)] at glue
    rw [htrans S hS] at middle
    have twice : ‖w + w‖ = 2 * ‖w‖ := by
      rw [← two_smul ℝ w, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    unfold gap
    linarith only [glue, middle, ends, twice]

end DiagonalPrice

/-! # Adding a triangle to a polytope

Adding a triangle and then its negative has the same effect as adding the
segments along its three oriented edges. Segment additivity and the planar
triangle law therefore force additivity upon just the first addition.
-/

namespace DiagonalPrice

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

/--
Differences of triangle vertices are precisely the subset sums of the three
oriented edge vectors. The identity also holds for degenerate triangles.
-/
theorem triangle_add_neg_eq_segments (x y z : E)
    : ({x, y, z} : Finset E) + {-x, -y, -z}
      = ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto

/--
For a subadditive price with exact segment additivity and the half-perimeter
upper bound, adding a triangle costs exactly its half-perimeter.
-/
theorem price_add_triangle
    (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} ≤ (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty)
    (x y z : E)
    : δ (S + {x, y, z}) = δ S + (dist x y + dist y z + dist z x) / 2 := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  exact le_antisymm ((hsubadd S T hS hT).trans (add_le_add_right hpriceT _))
    (by change _ ≤ δ (S + T); change δ U ≤ _ at hpriceU; linarith only [h₂, hpriceU])

end DiagonalPrice

/-! # Uniform support bounds control polytope prices

A fixed polytope containing the unit ball absorbs errors in support values.
Separation of a point from a finite convex hull detects inclusion by testing
against unit vectors.
-/

namespace DiagonalPrice

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit
    (T : Finset E) (hT : T.Nonempty)
    (x : E) (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫)
    : x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))

private theorem subset_hull_add_of_support_le
    (S T Q : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ) (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε)
    : (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one, hr]
      using hl.trans (h u hus)

/--
Uniform support approximation on the unit sphere bounds the price error by
the same error times the price of a fixed polytope containing the unit ball.
-/
theorem exists_price_lipschitz_of_jointConvex
    (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ) (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r → δ (S.image (r • ·)) = r * δ S)
    : ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) → |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ :=
    (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
      (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir
      (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε)
      : δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A
        ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) :=
        price_add_le_of_jointConvex δ hjoint hscale B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end

end DiagonalPrice

namespace DiagonalPrice

open Metric
open scoped Classical

private theorem dense_span_triangleSupports
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    : Dense (Submodule.span ℝ (triangleSupports E) : Set C(sphere (0 : E) 1, ℝ)) := by
  apply (OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments.dense_triangles E).mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_mono
  rintro _ ⟨v, w, h⟩
  refine ⟨0, v, w, ?_⟩
  ext x
  simp only [h, sphereSupport, ContinuousMap.coe_mk, support,
    Finset.sup'_insert (Finset.insert_nonempty ..),
    Finset.sup'_insert (Finset.singleton_nonempty ..), Finset.sup'_singleton, inner_zero_right,
    max_assoc]

end DiagonalPrice

/-! # From triangle support density to the homogeneous flat diagonal law

Adding a triangle leaves the difference between price and Gaussian mean
width unchanged. This lets us shift the support-norm estimate by any signed
triangle support, hence by their full linear span. Density then forces the
difference to vanish on every polytope.
-/

namespace DiagonalPrice

open Metric MeasureTheory ProbabilityTheory Filter
open scoped Pointwise Classical Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/--
Triangle additivity identifies a support-Lipschitz price on the homogeneous
flat once the continuous triangle supports have dense linear span.
-/
theorem price_eq_meanWidth_of_dense_triangleSupports
    (hdense : Dense (Submodule.span ℝ (triangleSupports E) : Set C(sphere (0 : E) 1, ℝ)))
    (δ : Finset E → ℝ) (hzero : δ {0} = 0)
    (hadd : ∀ (S : Finset E),
      S.Nonempty → ∀ a b c : E, δ (S + {a, b, c}) = δ S + (dist a b + dist b c + dist c a) / 2)
    (hL : ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) → |δ S - δ T| ≤ C * ε)
    (S : Finset E) (hS : S.Nonempty)
    : δ S = meanWidth S hS := by
  let D (P : Finset E) (hP : P.Nonempty) := δ P - meanWidth P hP
  have tri (P : Finset E) (hP : P.Nonempty) (a b c : E)
      : D (P + {a, b, c}) (hP.add (Finset.insert_nonempty _ _)) = D P hP := by
    simp only [D, hadd P hP, meanWidth_add P _ hP (Finset.insert_nonempty _ _), meanWidth_triangle]
    ring
  have h0 : D {0} (Finset.singleton_nonempty _) = 0 := by
    have hw := meanWidth_triangle (0 : E) 0 0
    simp at hw
    simp [D, hzero, hw]
  obtain ⟨C, hC⟩ := hL
  let A := Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E
  have hbound (ε : ℝ) (hε : 0 < ε) : |D S hS| ≤ (C + A) * ε := by
    -- Translate the error estimate itself through the span. A signed triangle
    -- can be absorbed on the two sides without changing either defect.
    let B (g : C(sphere (0 : E) 1, ℝ)) :=
      ∀ (P Q : Finset E) (hP : P.Nonempty) (hQ : Q.Nonempty),
        ‖sphereSupport P hP - sphereSupport Q hQ - g‖ ≤ ε → |D P hP - D Q hQ| ≤ (C + A) * ε
    have base : B 0 := by
      intro P Q hP hQ h
      rw [sub_zero] at h
      have close (u : E) (hu : u ∈ sphere (0 : E) 1) : |support P hP u - support Q hQ u| ≤ ε :=
        ((sphereSupport P hP - sphereSupport Q hQ).norm_coe_le_norm ⟨u, hu⟩).trans h
      unfold D
      rw [sub_sub_sub_comm, add_mul]
      exact (abs_sub _ _).trans
        (add_le_add (hC ε hε P Q hP hQ close) (abs_meanWidth_sub_le P Q hP hQ close))
    have shift (g) (hg : g ∈ Submodule.span ℝ (triangleSupports E)) : ∀ t, B t → B (t + g) := by
      induction hg using Submodule.closure_induction with
      | zero => simp
      | add x y _ _ hx hy =>
        intro t ht
        rw [← add_assoc]
        exact hy _ (hx t ht)
      | smul_mem r f hf =>
        obtain ⟨a, b, c, rfl⟩ := hf
        let T (s : ℝ) : Finset E := {s • a, s • b, s • c}
        have ne (s) : (T s).Nonempty := Finset.insert_nonempty _ _
        have scaled (s : ℝ) (hs : 0 ≤ s)
            : sphereSupport (T s) (ne s)
              = s • sphereSupport {a, b, c} (Finset.insert_nonempty _ _) := by
          ext u
          change support (T s) (ne s) (u : E)
            = s * support {a, b, c} (Finset.insert_nonempty _ _) (u : E)
          simpa [T, Finset.image_insert] using
            support_smul {a, b, c} (Finset.insert_nonempty _ _) (u : E) hs
        obtain ⟨s, u, hs, hu, rfl⟩ : ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ r = s - u :=
          ⟨_, _, posPart_nonneg r, negPart_nonneg r, (posPart_sub_negPart r).symm⟩
        intro t ht P Q hP hQ h
        rw [← tri P hP (u • a) (u • b) (u • c), ← tri Q hQ (s • a) (s • b) (s • c)]
        apply ht (P + T u) (Q + T s) (hP.add (ne u)) (hQ.add (ne s))
        rw [sphereSupport_add P _ hP (ne u), sphereSupport_add Q _ hQ (ne s), scaled _ hu,
          scaled _ hs]
        rw [sub_smul] at h
        have reorder (x y p q z : C(sphere (0 : E) 1, ℝ))
            : x + p - (y + q) - z = x - y - (z + (q - p)) := by
          abel
        rw [reorder]
        exact h
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (hdense (sphereSupport S hS)) ε hε
    rw [dist_eq_norm] at hd
    have bg : B g := by simpa only [zero_add] using shift g hg 0 base
    simpa only [h0, sub_zero] using
      bg S {0} hS (Finset.singleton_nonempty _)
        (by simpa only [sphereSupport_zero, sub_zero] using hd.le)
  have hz : |D S hS| ≤ 0 := by
    apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε ↦ (C + A) * ε)
    · simpa using
        (tendsto_const_nhds (x := C + A)).mul
          (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hbound ε hε
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

/--
For a homogeneous price, wire normalization and the half-perimeter upper
bound suffice for the flat diagonal law. The three edge segments of a triangle
sum to its difference body, forcing the upper bound to be attained.
-/
theorem homogeneousFlatLaw_of_triangle_le
    (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ) (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r → δ (S.image (r • ·)) = r * δ S)
    (hpair : ∀ a b : E, δ {a, b} = dist a b)
    (hupper : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty)
    : δ S = meanWidth S hS := by
  have hsingle (x : E) : δ {x} = 0 := by simpa using hpair x x
  have hsum := price_add_le_of_jointConvex δ hjoint hscale
  have htrans := price_translate_of_add_le δ hsum hsingle
  have hseg := price_add_segment δ hmono htrans hsubmod hsum hpair
  exact price_eq_meanWidth_of_dense_triangleSupports dense_span_triangleSupports δ (hsingle 0)
    (price_add_triangle δ hsum hseg hupper)
    (exists_price_lipschitz_of_jointConvex δ hjoint hmono hscale) S hS

end

end DiagonalPrice

end OAI.NumberTheory.Transcendence.TensorRate
