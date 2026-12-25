/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/--
If no point of a convex set is negative in every coordinate, some probability weights make every
point nonnegative on average. This is Sion's minimax theorem for `p, x ↦ -∑ i, p i * x i`, with `p`
in the simplex and `x` in the set.
-/
theorem frequencies (s : Set (ι → ℝ)) (cs : Convex ℝ s) (no : ∀ x ∈ s, ¬ ∀ i, x i < 0)
    : ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ x ∈ s, 0 ≤ ∑ i, p i * x i := by
  classical
  let D : Set (ι → ℝ) := convexHull ℝ (Set.range fun i => Pi.single i 1)
  have cD : Convex ℝ D := convex_convexHull ..
  have kD : IsCompact D := (Set.finite_range _).isCompact_convexHull ℝ
  have vertex i : Pi.single i 1 ∈ D := subset_convexHull _ _ ⟨i, rfl⟩
  have weights : D ⊆ {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
    refine convexHull_min ?_ fun p hp q hq a b ha hb hab => ⟨fun i => ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single_nonneg.mpr zero_le_one, by simp⟩
    · exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, hab]
  by_contra! bad
  let B := -dotProductBilin (m := ι) ℝ ℝ (A := ℝ)
  have cB x : Continuous (B · x) := (B.flip x).continuous_of_finiteDimensional
  obtain ⟨T, hT⟩ := (LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset
    kD (f := fun x => (B · x)) (I := s) (c := 0)
      fun x _ => (cB x).lowerSemicontinuous.lowerSemicontinuousOn _).mp <|
    Set.disjoint_left.mpr fun p hp h => by
      obtain ⟨x, hx, lt⟩ := bad p (weights hp).1 (weights hp).2
      have := Set.mem_iInter₂.mp h x hx
      simp [B, dotProductBilin, dotProduct] at this
      linarith
  obtain ⟨y, hy, h⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (Y := s) (f := (B · ·)) (t := 0)
    ⟨_, vertex (Classical.arbitrary ι)⟩ kD
    (fun x _ => (cB x).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x _ => ((B.flip x).convexOn cD).quasiconvexOn) cs
    (fun p _ => (B p).continuous_of_finiteDimensional.upperSemicontinuous.upperSemicontinuousOn _)
    (fun p _ => ((B p).concaveOn cs).quasiconcaveOn) cD
    (T.finite_toSet.image Subtype.val) (by simp) (by simpa using hT)
  exact no y hy fun i => by simpa [B, dotProductBilin] using h _ (vertex i)

end OAI.NumberTheory.EllipticRank.Inv.Palette
