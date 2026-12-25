/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Project

/-!
# Splitting a half-space bound for a sum of open sets

The two proofs of multiplication for spectral bands use the same geometric
fact. Split the threshold at the supremum of the first projection.
Openness makes both bounds strict, even if the supremum is sharp.
-/

public section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U V : Set E}

/-- Move a short distance in the direction of the normal while staying inside U. -/
lemma push_inner (hu : IsOpen U) {u : E} (h : u ≠ 0) (x : E) (hx : x ∈ U) :
    ∃ y ∈ U, ⟪u, x⟫ < ⟪u, y⟫ := by
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • u ∈ U :=
    (show Continuous fun t : ℝ => x + t • u by fun_prop).continuousWithinAt
      (hu.mem_nhds (by simpa))
  obtain ⟨t, he, ht⟩ := (e.and eventually_mem_nhdsWithin).exists
  refine ⟨_, he, ?_⟩
  rw [inner_add_right, real_inner_smul_right]
  exact lt_add_of_pos_right _ (mul_pos ht (real_inner_self_pos.mpr h))

lemma split_threshold (hu : IsOpen U) (hv : IsOpen V) (nu : U.Nonempty) (nv : V.Nonempty)
    {u : E} (h : u ≠ 0) (b : ℝ) (g : U + V ⊆ half u b) :
    ∃ a : ℝ, U ⊆ half u a ∧ V ⊆ half u (b - a) := by
  let s := (fun x => ⟪u, x⟫) '' U
  have sn : s.Nonempty := nu.image _
  have ub {y} (hy : y ∈ V) : b - ⟪u, y⟫ ∈ upperBounds s := by
    rintro _ ⟨x, hx, rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [← inner_add_right]
    exact (show ⟪u, x + y⟫ < b from g (add_mem_add hx hy)).le
  refine ⟨sSup s, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨w, hw, e⟩ := push_inner hu h x hx
    exact e.trans_le (le_csSup ⟨_, ub nv.some_mem⟩ ⟨_, hw, rfl⟩)
  · obtain ⟨w, hw, e⟩ := push_inner hv h y hy
    exact e.trans_le (le_sub_comm.mp (csSup_le sn (fun _ h => ub hw h)))

end OAI.NumberTheory.RankCircuits.Virtual
