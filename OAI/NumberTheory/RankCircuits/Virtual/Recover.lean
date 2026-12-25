/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Virtual.Dominated
public import OAI.NumberTheory.RankCircuits.Virtual.Multiply
public import OAI.NumberTheory.RankCircuits.Virtual.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

/-- Lines carried along when cutting on path s. -/
def trail (T : Lines F) (x h : ℝ) (s : Gates F) : Lines F :=
  T ∪ s.image (fun f => f.line x (h-2))

variable {T : Lines F} {h a : ℝ}

lemma trail_mem {p} (hp : p ∈ T) : p ∈ trail T x h s :=
  Finset.mem_union_left _ hp

lemma trail_insert (f : Fence F) (s : Gates F) :
    trail T x h (insert f s) = insert (f.line x (h-2)) (trail T x h s) := by
  simp [trail]

lemma across (F : Frame S) {lo hi : ℝ} (l : 0 < lo) (r : 0 < hi)
    {P} (g : Glues F P) {U} (h : IsCell U)
    (out : ∀ V, IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∉ Ioo lo hi) → P V)
    (inside : ∀ V, lo < hi → IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∈ Ioo lo hi) → P V) :
    P U := by
  rcases lt_or_ge lo hi with m|m
  · have c : IsCut U F.H lo := ⟨h,F.H_ne_zero,fun _ => l.ne'⟩
    refine g c (out _ c.left inter_subset_left ?_) ?_
    · simp only [mem_inter_iff,mem_half,F.inner_H]; exact fun _ hk b => hk.2.not_gt b.1
    have d : IsCut (U ∩ half (-F.H) (-lo)) F.H hi :=
      ⟨c.flip.left,F.H_ne_zero,fun _ => r.ne'⟩
    apply g d
    · refine inside _ m d.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk => ⟨hk.1.2,hk.2⟩
    · refine out _ d.flip.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk b => hk.2.not_gt b.2
  · exact out _ h subset_rfl (by simp [Ioo_eq_empty_of_le m])

end World

end OAI.NumberTheory.RankCircuits.Virtual
