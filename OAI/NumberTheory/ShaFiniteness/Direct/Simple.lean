/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Metric
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-!
# Grading a simple flag along blocks

Grading acts on each cut separately. It sends flags to block-split flags,
fixes those already split and cannot increase distance. Thus if `y` splits,
the path from `x` to `b.grF x` through `y` has length at most twice `dist x y`.

To keep the graded flag simple in the same basis lattice, it suffices to
keep each graded cut there. The masks and gluing below use only joins and
meets of the old cuts and blocks.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι)

section
variable [LinearOrder ι]

lemma grade_grade : Grade 1 b.grade where
  nonneg := zero_le_one
  top := b.split_top.grade
  mono := b.mono_grade
  len_eq _ := by rw [len_grade, one_mul]

variable [FlagTheory.{u}]

lemma cut_grF (x : F L) (t : ℝ) : cut (b.grF x) t = b.grade (cut x t) :=
  b.grade_grade.toPush.cut_push x t

lemma fits_grF (x : F L) : b.Fits (b.grF x) := by
  intro t
  rw [cut_grF]
  apply split_grade

lemma Fits.grF {b : Blocks L ι} {x} (hx : b.Fits x) : b.grF x = x :=
  cut_ext fun t => (b.cut_grF ..).trans (hx t).grade

lemma dist_sq_grF (x y : F L) : dist (b.grF x) (b.grF y) ^ 2 ≤ dist x y ^ 2 :=
  (b.grade_grade.toPush.dist_push_sq_le x y).trans_eq (one_mul _)

end

section
variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb

lemma glue_mem {A : ι → L} (h : ∀ i, A i ∈ D) : b.glue A ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.infClosed (hb i) (h i)

lemma mask_mem (s : Set ι) : b.mask s ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.supClosed.iSup_mem hD.bot_mem fun _ => hb i

lemma grade_mem [LinearOrder ι] {X} (h : X ∈ D) : b.grade X ∈ D :=
  b.glue_mem hD hb fun _ => hD.supClosed (b.mask_mem hD hb _) h

variable [FlagTheory.{u}] [LinearOrder ι]

lemma simpleOn_grF {x} (hx : SimpleOn D x) : SimpleOn D (b.grF x) :=
  hx.push b.grade_grade.toPush fun _ => b.grade_mem hD hb

end

end OAI.NumberTheory.ShaFiniteness.Blocks
