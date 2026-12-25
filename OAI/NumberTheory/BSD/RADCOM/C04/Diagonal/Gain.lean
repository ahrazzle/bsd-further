/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Grade
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Thin
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Move
import OAI.NumberTheory.BSD.RADCOM.Subdivision
import Mathlib.Tactic.LinearCombination

/-!
# Three-point gain bound

The main term `award` is a linear combination of the three pairwise
contact bills (on a slightly smaller good set where disjointness is
assured). The bound on a thin age grade, `thin_gain`, works up to a
constant that may depend on the grade and the fixed third label. It
holds with any two moving labels and a tested cut in a depth step.

Here we assemble the bound from grades.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
open Filter OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Zonal] {E : Curve} {Ps S : GoodSet} {B : Box} {a : ℝ} {K : Kite W E}

private def Through
    (K : Kite W E) (S : GoodSet) (B : Box) (a : ℝ) (t : Step) (R : E.Point KB) (u : ℝ)
    : Prop :=
  ∃ c : ℝ, ∀ P Q,
    Triple S P Q R
      → ∀ D,
        W.Reg K.amb D → K.atDepth a P t.y ≤ D → D ≤ K.atDepth a P (t.y - t.s)
          → award S B a t P Q R (K.cod (K.age u)) (K.cod (K.age u ⊔ D))
            ≤ K.cost (K.age u ⊔ D) + K.cost (K.age u ⊔ K.atDepth a Q t.z) + c

private theorem through_zero (h : K.Laws Ps B a) (t : Step) (R : E.Point KB)
    : Through K S B a t R 0 := by
  refine ⟨0, ?_⟩
  intro P Q ht D hr _ _
  rw [h.age_zero, sup_of_le_left hr.le, sup_of_le_left (h.reg_at ht.qmem t.z).le, K.cod_full,
    K.cost_full]
  simp [award, Step.gain]

private theorem award_step
    (h : K.Laws Ps B a) (t : Step) (P Q R : E.Point KB) (g : Grade B) (D : W.G.Cut)
    : award S B a t P Q R (K.cod (K.age g.v)) (K.cod (K.age g.v ⊔ D))
      = award S B a t P Q R (K.mass g) (K.vol g (K.gr g D))
        + award S B a t P Q R (K.cod (K.age g.u)) (K.cod (K.age g.u ⊔ D)) := by
  unfold award
  rw [← Step.gain_add, K.mass_eq, h.vol_gr, sub_add_cancel, sub_add_cancel]

private theorem through_step
    (h : K.Laws Ps B a) (hs : S ≤ Ps)
    (t : Step) (R : E.Point KB) (g : Grade B)
    (hg : g.v - g.u ≤ a * t.s ^ 2) (ih : Through K S B a t R g.u)
    : Through K S B a t R g.v := by
  obtain ⟨c, hc⟩ := ih
  obtain ⟨d, hd⟩ := thin_gain h hg hs R
  refine ⟨c + d + 2 * K.cost (K.base g), ?_⟩
  intro P Q ht D hr hl hu
  specialize hd P Q ht (K.gr g D) (h.reg_gr g hr) (K.gr_mono g hl) (K.gr_mono g hu)
  specialize hc P Q ht D hr hl hu
  rw [award_step h]
  unfold gp at hd
  linear_combination hd + hc + h.cost_gr g hr + h.cost_gr g (h.reg_at ht.qmem t.z)

/-- The slot gain estimate, by grading in age. -/
theorem Laws.gain (h : K.Laws Ps B a) (hs : S ≤ Ps) (t : Step) (R : E.Point KB)
    : ∃ c : ℝ, ∀ P Q,
      Triple S P Q R
        → ∀ D,
          W.Reg K.amb D → K.atDepth a P t.y ≤ D → D ≤ K.atDepth a P (t.y - t.s)
            → award S B a t P Q R K.rank (K.cod D) ≤ K.cost D + K.cost (K.atDepth a Q t.z) + c := by
  have hp := mul_pos h.apos (pow_pos t.spos 2)
  obtain ⟨c, hc⟩ :=
    Subdivision.advance (P := Through K S B a t R) hp B.h_nonneg (through_zero h t R)
      (fun x y hx hxy hy => through_step h hs t R ⟨x, y, hx, hxy.le, hy⟩)
  simp only [h.age_end, K.cod_bot, bot_sup_eq] at hc
  exact ⟨c, hc⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
