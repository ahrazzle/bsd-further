/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthDefs

/-!
# Families of kites for the three-point estimate

For a family of kites over boxes with subdivision and prefix
compatibility, all moving packet rectangles are light. This is
`Series.light`, proved in `Subdivide`.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet Set

variable {W : Coh} [W.Zonal] {E : Curve}

structure Series (K : Box → Kite W E) (Ps : GoodSet) (a : ℝ) : Prop where
  laws (B) : (K B).Laws Ps B a
  resize (B) : ∀ u ∈ Icc 0 B.h,
    let A := B.band.box u
    ∃ f : W.C.Arr, (f :ₒ (K B).amb ⟶ (K A).amb) ∧
      ∀ P ∈ E.labels, ∀ y,
        (K B).age u ⊔ (K B).pkt P y = (W.η.arr f).comap ((K A).pkt P y)
  split (B : Box) {ι : Type} [Fintype ι] {A : ι → Box} :
    B.Split A →
      (∑ i, (K (A i)).rank) = (K B).rank ∧
      ∃ f : ι → W.C.Arr, (∀ i, f i :ₒ (K B).amb ⟶ (K (A i)).amb) ∧
        (∀ X, X ≤ (K B).gen.full → (∀ i, X ≤ (W.η.arr (f i)).ker) → X = ⊥) ∧
        ∀ i, ∀ P ∈ E.labels, ∀ y,
          (W.η.arr (f i)).map ((K B).pkt P y) ≤ (K (A i)).pkt P y

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
