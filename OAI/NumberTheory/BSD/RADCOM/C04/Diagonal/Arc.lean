/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Grade
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice

/-!
# Arc laws

Further local laws used on a thin age grade. On a slice of positive
duration, we use duration coordinates normalized to the unit interval.
The power kernel is the vanishing kernel for projection to the
interval of that relative duration.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

namespace Slice

variable {W : Coh} [W.Zonal] (Z : Slice W)

def flag (A) (t) := Z.power A (t * Z.d)

def scale := Z.wt * Z.d

def shorten (t : ℝ) : Slice W := { Z with d := t * Z.d }

/-- Slice properties on one ambient bundle. -/
structure Laws (A : W.C.Ob) : Prop where
  pos : 0 < Z.scale
  mono {X Y} : W.Reg A X → W.Reg A Y → X ≤ Y → Z.take A X ≤ Z.take A Y
  line {X} : W.Reg A X → Line W.charge (Z.flag A) (Z.take A X) 1
  last : Z.flag A 1 = ⊥
  rate {X Y t}
    : W.Reg A X → W.Reg A Y → t ∈ Icc 0 1
      → growth W.charge (Z.flag A) (Z.take A X) (Z.take A Y) t = t * (Z.scale * (len X - len Y))
  reward {X Y}
    : W.Reg A X → W.Reg A Y
      → Z.reward A X Y = W.charge (Z.take A (X ⊔ Y)) - W.charge (Z.take A X ⊔ Z.take A Y)
  sub {X Y s t}
    : W.Reg A X → W.Reg A Y → 0 ≤ s → s < t → t ≤ 1
      → (Z.shorten (t - s)).take A X ≤ (Z.shorten (t - s)).take A Y
      → Z.flag A s ⊓ Z.take A X ≤ Z.flag A t ⊔ Z.take A Y

end Slice

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
