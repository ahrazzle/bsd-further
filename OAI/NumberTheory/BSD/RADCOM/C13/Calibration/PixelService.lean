/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Defs

/-!
# Comparison of pixels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet

variable {T : Tower} {C : Sheet}

/--
Slice of a pixel after tensoring by spectator: more precisely a slice of
G compares with F tensored by S, with weakening of the constraint
according to the displayed inequality of **kernels** (quotient of G is
smaller). Compare on a cofinal set only.
-/
structure Compare
    [C.Tensor] [C.Rectangle]
    (F : Pen T C) (X l r : HMat ℕ → C.Cut) (S : C.Ob) (G : Pen T C) (X' l' r' : HMat ℕ → C.Cut)
    (c : HMat ℕ) (D : Set (HMat ℕ)) (e : HMat ℕ → C.Arr)
    : Prop where
  subset : F.supp ⊆ G.supp
  shift : c.Width G.supp
  cofinal : Pen.Cofinal F.supp D
  mem {b} : b ∈ D → b ∈ F.dom ∧ b + c ∈ G.dom
  iso : (F.tensR S).IsoOn (G.slice F.supp c) e D
  cone {b} : b ∈ D → (e b).map (X b * S.full) ≤ X' (b + c)
  left {b} : b ∈ D → (e b).map (l b * S.full) = l' (b + c)
  right {b} : b ∈ D → (e b).map (r b * S.full) = r' (b + c)

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
