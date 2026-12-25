/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

namespace Stage

variable (S : Stage s Ω a)

/--
Regular first variation at Z: probe degrees are a Hermitian
quadratic form and give rank derivatives in positive directions.
-/
structure Slope (Z : HMat D) (U : S.Tpl) (Q : HMat D) : Prop where
  quad (x) : S.h Z x U = Q.quad x
  deriv {Y : HMat D} (hY : 0 ≤ Y)
    : HasDerivWithinAt (fun t : ℝ => S.ρ (Z + t • Y) U) ⟪Q, Y⟫ (Set.Ici 0) 0

/--
Two-step approximation hypothesis of the secant lift.

`U` is the reference term and `j` is a permitted distance from `U`.
`k i` is the target *cost* (minus degree) on the `i`th basis vector.

The lower penalty `t` securing the lower bound is fixed given slack `η`.
Then for each accuracy `δ`, choose `V` within `j` of `U`.
After any higher penalty `r` is specified,
find a further approximation `V'` within `δ` of `V` witnessing
agreement in the two tests.
-/
def Ready (U : S.Tpl) (j : ℝ) (k : D → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ t > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ (T : Stage s Ω a) (e : S.Ext T) (V : T.Tpl),
    T.dist 0 V (e.lift U) ≤ j
      ∧ ∀ r > t, ∃ (T' : Stage s Ω a) (e' : T.Ext T') (V' : T'.Tpl),
        T'.dist 0 V' (e'.lift V) ≤ δ ∧ (∀ i, k i - η ≤ T'.F 0 (QMat.unitCol i) V' t t)
          ∧ (∀ i, T'.F 0 (QMat.unitCol i) V' r r ≤ k i + η)

end Stage

end OAI.NumberTheory.BSD.RADCOM.C10
