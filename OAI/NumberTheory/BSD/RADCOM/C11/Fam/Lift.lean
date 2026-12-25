/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Edge
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Manifold
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op

open AG Sheet Energy C11EC

section
variable
  {C : Sheet} [C.Linear KB]
  {W : C.Ob} {S : Shell C} {I : Type} [Fintype I]
  (P : Op W (mp I)) (c : (I → ℝ) → Chart S ℝ)

/--
Over a direction, actor point restricts to an edge with a
nonvanishing theta section, and that edge is pure transversely.
-/
def Directed (F : S.F) (d : I → ℤ) : Prop :=
  ∃ e : P.Edge (row 0 d),
    e.spot.LFrame (2 • theta) (e.spot.y.comap (kum 1))
      ∧ ∀ z : I → ℝ, (∑ i, (d i : ℝ) * z i) = 0 → P.Pure (c z) F e

variable [DecidableEq I] [C.Ab] (q : S.Shapes) (F : S.F)

/-- Lifting hypotheses. -/
structure Liftable : Prop where
  law (z) : (c z).Law
  full (z) : (c z).Full q
  strict : q.Strict
  reg {z z' A U} : (c z).Reg A U → (c z').Reg A U
  quad {A} : S.Ok A → ∃ D : SymMat I, ∀ z, (c z).d A = D.ev z z
  scalar (z) {A} : S.Ok A → ∀ r : KB, (c z).Integral A A ((S.η A).sca r)
  ok : S.Ok F
  eta : S.η F = W
  rational (z) : P.Rational (c z) F
  axes (i : I) : P.Directed c F (Pi.single i 1)
  shears (i : I)
    : ∃ j,
      i ≠ j ∧ P.Directed c F (Pi.single i 1 + Pi.single j 1)
        ∧ P.Directed c F (Pi.single i 1 + Pi.single j 2)

end

end OAI.NumberTheory.BSD.RADCOM.C11.Op
