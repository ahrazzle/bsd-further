/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Studio
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Offset

/-!
# Inputs to the movie studio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Projections

def window (π : Projections W E) (s : Finset ℕ) : Projections W E :=
  fun A => π (offset s A)

/-- Global system of singleton projectors, compatible with the finite symmetries. -/
structure Sharp (π : Projections W E) (d : State W P E) : Prop where
  proj {A v} : Width A → Row v → ∀ B w g b,
    (π A B w v g b).ProjOn ((W.gv P (.slot B w)).ob (d.ob A)) (d.cut A B w v g b)
  correct (s) : (π.window s).Correct (d.window s) s
  equiv (σ : FPerm) {A v} : Width A → Row v → ∀ B w g b,
    let k := (W.gv P (.slot B w)).arr (d.perm σ A)
    k ⊚ π A B w v g b =
      π (A.ren σ) B w (v.renR σ) g b ⊚ k

end Projections

/-- On the quiver lanes with padding, after slot evaluation, the formula
for projectors gives an endomorphism of representations. -/
def Spotlight (d : State W P E) (M : Meter W) (π : Projections W E) : Prop :=
  ∀ ⦃A v⦄, Width A → Row v → ∀ B w g b,
    let r := (d.atWidth M A).map (W.gv P (.slot B w))
    r.Hom r (atView M π A B w v g b)

omit [W.Coords] in
def Base {M : Meter W} {C : Sheet} (r : Rep M.Q C) (S : C.Ob) : Prop :=
  ∃ l, Lane.dev l.1 = 0 ∧ S = r.ob l

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
