/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Defs

/-!
# Product compatibility

Rules for cylinders and jointly tilted degrees, proved for a winner by the
conditioning argument and used to expose intervals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} (Q : Carpet S)

structure Cylinders : Prop where
  reg_right {A} {x : Q.Cut A} : Q.Reg x → ∀ B, Q.Reg (Q.right x B)
  reg_left {B} {y : Q.Cut B} : Q.Reg y → ∀ A, Q.Reg (Q.left A y)
  right {A} {x : Q.Cut A}
    : Q.Reg x → ∀ B, Q.deg (Q.right x B) = Q.deg x * Q.rk B + len x * Q.total B
  left {B} {y : Q.Cut B} : Q.Reg y → ∀ A, Q.deg (Q.left A y) = Q.total A * len y + Q.rk A * Q.deg y

/-- Degree tilted by row and column tilts. -/
def joint {A B} (s : Tint (Q.Cut A)) (t : Tint (Q.Cut B)) :=
  (t.map (Q.left A)).add ((s.map (Q.right · B)).add (Q.D _))

structure Product : Prop extends Q.Cylinders, Q.Pure where
  call {A B} (s : Tint (Q.Cut A)) (t : Tint (Q.Cut B))
    : (Q.joint s t).slope.CallLE ((s.add (Q.D _)).slope * (t.add (Q.D _)).slope)

end OAI.NumberTheory.BSD.RADCOM.Carpet
