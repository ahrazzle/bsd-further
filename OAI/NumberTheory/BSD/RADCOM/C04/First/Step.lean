/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fee
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Steps along radices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR

section
variable (T : First) {d : Dim T.M} {w w' : ℝ}

/-- Step along a radix. -/
structure Step (p : Nat.Primes) (s : ℝ) (x : T.L d w) (y : T.L d w') : Prop where
  map : (T.rad d p s w' w).map y = x
  len : len y = len x

/-- Split a step into arms for a, b. -/
def Fork (p : Nat.Primes) (s : ℝ) (a b : T.L d w) (y : T.L d w') : Prop :=
  ∃ A : IMat d d,
    A.Small T.K s ∧ (T.mat A w' w).map y ≤ a ∧ (T.mat (IMat.radixMat d p s - A) w' w).map y ≤ b

/-- Two steps in two directions. -/
structure TwoStep (p q : Nat.Primes) (s : ℝ) {w''} (x : T.L d w) (y : T.L d w') (z : T.L d w'')
    : Prop where
  pxy : T.Step p s x y
  qxy : T.Step q s x y
  pyz : T.Step p s y z
  qyz : T.Step q s y z

end

end OAI.NumberTheory.BSD.RADCOM.First
