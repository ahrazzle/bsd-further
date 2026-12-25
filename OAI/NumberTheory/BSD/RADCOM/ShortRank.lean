/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Model
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

open C09.Energy
open scoped Quaternion

/--
The two estimates used for the short model. The ramp law only needs
to hold for the rotation carrying the actual price and collision laws.
-/
structure PrimeEstimates (tr : Nat.Primes → ℤ) (a : ℕ) : Prop where
  rankin : RankinBound tr
  ramps {B : EvalBase.{1}} {G : QGroup} (m : Model B G) :
    (-1 : ℍ) ∈ G → m.R.Trace tr → OAI.NumberTheory.RankCircuits.Zeta.RH ℚ → RampLaw tr a

/-- Both inequalities for a short model, with the same trace and order. -/
def ShortRank : Prop :=
  ∀ (W : Curve) (a : ℕ), PrimeEstimates W.tr a →
    Module.rank ℤ (W.weier ℚ).toAffine.Point = (a : Cardinal)

end OAI.NumberTheory.BSD.RADCOM
