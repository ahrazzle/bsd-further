/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ShortRank

@[expose] public section

namespace OAI.NumberTheory.RankCircuits
open BSD.RADCOM

open scoped Quaternion

/-- The scalar zero bound and the rank bound supplied by the cell tests.
The latter takes the actual rotation and its ramp law as inputs. -/
structure Arithmetic : Prop where
  rh : Zeta.RH ℚ
  upper (W : Curve) (a : ℕ) {B : EvalBase.{1}} {G : QGroup} (m : C09.Energy.Model B G) :
    (-1 : ℍ) ∈ G → m.R.Trace W.tr → C09.Energy.RampLaw W.tr a →
      Module.rank ℤ (W.weier ℚ).toAffine.Point ≤ (a : Cardinal)

end OAI.NumberTheory.RankCircuits
