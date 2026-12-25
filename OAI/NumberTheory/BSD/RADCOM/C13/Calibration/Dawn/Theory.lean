/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Defs

/-!
# Tasks for profile pixel calibration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

namespace Target

variable {b : Bank} (x : Target b)

/-- Event tail and profile laws. -/
structure Form : Prop where
  fine : x.F.Fine
  supp : x.F.supp = x.axes
  dom : x.F.dom = x.tail
  pixel : Pixel x.F x.X x.l x.r
  dp {a c : HMat ℕ}
    : a.DP b.y → c.DP x.z → x.X (a + c) = ((b.v.loom a c).net b.B b.w).event b.B x.p x.ev

/-- Compare a paired system to the unary system with no offset. -/
def ComparesTo (u : Target b) (a : HMat ℕ) : Prop :=
  ∃ S c D e w, Compare u.F u.X u.l u.r S x.F x.X x.l x.r c D e ∧ w ∈ D ∧ w + c = a ∧ u.Spot w

end Target

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
