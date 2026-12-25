/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
-- OAI.NumberTheory.EllipticRank changes: use Ukulele
public import OAI.NumberTheory.RankCircuits.Marker.Orbit
public import OAI.NumberTheory.RankCircuits.Harp.DrivePerm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Archive
open NSA Igneous Square
variable (z : Archive) [z.Ukulele]

abbrev motionPlay : Sync.Play z.Z where
  toFun := z.motion
  map_one' := z.motion_one
  map_mul' := z.motion_mul

theorem motionPlay_apply (s) : z.motionPlay s = z.motion s := rfl

end Archive
end OAI.NumberTheory.RankCircuits
