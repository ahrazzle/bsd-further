/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pi
public import OAI.NumberTheory.RankCircuits.Flags.Batch
public import OAI.NumberTheory.RankCircuits.Flags.Reads
public import OAI.NumberTheory.RankCircuits.Flags.Iso

/-!
# Assembling flag coordinates
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open HX.Obj
variable (V W : (C.views g).Obj) (I : NSA.Obj.{0}) [G.Small I]

structure Loom where
  iso : (Πₕ _ : I, V.carrier) ≃ₕ W.carrier
  unit : W.unit = G.res (hcard I) * V.unit

variable {V W I}

namespace Loom
variable (D : V.Loom W I)

def raw (x : I → V.carrier.Flag) (lx : Legal x := by legal) : W.carrier.Flag :=
  D.iso.move (Flag.pi x (by legal) lx)

@[legal] theorem legal_raw : Legal (@raw G g κ C V W I _ D) := by unfold raw; legal

variable [HFinite I] [Nonempty I]

variable [g.Small I]

variable {D} {p p' : (V.batch I).Pt} {q q' : W.Pt}

namespace Relation

end Relation

variable (D)

end Loom
end OAI.NumberTheory.RankCircuits.Arena.Obj
