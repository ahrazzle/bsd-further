/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Bank
public import OAI.NumberTheory.BSD.RADCOM.C14.Returns

/-!
# Thin cones from translated loom
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

def Mix.wing {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a) (c : ℚ) (x : Mix.Post a) (b : ℚ)
    : Compare.Wing W T.E.dyadic where
  obj := M.host c x b
  pkt g t := M.bpacket x.fr (b • x.ray c) x.z g (t * b)

namespace Compare
open Mix Translation

end Compare
end OAI.NumberTheory.BSD.RADCOM
