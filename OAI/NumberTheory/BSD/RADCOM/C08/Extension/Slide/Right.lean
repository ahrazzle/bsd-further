/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs

/-!
Slide tensor with an NL pack.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet
namespace Diag
universe u

section
variable
  [UPTheory]
  {ι : Type u} [Small.{1} ι]
  {U : Ultrafilter ι} {W V D : Coh} [W.Here] [V.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}

def Slide.right (s : Slide F L G) (Q : Pack F L) : Slide F L G where
  host i := s.host i * Q.n i
  clear i := s.clear i * (Q.n i).whole
  slice z i := s.slice z i * (Q.n i).whole
  shadow := s.shadow * Q
  link z := s.link z * Q.b

end

end Diag

end OAI.NumberTheory.BSD.RADCOM
