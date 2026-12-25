/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shuttle
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid

/-!
# Unary horizontals as threads
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

def jetWeft {W : Coh} [W.Coords] {Ps : GoodSet} (s : CombStage W Ps) (E : Curve) (t c : ℝ)
    : Weft s E.dyadic where
  obj := W.unary t c
  pkt g x := s.sp (W.unary t c) (W.jet E t c g x)

end OAI.NumberTheory.BSD.RADCOM.Cones
