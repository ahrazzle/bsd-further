/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

/-- Lamp from horizontal packets, grid labels. -/
def jetLamp (W : Coh) [W.Coords] (E : Curve) (D : ℕ) (t w : ℝ) : Lamp W (E.grid D) where
  host := W.unary t w
  packet g a := (W.η.ob (W.unary t w)).perp (W.jet E t w g.val a)

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
