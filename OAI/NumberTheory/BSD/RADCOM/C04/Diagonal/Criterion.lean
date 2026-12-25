/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Series
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full

/-!
# Vertical data for the diagonal criterion

We package vertical hypotheses at a single real width. The packet
cuts must be given at all point labels; the conclusion of the
criterion, `Series.packetDB`, uses dyadic labels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal

variable {W : Coh} [W.Coords] {E : Curve}

/-- Packet data on boxes and slots. -/
abbrev ExtendedPacket (W : Coh) (E : Curve) := Box → ℝ → E.Point KB → ℝ → W.G.Cut

/-- Kite data at a box. -/
def kites (F : W.C.RF) (σ : ExtendedPacket W E) (w : ℝ) (B : Box) : Kite W E where
  amb := F.S B w
  age h := (W.η.arr (F.res B (B.band.box h) w)).ker
  pkt := σ B w

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
