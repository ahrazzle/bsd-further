/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.AxisTransport
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.MapPrice
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RightTransport
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.IsoTransport
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PlusTransport

/-!
# Transport of packet bounds

The isomorphism, sum, tensor and map arguments supply the basic bounds directly.
The price estimates also use the jet law.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet Arr

alias Basic.iso := basic_iso
alias Basic.price_iso := price_iso
alias Basic.plus := basic_plus
alias Basic.price_plus := price_plus
alias MarkedOn.plus := mark_plus
alias Basic.right := basic_right
alias Basic.price_right := price_right
alias MarkedOn.right := mark_right
alias Full.preRen := full_preRen
alias Full.pad := full_pad
alias Marked.pad := marked_pad
alias Basic.price_map := price_map

variable {W U : Coh} {P : GoodSet} {E : Curve} {s : Finset ℕ} {c c' K : ℝ}
variable [W.Coords] [W.RRegular P]
  {q q' : PacketRF W P E}

lemma Full.plus [JetLaw] (h : q.Full s c K) (h' : q'.Full s c' K) :
    (q.plus q').Full s (c + c') K where
  toBasic := h.toBasic.plus h'.toBasic
  K_nonneg := h.K_nonneg
  priceBound _ r := by
    rw [h.price_plus h'.toBasic r, add_mul]
    exact add_le_add (h.priceBound r) (h'.priceBound r)

lemma Full.right [JetLaw] (h : q.Full s c K) (Y : W.N.Ob) :
    (q.right Y).Full s (c * Y.rk) K where
  toBasic := h.toBasic.right Y
  K_nonneg := h.K_nonneg
  priceBound _ r := by
    rw [h.price_right Y r, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h.priceBound r) Y.rk_nonneg

variable [RFTransport] [U.Coords] [U.RRegular P]
  (F : W.Strong U) [F.Coords]

lemma Basic.map (h : q.Basic s c) : (q.map F).Basic s c :=
  (basic_map_iff F h.typed).mpr h

lemma Full.map [JetLaw] (h : q.Full s c K) : (q.map F).Full s c K where
  toBasic := h.toBasic.map F
  K_nonneg := h.K_nonneg
  priceBound _ r := (h.price_map F r).le.trans (h.priceBound r)

end OAI.NumberTheory.BSD.RADCOM.PacketRF
