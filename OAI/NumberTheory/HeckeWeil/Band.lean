/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil

/-- A finite interval (usually in log coordinates). Endpoints unrestricted:
include a `Valid` assumption to require positive length. -/
@[ext] structure Band where
  lo : ℝ
  hi : ℝ
  deriving Inhabited

namespace Band

variable (I J : Band) (c : ℝ)

/-- Log-length -/
def len := I.hi - I.lo

/-- Left slope -/
def u := Real.exp I.lo

/-- Exponential integral -/
def mass := Real.exp I.hi - I.u

/-- Translate by `c`. -/
def shift : Band := ⟨I.lo + c, I.hi + c⟩

@[simp] theorem shift_lo : (I.shift c).lo = I.lo + c := rfl
@[simp] theorem shift_hi : (I.shift c).hi = I.hi + c := rfl

end Band

/-- A band with a width `w` (think constant multiplicity over the interval). -/
@[ext] structure Slot extends Band where
  w : ℝ
  deriving Inhabited

instance : Coe Slot Band := ⟨Slot.toBand⟩

namespace Slot

variable (s : Slot)

/-- Nominal rank -/
def r := s.w * s.len

/-- Degree -/
def d (fielddeg : ℝ) := s.w / fielddeg * s.mass

/-- Shift as a slot -/
def shift (c : ℝ) : Slot := ⟨s.toBand.shift c, s.w⟩

@[simp] theorem shift_band (c) : (s.shift c).toBand = s.toBand.shift c := rfl
@[simp] theorem shift_w (c) : (s.shift c).w = s.w := rfl

end Slot

end OAI.NumberTheory.HeckeWeil
