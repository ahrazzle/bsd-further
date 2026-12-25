/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI

/-! # Realization of triangular pulses -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace
open Bose

/-- Triangular profile with slopes ±s. -/
def tent (a b s r : ℝ) : ℝ := s * (min (r - a) (b - r))⁺

/-- Move leg sites and scale scores. -/
def fly {X Y A : Type} (d : Device X A) (g : X → Y) (t : ℝ) : Device Y A where
  X := d.X
  loc := d.loc.map g
  w x := t * d.w x
  isScore := (d.isScore.map g).const_mul t
  val := d.val

/-- Ledger placed along a line with direction v through x, scaling by d. -/
def flown
    {S : Scene} (F : Frame S)
    {p : Nat.Primes} {α : Type} (D : ℕ → Device ℝ (α → Cp p))
    (x v : F.M) (d : ℝ)
    : Ledger S p α :=
  pack fun i => Aero.mint i.market (fly (D i.t) (fun r => F.site (x + (d * r) • v)) d)
