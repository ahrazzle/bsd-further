/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Germ
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-! Specialization of calibrated actions at one support point. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable
  {D : Coh} {a : ℕ} {I : Type} [Fintype I]
  {Z : Type*} {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

open Filter Topology

/--
Spectator supply condition. Acting on a thick event after tensoring
by a neutral spectator gives visible actions, of rank one.
-/
def CanPad (d : c.Condition) (g : Gauges c.S Z) (Vis : (Setting Z → D.LineAction c.X) → Prop)
    : Prop :=
  ∀ J,
    g.Thick J
      → ∃ A,
        D.Neutral A ∧ g.weight J * D.r A = 1 ∧ ∀ ψ, Vis (fun ρ => (d.unary (ρ.remap ψ id) J).amp A)

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
