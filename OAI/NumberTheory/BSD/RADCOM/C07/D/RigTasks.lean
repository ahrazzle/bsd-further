/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Rig
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.Defs

/-!
# Permanent trials: finite realization, readout and calibration
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig

open MeasureTheory

variable
  {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] (r : Rig T W P)

/-- Finite realization of permanent cells. -/
structure Built : Prop where
  cell {j} {A : HMat ℕ}
    : A.DP (r.y j) → ∀ B w, r.o.Built (Armed r.K) (r.cell j A B w) (r.arena j A B w).slot w
  extra {A t}
    : r.Extra A t
      → ∀ B w, r.o.Built (Armed r.K) (r.extra A B w t) ((r.arena 0 A B w).slot * r.o.x t) w

/-- Global readout films with mask compatibility. -/
structure Reads (f : ℕ → Film) : Prop where
  agrees {j} {A : HMat ℕ} : A.DP (r.y j) → ∀ B w, (f j).Agrees (r.cell j A B w)
  masks (j i) : (r.phase j (f j) i).Masks (r.y j)
  agrees_extra {A t} : r.Extra A t → ∀ B w, (f 0).Agrees (r.extra A B w t)
  proj_extra {A t}
    : r.Extra A t
      → ∀ B w ⦃M⦄,
        MeasurableSet M → (r.extra A B w t).proj M = (r.cell 0 A B w).proj M * (r.o.gx t).id

/-- Decoded norm and quaternionic calibration. -/
structure Calibrated (f : Film) : Prop where
  unit (B) : ∀ᵐ x ∂(f.view B), ‖x.1.2‖ = 1
  calibration : (r.phase 0 f .clamp).Calibration r.Y (r.y 0) 1

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
