/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Gateway
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ExtLaw
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RigGuard
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Engine
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Polar
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Ready
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Prefixes
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Fit
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Dual

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag C11

namespace Engine

variable [UPTheory] {E : Engine} [E.F.toMap.Here] [E.D.Linear KB]
variable [E.N.Linear KB] [E.Φ.Linear KB]
variable {φ : CoreAction E.W E.G} [φ.Optimal] {M : Rig E.F E.L φ}

namespace Letter
variable (L : Letter E)

omit [E.F.toMap.Here] in
theorem quat_law : L.quat.Law := ⟨L.law, L.spectator, L.scalars KB⟩

theorem finish (h : E.r.Ready M) (e) (s : L.display.Success L.β e)
    : (Raw.mk L.quat e).Valid L.β ∧ (M.worldGuard L.β).Holds (Raw.mk L.quat e) := by
  refine ⟨
    ⟨L.quat_law, L.h.rk, L.zero_total, fun _ _ _ _ A => (s.cell A).ei⟩,
    L.realize,
    ?_,
    L.ready h
  ⟩
  exact ⟨L.valid, L.agrees, L.prefixes, L.compared s⟩

theorem pass (h : E.r.Ready M) : E.S.Pass L.β (M.worldGuard L.β) L.a L.s.y L.s.s L.g L.display where
  base := L.display_base
  fit := L.fit
  finish := L.finish h
  reg u := by rw [L.reg_letter, Regular, L.h.obj]
  degree := L.degree_letter
  slope := L.slope_letter
  slope_one := L.slope_one
  integral hf hk := L.coeff ⟨_, hf, hk⟩
  spectates {z u t _} he v ty x eq := by
    apply L.spectates (p := ⟨z, t⟩) ⟨⟨v, ty⟩, x⟩
    exact congrArg₂ Pr.mk he eq
  dual A := L.dual A

end Letter

/-- Seated slots supply a gateway for the world guard. -/
public theorem gateway (h : E.r.Ready M) (β : Beta) : E.S.Gateway β (M.worldGuard β) where
  split := E.split_slope
  letter {C σ} _ _ _ _ _ {X a y s g} k :=
    let L : E.Letter := { C, σ, a, β, X, s := ⟨y, s⟩, g, h := k }
    ⟨L.quat, L.display, L.pass h⟩

end Engine

end OAI.NumberTheory.BSD.RADCOM.C10
