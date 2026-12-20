/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.FactorDef
public import OAI.NumberTheory.HeckeWeil.EN.Anchors
public import OAI.NumberTheory.HeckeWeil.EN.Host

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR G

variable {s : Scale} {P : Type} {ν : P → ℝ}

/-- System decoded from anchors of cost zero. -/
structure Launch (T : Stage ν) {r : Recode (frame s) T.F} {κ : ℝ}
    (D : Anchors T.X r κ) where
  /-- Output entropy system. -/
  S : Sys s ν
  hosted : Hosted S
  /-- Input anchors specialized at each place. -/
  localD (v : P) : Anchors (T.Y v) r κ
  localD_eq (v A t) : (localD v).line A t = T.R v (D.line A t)
  /-- Generic decoding. -/
  gen : Decode D S.G
  /-- Local decoding. -/
  loc (v) : Decode (localD v) (S.L v)
  solar_dom {A} (v) {x : T.X (r A)} (hx : D.Fits x) : (localD v).Fits (T.R v x)
  solar {A} (v) {x : T.X (r A)} (hx : D.Fits x) :
    (loc v).get (T.R v x) = S.R v (gen.get x)

  height {A} {x : T.X (r A)} (hx : D.Fits x) :
    S.h (gen.get x) ≤ ↑((κ⁻¹) ^ 2 : ℝ) * T.h x

end OAI.NumberTheory.HeckeWeil.Ent
