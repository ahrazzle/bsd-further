/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext

/-! Composition and extensionality for maps of coherent categories. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map

variable {U W V Z : Coh} [U.Strict] [W.Strict] [V.Strict] [Z.Strict]

theorem ext' {F G : W.Map V} (hc : F.c = G.c) (hg : F.g = G.g) : F = G := by
  rcases F with @⟨c, g, ct, cp, cs, cs', gt, gp, gs, gs', _⟩
  rcases G with @⟨d, h, dt, dp, ds, ds', ht, hp, hs, hs', _⟩
  cases hc
  cases hg
  have ec := Sheet.Map.Sym.unique_strict cs ds cs'.toStrictMul ds'.toStrictMul
  have eg := Sheet.Map.Sym.unique_strict gs hs gs'.toStrictMul hs'.toStrictMul
  have pc := Sheet.Map.PP.unique cp dp
  have pg := Sheet.Map.PP.unique gp hp
  cases ec
  cases eg
  cases pc
  cases pg
  rfl

theorem ext {F G : W.Map V} (hc : ∀ f, F.c.arr f = G.c.arr f) (hg : ∀ f, F.g.arr f = G.g.arr f)
    : F = G :=
  ext' (Sheet.Map.ext_total hc) (Sheet.Map.ext_total hg)

/-- Identity. -/
def id (W : Coh) [W.Strict] : W.Map W where
  c := W.C.idMap
  g := W.G.idMap
  eta_ob _ := rfl
  eta_arr _ := rfl
  rk _ := rfl
  d _ := rfl
  bundle h := h
  roof _ := rfl

/-- Composition. -/
def comp (G : W.Map V) (F : U.Map W) : U.Map V where
  c := G.c.comp F.c
  g := G.g.comp F.g
  eta_ob _ := (G.eta_ob _).trans (congrArg G.g.ob (F.eta_ob _))
  eta_arr _ := (G.eta_arr _).trans (congrArg G.g.arr (F.eta_arr _))
  rk _ := (G.rk _).trans (F.rk _)
  d _ := (G.d _).trans (F.d _)
  bundle h := G.bundle (F.bundle h)
  roof _ := (congrArg G.c.arr (F.roof _)).trans (G.roof _)

end OAI.NumberTheory.BSD.RADCOM.Coh.Map
