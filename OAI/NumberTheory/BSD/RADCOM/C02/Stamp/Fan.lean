/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Card
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

def two (p q : Plane) (X : Type) : View Plane X := View.atom p X ⊔ View.atom q X

variable {τ : Type} {K : Type} {L : Layout τ} {B : Type} [Finite B]

@[instance_reducible]
def Decor.fanView
    (D : Decor τ) (V : View Plane B) (sep : V.Separates) (σ : B → Hom L L) (g : Card K D L)
    : Card K D L where
  X := g.X × B
  view := g.view.prod V
  sep := g.sep.prod sep
  s := g.s ∘ Prod.fst
  hs := g.hs.comap _ (fun _ _ _ h => h.1)
  T := Matrix.of fun r p => (D.rename (σ p.2) g).T r p.1

@[instance_reducible]
def Decor.fan (D : Decor τ) (a : ℝ) (σ : B → Hom L L) (g : Card K D L) : Card K D L :=
  D.fanView (two 0 (D.spot a) B) ((View.separates_atom 0 B).mono le_sup_left) σ g

end OAI.NumberTheory.BSD.RADCOM.Stamp
