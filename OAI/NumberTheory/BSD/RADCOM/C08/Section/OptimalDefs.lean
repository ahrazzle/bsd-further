/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CoreAction
open Set

variable {W : Coh} {G : QGroup} (Φ : CoreAction W G)

/-- Translate penalties (targets and weights). -/
def trPens {ι : Type*} (A : W.C.Ob) (p : Pens ι W.G.Cut) (z : Z G) : Pens ι W.G.Cut :=
  (p.map fun X ↦ Φ.tr A X z).scale z.R

/-- Scaling of pressure with finite code penalties. -/
class PScaling : Prop extends Φ.Basic, Φ.Scaling where
  P_tr
    {A} (h : W.Neutral A)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (z : Z G) (t : ℝ)
    : (W.D A).P (Φ.trPens A p z) (z.R * t) = z.R * (W.D A).P p t

/-- Greatest optimizer closure of codes on code intervals. -/
class Optimal : Prop extends Φ.PScaling where
  upper
    {A : W.C.Ob} {a b : W.G.Cut} (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (t : ℝ)
    : Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p t)

end OAI.NumberTheory.BSD.RADCOM.CoreAction
