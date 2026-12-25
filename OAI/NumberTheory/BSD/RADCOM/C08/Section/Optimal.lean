/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Scaling
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.Pressure.Reindex
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice

/-!
# Greatest optimizers under an optimal core action

Pressure scaling is part of `Optimal`. We use it to transport
the greatest optimizer of a code interval under translation.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable
  {W : Coh} {G : QGroup} {A : W.C.Ob} {a b : W.G.Cut} {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

namespace CoreAction.Code

section
variable {Φ : CoreAction W G} [Φ.Optimal]
  (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
include ha hb hab hp hc

lemma code_PHi_Icc (t : ℝ) :
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) := by
  simpa using (Optimal.upper ha hb hab (hp.reindex (Fintype.equivFin ι).symm)
    (fun _ => hc _) t)

end

section
variable
  {Φ : CoreAction W G} [Φ.Basic] [Φ.Scaling]
  {x y : W.G.Cut} (hx : Φ.Code A x) (hy : Φ.Code A y)
  {P Q : W.G.Cut → Prop} {z : Z G}
include hx hy

/-- Criterion for matching greatest optima. -/
lemma tr_greatest (xp : P x) (yq : Q y) (gx : ∀ v, P v → v ≤ x) (gy : ∀ v, Q v → v ≤ y)
    (tr : ∀ v, Φ.Code A v → (Q (Φ.tr A v z) ↔ P v)) :
    Φ.tr A x z = y := by
  apply le_antisymm (gy _ ((tr _ hx).mpr xp))
  have t := hy.tr z⁻¹
  have q : Q (Φ.tr A (Φ.tr A y z⁻¹) z) := (hy.core.tr_inv_tr z).symm ▸ yq
  have l := (t.core.tr_le_tr hx.core z).mpr (gx _ ((tr _ t).mp q))
  rwa [hy.core.tr_inv_tr] at l

end

section
variable {Φ : CoreAction W G} [Φ.Optimal] [W.Metric]
  (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
include ha hb hab hp hc

lemma tr_PHi_Icc (z : Z G) (t : ℝ) :
    Φ.tr A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) z =
      ((W.D A).restrict (· ∈ Icc (Φ.tr A a z) (Φ.tr A b z))).PHi
        (Φ.trPens A p z) (z.R * t) := by
  have l := (ha.core.tr_le_tr hb.core z).mpr hab
  have hz := hp.tr Φ A z
  have d := ha.bundle.good.closedLaw
  have d₁ := d.restrict_Icc ⟨_, ha.reg, le_rfl, hab⟩
  have d₂ := d.restrict_Icc ⟨_, (ha.tr z).reg, le_rfl, l⟩
  exact tr_greatest (ha.code_PHi_Icc hb hab hp hc t)
    ((ha.tr z).code_PHi_Icc (hb.tr z) l hz (fun i => (hc i).tr z) _)
    (d₁.PHi_opt hp t) (d₂.PHi_opt hz _)
    (fun _ => d₁.le_PHi hp) (fun _ => d₂.le_PHi hz)
    (fun _ hv => ha.popt_tr_Icc hb hab hp hc hv z t)

end

end CoreAction.Code

end OAI.NumberTheory.BSD.RADCOM
