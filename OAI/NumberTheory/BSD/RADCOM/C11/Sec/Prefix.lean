/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]

/-- Full scalar degrees compatible on total value and charged prefixes. -/
structure PrefixCompat (V₁ V₂ V : C.Ob) (f : C.Arr)
    (d₁ d₂ d : Deg C.Cut ℝ) : Prop where
  on : f :ₒ V₁ * V₂ ⟶ V
  iso : f.Iso
  full₁ : d₁.FullOn V₁.full
  full₂ : d₂.FullOn V₂.full
  full : d.FullOn V.full
  deg_full : d.deg V.full = d₁.deg V₁.full * len V₂.full + len V₁.full * d₂.deg V₂.full
  inclusion
      {ι κ : Type} [Fintype ι] [Fintype κ]
      (F : ι → C.Cut) (G : κ → C.Cut)
      (hF : ∀ i, F i ≤ V₁.full) (hG : ∀ j, G j ≤ V₂.full)
      (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (s t : ℝ) :
    f.map ((d₁.addCuts F a).hi s * (d₂.addCuts G b).hi t) ≤
      (d.addCuts
        (Sum.elim (fun i ↦ f.map (F i * V₂.full)) (fun j ↦ f.map (V₁.full * G j)))
        (Sum.elim a b)).hi (s + t)

end OAI.NumberTheory.BSD.RADCOM.C11
