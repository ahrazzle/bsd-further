/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Has
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Provider

/-!
# Dimension on the global axes

Support restriction plus finite-dimensional Riemann-Roch.
Used for horizontal frames and literal multipliers etc.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

private noncomputable def sectsRestr (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) {W : HMat ι} {s : Finset ι} (h : W.On s)
    : (E.width I (c ∘ ((↑) : s → ι)) (W.restr s)).sects ≃ₗ[F]
        (E.width I c W).sects := by
  rw [← E.width_restr_of_on I c h]
  exact LinearEquiv.ofBijective _ (E.axes_Γpull_bijective c Subtype.val_injective _)

/-- Width sections are finite even on arbitrary axes. -/
public theorem finite_width (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) (W : HMat ι)
    : Module.Finite F (E.width I c W).sects := by
  obtain ⟨s, hs⟩ := W.exists_on
  refine (Module.Finite.equiv_iff (E.sectsRestr I c hs)).mp ?_
  have := E.projective_powX F (c ∘ ((↑) : s → ι))
  exact Line.GoodBaseChange.finite_sects (AG.Bundle.good_field _)

/-- Dimension formula for positive definite standard width. -/
public theorem finrank_width (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} {c : ι → Color} {W : HMat ι} {s : Finset ι}
    (hW : W.Standard I.isSome c) (hs : W.On s) (hp : W.PosDefOn s)
    : (Module.finrank F (E.width I c W).sects : ℝ) = (W.restr s).det := by
  rw [← (E.sectsRestr I c hs).finrank_eq]
  exact (E.hasWidth I (hW.restr s)).finrank_sects hp.restr

end OAI.NumberTheory.BSD.RADCOM.Curve
