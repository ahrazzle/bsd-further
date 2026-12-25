/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Complex
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Concentration
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Has
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Axis

/-! Descent of width RR to arbitrary bases. -/

namespace OAI.NumberTheory.BSD.RADCOM
open AG AG.Space

namespace RRAux

private lemma finrank_ext {F : Type} [Field F] {X : Space F} {L : Line X}
    (h : L.GoodBaseChange) (q : ℕ) (K : Type) [Field K] [Algebra F K] :
    Module.finrank F (L.H q) =
      Module.finrank K ((L.base (algebraMap F K)).H q) := by
  have e := (h.bc (algebraMap F K) q).equiv.finrank_eq
  rw [Module.finrank_baseChange] at e
  exact e

private lemma arbitrary {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} [Finite ι] {c : ι → Color} {L W} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : Curve.RRCase W q) :
    L.Concentrated q ∧ L.GoodBaseChange := by
  have := E.projective_powX A c
  apply AG.Bundle.of_fibers L.bundle
  intro F _ _ φ
  have := E.smooth_map φ
  exact (geometric (h.base φ) hc).1

private lemma fields {E : Curve} {F : Type} [Field F] [E.Smooth F] {ι : Type} [Finite ι]
    {c : ι → Color} {I : OptI F} {L : Line (E.powX F c)} {W : HMat ι} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : Curve.RRCase W q) : (Module.finrank F (L.H q) : ℝ) = W.det := by
  have := E.smooth_map (algebraMap F (AlgebraicClosure F))
  rw [finrank_ext (arbitrary h hc).2 q (AlgebraicClosure F)]
  exact (geometric (h.base (algebraMap F (AlgebraicClosure F))) hc).2

end RRAux

namespace Curve
open Module

namespace HasWidth

variable {E : Curve} {ι : Type} [Finite ι] {c : ι → Color} {W : HMat ι}

section

variable {A : Type} [CommRing A] [E.Smooth A] {I : OptI A} {L : Line (E.powX A c)}
variable (h : E.HasWidth I c L W)
include h

public lemma concentrated_case {q} (hc : RRCase W q) : L.Concentrated q := (RRAux.arbitrary h hc).1

public lemma acyclic (hp : W.PosDef) : L.Acyclic := h.concentrated_case (.pos hp)

end

variable {F : Type} [Field F] [E.Smooth F] {I : OptI F} {L : Line (E.powX F c)}
variable (h : E.HasWidth I c L W)
include h

public lemma finrank_case {q} (hc : RRCase W q) :
    (finrank F (L.H q) : ℝ) = W.det := RRAux.fields h hc

public lemma finrank_sects (hp : W.PosDef) :
    (finrank F L.sects : ℝ) = W.det := by
  have := E.projective_powX F c
  rw [L.equivH0.finrank_eq]
  exact RRAux.fields h (.pos hp)

end HasWidth

end Curve
end OAI.NumberTheory.BSD.RADCOM
