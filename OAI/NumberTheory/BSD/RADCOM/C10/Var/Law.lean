/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.EndpointIn
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Law
public import OAI.NumberTheory.BSD.RADCOM.HMat.Euler

/-! # Centered degrees and the Euler form -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open scoped RealInnerProductSpace
open OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

def Stage.euler [Finite D] (S : Stage s Ω a) (K T : S.Tpl) (g : HMat D) : QEuler D :=
  Hess.atZero (S.mass K T) - S.mass K T 0 • QEuler.corr (s.a : ℝ)⁻¹ g

namespace Reading

variable {L : Type*} [ValLat L]

def hCentered (R : Reading D L) (K T : L) (g : HMat D) (x : QCol D) : Deg L ℝ :=
  ((R.h x).shift (- g.quad x)).restrict fun U => K ≤ U ∧ U ≤ T

def vCentered (R : Reading D L) (K T : L) (g Y : HMat D) : Deg L ℝ :=
  ((R.v Y).shift (- ⟪g, Y⟫)).restrict fun U => K ≤ U ∧ U ≤ T

end Reading

end OAI.NumberTheory.BSD.RADCOM.C10
