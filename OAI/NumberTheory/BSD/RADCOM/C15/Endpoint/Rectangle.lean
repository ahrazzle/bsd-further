/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open LitMult AG Space Filter

variable {a : ℕ} {E : Curve}

def diagonal (z m : Fin a → ℕ) : HMat ℕ := ∑ i, (m i : ℚ) • (QMat.unitRow (z i)).sq

def dec (z : Fin a → ℕ) (p : Fin a × Coord) : HMat ℕ := p.2.width (z p.1) 2

def sh (E : Curve) (z : Fin a → ℕ) (x : Fin a → Coord → Option KB) (p : Fin a × Coord)
    : LitMult E :=
  p.2.ell E (z p.1) (x p.1 p.2) 2

def Site (x : Coord → Option KB) (P : E.Point KB) : Prop :=
  ∀ Q : E.Point KB, (∀ d : Coord, d.label Q = x d) → Q = P

def Thick (z : Fin a → ℕ) (P : Fin a → E.Point KB) (D : ℕ) {R : LR KB} (w : E.world R) : Prop :=
  ∀ i, E.zAt (P i).toProj (E.projE (z i) w) ^ (4 * D ^ 2) = 0

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
