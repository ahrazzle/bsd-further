/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Fat
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet MeasureTheory

/-- External coefficient and rank normalization. -/
@[ext] structure Scale (s : Kit) where
  Y : s.N.Ob
  r : ℝ
  r_pos : 0 < r

namespace Scale

variable {s : Kit}

/-- Scaled ambient rank. -/
def total (M : Scale s) : ℝ := M.Y.rk / M.r

/-- Plain coefficient scale. -/
def raw (Y : s.N.Ob) : Scale s := ⟨Y, 1, zero_lt_one⟩

/-- Amplification, carrying the rank normalization. -/
@[ext (flat := false)] structure Amp (M N : Scale s) extends Fat M.Y N.Y where
  r_eq : N.r = M.r * W.rk

/-- Tensor amplification. -/
def tensor (M : Scale s) (W : s.N.Ob) (hW : 0 < W.rk) : Scale s :=
  ⟨M.Y * W, M.r * W.rk, mul_pos M.r_pos hW⟩

namespace Amp
variable {M N P Q : Scale s}

def refl (M : Scale s) : Amp M M where
  toFat := .refl _
  r_eq := by rw [Fat.refl_W, s.rk_one, mul_one]

def trans (u : Amp M N) (v : Amp N P) : Amp M P where
  toFat := u.toFat.trans v.toFat
  r_eq := by rw [Fat.trans_W, s.rk_mul, ← mul_assoc, ← u.r_eq, ← v.r_eq]

def tensor (M : Scale s) (W : s.N.Ob) (hW : 0 < W.rk) : Amp M (M.tensor W hW) where
  toFat := .tensor _ _
  r_eq := rfl

theorem trans_toFat (u : Amp M N) (v : Amp N P) :
    (u.trans v).toFat = u.toFat.trans v.toFat := rfl

theorem pos (u : Amp M N) : 0 < u.W.rk :=
  pos_of_mul_pos_right (u.r_eq ▸ N.r_pos) M.r_pos.le

end Amp
end Scale

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

/-- Transport along an amplification. -/
def Term.fat {I : Type} [Fintype I] {P : Pins I} {Y Z : s.N.Ob}
    (U : Term s P Y) (u : Fat Y Z) : Term s P Z :=
  (U.amp u.W).map Z u.f

/-- Stage. -/
structure Stage (s : Kit) (Ω : Samples) {D C : Type} (a : D → C)
    extends Geo Ω a, Scale s

namespace Stage

variable (S : Stage s Ω a)

/-- Templates at this stage. -/
abbrev Tpl := Term s S.P S.Y

/-- Normalized averaging. -/
def avg (f : Ω → ℝ) : ℝ := (∫ ω, f ω ∂Ω.μ) / S.r

/-- Normalized average rank. -/
def ρ (Z : HMat D) (U : S.Tpl) : ℝ :=
  S.avg (fun ω => U.rk (S.cov Z ω))

/-- Normalized average rank distance. -/
def dist (Z : HMat D) (U V : S.Tpl) : ℝ :=
  S.ρ Z (U ⊔ V) - S.ρ Z (U ⊓ V)

/-- Extension of stages. -/
@[ext] structure Ext (S T : Stage s Ω a) where
  geo : S.toGeo.Ext T.toGeo
  amp : S.toScale.Amp T.toScale

namespace Ext

def refl : Ext S S := ⟨.refl _, .refl _⟩

variable {S} {T T' T'' : Stage s Ω a}

def trans (e : Ext S T) (f : Ext T T') : Ext S T' :=
  ⟨e.geo.trans f.geo, e.amp.trans f.amp⟩

theorem trans_amp (e : Ext S T) (f : Ext T T') : (e.trans f).amp = e.amp.trans f.amp := rfl

/-- Extensions are similar when same on geometry and isomorphic on amplification. -/
structure Sim (e f : Ext S T) : Prop where
  geo : e.geo = f.geo
  amp : e.amp.toFat.Sim f.amp.toFat

@[refl] theorem Sim.refl (e : Ext S T) : e.Sim e := ⟨rfl, .refl _⟩
theorem Sim.trans {e f g : Ext S T} (h : e.Sim f) (k : f.Sim g) : e.Sim g :=
  ⟨h.geo.trans k.geo, h.amp.trans k.amp⟩

instance : Trans (Sim (S := S) (T := T)) Sim Sim := ⟨Sim.trans⟩

/-- Lift a template along an extension. -/
def lift (e : Ext S T) (U : S.Tpl) : T.Tpl :=
  (U.lift e.geo.pe).fat e.amp.toFat

end Ext

/-- Change only geometry. -/
@[instance_reducible] def withGeo {Ω' : Samples} {D' C' : Type} {a' : D' → C'}
    (g : Geo Ω' a') : Stage s Ω' a' :=
  ⟨g, S.toScale⟩

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
