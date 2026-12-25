/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TLink

/-! Operations on links. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace TLink
variable [L.FractionLaws] (x y : L.TLink) (a b : L.BLink)

@[simp] theorem src_plus : (x.plus y).src = fun i => x.src i ⊞ y.src i := rfl

@[simp] theorem tgt_plus : (x.plus y).tgt = x.tgt ⊞ y.tgt := rfl

@[simp] theorem p_plus : (x.plus y).p = fun i => x.p i ⊞ y.p i := rfl

@[simp] theorem q_plus : (x.plus y).q = x.q ⊞ y.q := rfl

end TLink

namespace Lines
variable {v : ∀ i, (W i).Place} {w : V.Place} (p : L.Lines v w)
variable (s t : ℝ) (a : L.BLink) (x : L.TLink)

@[simp] theorem g_line : (p.line t).g = 1 := rfl

@[simp] theorem line_zero : p.line 0 = 1 :=
  BLink.ext (funext fun i => (v i).zero) w.zero rfl

@[simp] theorem shift_zero : p.shift 0 a = a := by simp [shift]

variable [L.FractionLaws]
variable {h : ℝ} (hh : 0 ≤ h) {l u : ℝ} (e : l ≤ u)

@[simp] theorem src_red : (p.red hh a).src = fun i => (v i).red h (a.src i) := rfl

@[simp] theorem tgt_red : (p.red hh a).tgt = w.red h a.tgt := rfl

@[simp] theorem num_red : (p.red hh a).num = a := rfl

@[simp] theorem p_red : (p.red hh a).p = fun i => (v i).reduce h (a.src i) := rfl

@[simp] theorem q_red : (p.red hh a).q = w.reduce h a.tgt := rfl

end Lines
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
