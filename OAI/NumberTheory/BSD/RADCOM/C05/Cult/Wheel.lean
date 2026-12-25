/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Term

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

/-- Wheel parameters. -/
structure Wheel where
  e : ℕ
  N : ℕ
  gt : 1 < N

variable {T : Tower} {C : Sheet}

/-- Lattice for terms on a carrier. -/
abbrev Slots [C.Tensor] (W : World T C) (c : Carrier C) := Set.Iic (c.full W)

namespace Wheel

variable (w : Wheel)

def H : ℝ := (w.N : ℝ)⁻¹

def d : ℝ := w.H / ((w.N : ℝ) - 1)

def axis : HMat ℕ := (QMat.unitCol w.e).cov

def gap : HMat ℕ := w.H • w.axis

theorem one_lt : 1 < (w.N : ℝ) := by exact_mod_cast w.gt

theorem pos : 0 < (w.N : ℝ) := one_pos.trans w.one_lt

theorem H_pos : 0 < w.H := inv_pos_of_pos w.pos

theorem d_pos : 0 < w.d := div_pos w.H_pos (sub_pos.mpr w.one_lt)

theorem d_mul : w.d * ((w.N : ℝ) - 1) = w.H := div_mul_cancel₀ _ (sub_pos.mpr w.one_lt).ne'

end Wheel
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
