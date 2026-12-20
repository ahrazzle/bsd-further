/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.HeckeWeil.Band
public import OAI.NumberTheory.HeckeWeil.E1.PrimeOne

/-!
# Linear packet units

Here and throughout interpolation, use degree-one *unramified* places (`PrimeOne`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil

variable (K : Type*) [Field K] [NumberField K]

/-- Absolute degree of `K` as a real number. -/
def absDeg : ℝ := Module.finrank ℚ K

theorem one_le_absDeg : 1 ≤ absDeg K := by
  unfold absDeg; exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

theorem absDeg_pos : 0 < absDeg K := zero_lt_one.trans_le (one_le_absDeg K)

namespace Interp

/-- Distinguished split prime -/
structure System where
  ref : PrimeOne K
  ref_ge : 5 ≤ ref.p
  split (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) :
    v.resPrime = ref.1.resPrime → v.deg = 1

variable {K} (S : System K)

/-- Period length -/
def System.L := Real.log S.ref.p

end Interp

end OAI.NumberTheory.HeckeWeil
