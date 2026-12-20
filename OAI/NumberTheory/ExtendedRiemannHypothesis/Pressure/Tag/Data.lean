/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Local comparison parameters

In the chapter "Frobenius and the pressure of a product", the phase argument
has a marker variable. We implement its accounting with an actual element of the
priced field at the desired valuation. In addition to the root `pi`, we adjoin
a root `s` with valuation `-(p-1) / p²`. The phases used will all have exponents with
zero constant term in the rows. Thus the exponential weight is well-defined over `K`
as a formal series **in the rows alone**, with no formal marker.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Parameters held fixed in a local comparison.

`R` is the coefficient ring of the Bose system; `K` the priced field. Images of
`φ` will be assumed integral for all prices considered.
The constant `c` relates the thermal parameter `c/t` to profile scale `t`.

We leave charges/prices themselves out of the datum, to obtain estimates uniform
over all admissible prices. -/
structure LocalData (R K : Type) (p : ℕ) [CommRing R] [Field K] where
  c : ℝ
  pos : 0 < c
  φ : R →+* K
  pi : K
  pi_spec : pi ^ (p - 1) = -(p : K)
  s : K
  s_spec : s ^ (p ^ 2) = (p : K)⁻¹ ^ (p - 1)

namespace LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)

section
variable [CharZero K]

variable [Fact p.Prime]

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
