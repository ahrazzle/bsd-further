/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Degree-one unramified primes and bounded sets thereof
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil

variable (K : Type*) [Field K] [NumberField K]

/-- Local degree one. -/
abbrev PrimeOne.isOne {K : Type*} [Field K] (v : FinPlace K) := v.deg = 1

/-- Finite places with e=f=1. The condition is on this place, not necessarily
all places over the same rational prime. -/
abbrev PrimeOne := {v : FinPlace K // PrimeOne.isOne v}

namespace PrimeOne
variable {K} (v : PrimeOne K)

/-- The prime as a real number. -/
def p : ℝ := v.1.resPrime.val

omit [NumberField K] in
lemma deg : v.1.deg = 1 := v.property

omit [NumberField K] in
lemma e : v.1.e = 1 := eq_one_of_mul_right v.deg

omit [NumberField K] in
lemma f : v.1.f = 1 := eq_one_of_mul_left v.deg

variable (K)

end PrimeOne
end OAI.NumberTheory.HeckeWeil
