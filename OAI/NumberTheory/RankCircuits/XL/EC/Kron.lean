/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.Ring

public meta section
namespace OAI.NumberTheory.RankCircuits.XL.EC

open Lean

macro "kron_ideal " "[" hs:term,* "]" : tactic =>
  do
    let mut tac ← `(tactic| grind only)
    for h in hs.getElems.reverse do
      tac ← `(tactic| (have := $h; $tac))
    return tac

macro "kron_eq" : tactic => `(tactic| grind only)
