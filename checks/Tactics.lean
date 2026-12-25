import OAI.NumberTheory.EllipticRank.Brief.Tactic
import OAI.NumberTheory.RankCircuits.NSA.LegalTactic

open OAI.NumberTheory.RankCircuits.NSA

variable {b : Budget} {X : Obj} {x : X}

-- An unsuccessful search must leave the next branch of `first` a chance.
example (h : Brief b x ∧ True) : Brief b x := by
  first | brief | exact h.1

-- A successful search must leave sibling goals alone.
example (h : Brief b x) : Brief b x ∧ True := by
  constructor
  brief
  trivial

variable {A : Type} {S : Space} [Law A S]

-- A rule that asks for the original plot should fail locally.
example {I : Probe} (x : I → A) (p : Plot x ∧ True) (_cycle : Plot x → Plot x) : Plot x := by
  first | legal | exact p.1

-- The unused argument of the newer rule cannot be inferred. Try the earlier rule.
example (x : A) (hx : Legal x) (_unusedArg : Legal (fun _ : A => x)) : Legal x := by
  legal
