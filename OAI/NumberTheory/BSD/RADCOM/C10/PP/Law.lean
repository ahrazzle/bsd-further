/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Term

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (s : Kit)

class Kit.PPLaw : Prop where
  represented {I : Type} [Fintype I] {P : Pins I} {Y} (U : Term s P Y) :
    PP.Represented s Y U.eval
  atom {I : Type} [Fintype I]
    {P : Pins I} {c : Ctx P} {B : Atom I} (clean : B.Clean) {A} (j : c.toDesk.Joint c.incl.anc B A)
    : (Term.atom s P B).eval c = s.atom c.shade A
  eval_demote {I : Type} [Fintype I] {P R Q : Pins I} {t : PinSplit P R Q} {α c d}
    (j : t.Pair α c d) {Y} (U : Term s Q Y) : (U.demote t α).eval c = U.eval d
  eval_promote {I : Type} [Fintype I] {P R Q : Pins I} {t : PinSplit P R Q} {α c d}
    (j : t.Pair α c d) {Y} (U : Term s P (s.plate R (pinTint α) * Y))
    : (t.promote α U).eval d = U.eval c ⊓ (d.core s * Y.full)
  eval_lift_le {I : Type} [Fintype I] {P R Q : Pins I} {t : PinSplit P R Q} {α c d}
    (j : t.Pair α c d) {Y} (U : Term s P Y)
    : (U.lift t.left).eval d ≤ (s.plate R (pinTint α)).full * U.eval c
  /-- Evaluation in the right summand tensors by the left core. -/
  eval_right {I : Type} [Fintype I] {P : Pins I} {a : Desk} {c d : Ctx P}
    (j : Desk.Sum a c.toDesk d.toDesk) (h : c.incl.trans j.right.toPinEmb = d.incl)
    {Y} (U : Term s P Y) : U.eval d = a.core s * U.eval c

class Kit.PPRank : Prop where
  /-- Realization exists independently of the kit. -/
  exists_ctx {I : Type} [Fintype I] {P : Pins I} {X} (h : P.Legal X) : ∃ c : Ctx P, c.Weighs X
  core_pos {I : Type} [Fintype I] {P : Pins I} {c : Ctx P} {X} (w : c.Weighs X) : 0 < len (c.core s)
  len_eval {I : Type} [Fintype I] {P : Pins I} {c : Ctx P} {X} {Y}
    (w : c.Weighs X) (h : P.Legal X) (U : Term s P Y) : len (U.eval c) = len (c.core s) * U.rk X
  antitoneOn_rk {I : Type} [Fintype I] {P : Pins I} {Y} (U : Term s P Y) :
    AntitoneOn U.rk {X | P.Legal X}

namespace PinSplit.Pair
export Kit.PPLaw (eval_demote eval_promote eval_lift_le)
end PinSplit.Pair

namespace Desk.Sum
export Kit.PPLaw (eval_right)
end Desk.Sum

namespace Ctx.Weighs
export Kit.PPRank (len_eval)
end Ctx.Weighs

variable {I : Type} [Fintype I] {P : Pins I} {s} {Y : s.N.Ob}

namespace Term
export Kit.PPLaw (represented)
export Kit.PPRank (antitoneOn_rk)

variable [s.PPLaw]

theorem equivariant (U : Term s P Y) {c c' : Ctx P} (e : c.Iso c')
    : U.eval c' = (e.retag s * Y.id).map (U.eval c) :=
  U.represented.equivariant e

variable (s) in
theorem eval_atom
    {c : Ctx P} {B : Atom I} (clean : B.Clean) {A} (j : c.toDesk.Joint c.incl.anc B A)
    : (Term.atom s P B).eval c = s.atom c.shade A :=
  Kit.PPLaw.atom clean j

end Term

variable [s.PPRank] {c : Ctx P} {X : HMat I}

variable (s) in
include s in
theorem Pins.Legal.exists_ctx (h : P.Legal X) : ∃ c : Ctx P, c.Weighs X :=
  Kit.PPRank.exists_ctx (s := s) h

variable (s) in
theorem Ctx.Weighs.pos_core (w : c.Weighs X) : 0 < len (c.core s) := Kit.PPRank.core_pos w

end OAI.NumberTheory.BSD.RADCOM.C10
