/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment

/-!
# Shadowing

A comparison of arithmetic realizations before and after tensoring
the generic carrier by a spectator object; at distinguished cuts,
passing to cylinders preserves degree and interval slope laws,
and there are synchronized interval optimizers at each strike.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

structure ShadowCut (D : Coh) (S : D.G.Ob) (A B : D.C.Ob) (x : D.G.Cut) : Prop where
  left : D.Reg A x
  right : D.Reg B (S.full * x)
  deg : D.deg B (S.full * x) = D.deg A x

structure ShadowPair (D : Coh) (S : D.G.Ob) (A B : D.C.Ob) (x y : D.G.Cut) : Prop where
  seg : (D.D B).seg (S.full * x) (S.full * y) = (D.D A).seg x y
  opt (t)
    : ∃ z,
      ((D.D A).onSeg x y).Opt t z ∧ ((D.D B).onSeg (S.full * x) (S.full * y)).Opt t (S.full * z)

/--
Shadowing of degrees and optimizers on distinguished cuts.
Use when `S` has rank one, `B` lies over `S` times the carrier
of `A`, and `R` singles out distinguished regular cuts.
-/
structure Shadowing (D : Coh) (S : D.G.Ob) (A B : D.C.Ob) (R : D.G.Cut → Prop) : Prop where
  cut {x} : R x → D.ShadowCut S A B x
  pair {x y} : R x → R y → x ≤ y → D.ShadowPair S A B x y

end OAI.NumberTheory.BSD.RADCOM.Coh
