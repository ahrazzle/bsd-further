/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeBox
public import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy OAI.NumberTheory.HeckeWeil.AR

def prize {L : Type*} [Min L] [Len L] (D : Deg L ℝ) (x : L) (r t : ℝ) (y : L) : ℝ :=
  D.score t y + r * len (x ⊓ y)

/-- Greatest maximizer of the charged score. -/
structure Best {L : Type*} [LE L] [Min L] [Len L] (D : Deg L ℝ) (x : L) (r t : ℝ) (y : L)
    : Prop where
  reg : D.Reg y
  max {w} : D.Reg w → prize D x r t w ≤ prize D x r t y
  greatest {w} : D.Reg w → prize D x r t y ≤ prize D x r t w → w ≤ y

section

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] {S : Shell C}
variable {b : Blocks} {v : Dims b}

structure Setup (c : Chart S (Form v)) (q : S.Shapes) : Prop where
  law : c.MatrixLaw
  strict : q.Strict
  full {X} : 0 ≤ X → (c.test X).Full q
  closed {X : Form v} : X.PD → (c.test X).Closed
  bdd {X A} : 0 ≤ X → S.Ok A → ∃ B, ∀ U, c.Reg A U → (c.test X).deg A U ≤ B

structure Neutral (c : Chart S (Form v)) (A : S.F) : Prop where
  ok : S.Ok A
  total : c.d A = 0
  nonpos {x} : c.Reg A x → c.deg A x ≤ 0
  ei : (c.lat A).EIGood 0

structure Strong (c : Chart S (Form v)) (A : S.F) : Prop extends Neutral c A where
  amp {ι : Type} [Fintype ι] {s : C.Stack ι} {B} : (c.test 1).Stable s (fun _ => A) B → Neutral c B

end

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
