/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.JointService

/-!
# Conservation for cubes
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube

open Conservation Translation

/--
Joint cost property and single primary cone cost property
for a cube.
-/
structure Stable
    {T : Tower} [T.CoreBridge]
    {D : Coh} [D.Coords]
    {Ps : GoodSet} [D.RRegular Ps]
    {G : QGroup} {n d : ℕ} (s : PhaseV T D Ps G) (M : Mix T D n)
    (J : Pen T D.C) (p : Fin d → Mix.Post n) (B : Box) (ta tw : ℚ) (A F : Pen T D.C)
    (g : HMat ℕ → D.G.Arr)
    : Prop where
  ready : JointReady (marks p) F ta tw B.nuLo
  single {τ e L X XF}
    : Safe B ta tw e L → From p J ta tw g X (seedCut s p B τ e L) → Lift A (refs M p) F X XF
      → Amp.Primary (marks p) F ta tw XF

open Mix

/-- Build one cube and certify its stability on the positive tail. -/
class Grade : Prop where
  prepare [EvalTheory] (x : Inputs) (B : Box) (ta tw : ℚ) :
    Axis x.i x.Q x.R x.K x.M x.j x.o (d := x.d) x.v x.V x.Q' x.s →
    (x.s.vertical B B.mass).gen = (x.v.vertical B B.mass).gen.push x.i.g →
    PostsOK x.p x.j → 0 < B.h → Balance x.d B (x.V.pen B B.mass) →
    0 < ta → 0 < tw →
    ∃ A F g,
      Deck x.M B (x.V.pen B B.mass) x.p F ∧
      Panel x.M (x.V.pen B B.mass) x.p ta tw A (restricted x.p ta tw F) ∧
      Relay x.s x.M x.o.J x.p B ta tw A g ∧
      Stable x.s x.M x.o.J x.p B ta tw A (restricted x.p ta tw F) g

end OAI.NumberTheory.BSD.RADCOM.C13.Cube
