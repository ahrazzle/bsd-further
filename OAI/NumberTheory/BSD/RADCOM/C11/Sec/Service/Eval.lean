/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Repeat
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Linear KB] {V : C.Ob}
  {I Λ : Type} (g : Grid V I Λ)

def Grid.GridEntries (c : V.Col) (f : C.Arr) : Prop :=
  ∀ i j, ∃ a u, c.pr i ⊚ f ⊚ c.inc j = (g.σ a * g.B u).arr

variable [Fintype I]

def Grid.EvalShape (A : Atlas I Λ) (x : I → ℤ)
    (h : ℕ) (c : V.Col) (X : c.total.Lat) : Prop :=
  ∃ (S : Λ → Finset c.I) (f : C.Arr),
    (∀ i, ((S i).card : ℤ) = h + A.width i x) ∧
    (f :ₒ c.total ⟶ c.total) ∧ f.Iso ∧
    g.GridEntries c f ∧ g.GridEntries c f.inv ∧
    X.val = f.map (c.stack.box (fun j ↦ g.lane.cut {i | j ∈ S i}))

def evalScore [C.Length] [C.Complete]
    (h : ℕ) (c : V.Col) (X : c.total.Lat) (P : F V.Lat) : ℝ :=
  pair (pushF c.rep P) (indic X) - h * pair P (indic ⊤)

end OAI.NumberTheory.BSD.RADCOM.C11
