/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Energy Sheet

namespace Chart

variable {C : Sheet} {S : Shell C}

/-- Iterated splitting by tight exact sequences. -/
inductive Tree (c : Chart S ℝ) : S.F → Multiset S.F → Prop
  | empty {A} : S.Ok A → (S.η A).full = ⊥ → Tree c A 0
  | single {A} : S.Ok A → Tree c A {A}
  | split {A B D f g t u}
    : c.Tight B A f → c.Tight A D g → ShortExact f g → Tree c B t → Tree c D u → Tree c A (t + u)
  | isom {A B f t} : c.Isom A B f → Tree c B t → Tree c A t

/-- Unit-weight product degree for leaves. -/
def latProd {b : Blocks} {v : Dims b} (c : Chart S (Form v)) {ι : Type} [Fintype ι] (F : ι → S.F)
    : Deg (RProd fun i => (S.η (F i)).Lat) (Form v) :=
  Deg.wprod _ (fun i => c.lat (F i))

end Chart

end OAI.NumberTheory.BSD.RADCOM
