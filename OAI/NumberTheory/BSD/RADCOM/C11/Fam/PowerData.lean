/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.KB

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet

variable {C : Sheet} [C.Linear KB] [C.Tensor]

structure PowerData (W : C.Ob) (Ω : Type) where
  act : (Ω → KB) →ₐ[KB] W.End
  acts (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ((I → Ω) → KB) →ₐ[KB] (W.word I).End

namespace PowerData

variable {W : C.Ob} {Ω : Type} (d : PowerData W Ω)

structure Functorial : Prop where
  /-- On a one-letter word the action is the letter action. -/
  unary {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Subsingleton I]
    (i : I) (a : Ω → KB) : (d.acts I (fun w => a (w i))).arr = (d.act a).arr
  left {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : I ⊕ J ≃ K) (a : (I → Ω) → KB) :
    W.wordSplit e ⊚ (d.acts K (fun w => a (w ∘ e ∘ Sum.inl))).arr =
      ((d.acts I a).arr * (W.word J).id) ⊚ W.wordSplit e
  right {I J K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : I ⊕ J ≃ K) (a : (J → Ω) → KB) :
    W.wordSplit e ⊚ (d.acts K (fun w => a (w ∘ e ∘ Sum.inr))).arr =
      ((W.word I).id * (d.acts J a).arr) ⊚ W.wordSplit e

structure Integral {U : Type} (w : Words W U) : Prop where
  letter (p : U) (a : Ω → KB) :
    (w.letter p).Integral W.oneCol W.oneCol (d.act a).arr
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) (a : (I → Ω) → KB) :
    (w.chart p).Integral (W.word I).oneCol (W.word I).oneCol (d.acts I a).arr

end PowerData
end OAI.NumberTheory.BSD.RADCOM.C11
