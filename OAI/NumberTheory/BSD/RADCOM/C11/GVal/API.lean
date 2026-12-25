/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Coupled
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Selector
public import OAI.NumberTheory.BSD.RADCOM.C11.Word.Equiv
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShift
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Matrix

/-!
# Coupling and selector API

* Compatibility with word products
* Calibration of selector pieces
* Degree shift law for cuts with known ranks on events
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet OAI.NumberTheory.HeckeWeil.AR

@[expose]
def Label.EventRanks {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob}
    {α Λ : Type} [MeasurableSpace α] [Nonempty α]
    (L : Label W.End α) (A : W.Col) (P : Selector W.End Λ) (X : C.Cut) (n : Λ → ℤ) : Prop :=
  ∀ t E, L.event E * P {t} = L.event E →
    len (((L.column A).proj E).map X) = (n t : ℝ) * len (L.cut E)

namespace C11
open Word

section Bin
variable {S : Finset TBin} {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem wordBin_symm (h : ∀ T ∈ S, T.IsSymm) (t : I → S) : (wordBin t).IsSymm :=
  blocks_isSymm (fun i => h _ (t i).property)

theorem wordBin_split (e : I ⊕ J ≃ K) (t : I → S) (u : J → S) :
    (wordBin ((splitLabel e S).symm (t,u))).submatrix (splitCoord e _) (splitCoord e _) =
      Matrix.fromBlocks (wordBin t) 0 0 (wordBin u) := by
  ext p q
  cases p <;> cases q <;> simp [wordBin, splitCoord_inl, splitCoord_inr]

end Bin
namespace CoupledPlane

section
variable {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete]
variable {W : C.Ob} {S : Finset TBin} {L : Label W.End GVal}
variable {β : Beta} {cen unc : Plane β W}

theorem columnShift (h : CoupledPlane S cen unc L)
    (hc : cen.words.Law) (hu : unc.words.Law)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (q x) :
    (L.power I).ColumnShift (cen.probe q x) (unc.probe q x)
      (fun y => quadM (GVal.wordG y) x) where
  law := hc.law (PProbe.arr q x)
  law' := hu.law (PProbe.arr q x)
  columns := hc.columns (PProbe.arr q x)
  columns' := hu.columns (PProbe.arr q x)
  integral := h.integral q x
  shifted := h.shifted q x

end

end CoupledPlane
end C11
end OAI.NumberTheory.BSD.RADCOM
