/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Total variants of subobject and quotient API
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_inclT (u : U ≤ X.full) : F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  F.arr_incl (F.dom_all _) (F.dom_all _) u

theorem ob_subT (u : U ≤ X.full) : F.ob (X.sub U) = (F.ob X).sub (F.cut U) :=
  F.ob_sub (F.dom_all _) (F.dom_all _) u

end

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_projT (u : U ≤ X.full) : F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  F.arr_proj (F.dom_all _) (F.dom_all _) u

theorem ob_quotT (u : U ≤ X.full) : F.ob (X.quot U) = (F.ob X).quot (F.cut U) :=
  F.ob_quot (F.dom_all _) (F.dom_all _) u

end

theorem arr_subMapT
    [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full)
    : F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) :=
  F.arr_subMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem arr_quotMapT
    [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full)
    : F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) :=
  F.arr_quotMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem ob_cellT (u : U ≤ X.full) (v : V ≤ X.full)
    : F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) :=
  F.ob_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
