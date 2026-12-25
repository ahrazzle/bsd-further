/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskerLift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Extend

/-!
# Existence of whiskering lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr

namespace Whiskering.Laws
variable {C : Sheet} {t : Whiskering C} {w : Wires C} (h : t.Laws w)

def action (h : t.Laws w) (X : C.Ob) : w.Action C where
  ob := t.prod X
  arr := t.left X
  cut := t.cyl X
  laws := h.act X

def link (Y X : C.Ob) : (h.action Y).extend.Link where
  src := X
  tgt := t.prod X Y
  dom := trivial
  iso := t.braid Y X
  iso_on := h.braid_on ..
  isIso := h.iso_braid ..

/-- Right action via conjugation. -/
def rightMap (h : t.Laws w) (Y : C.Ob) : C.Map C :=
  Sheet.Map.ofTotal
    (fun X => t.prod X Y)
    (fun f => (h.link Y f.src).arr (h.link Y f.tgt) f)
    (fun _ => Map.Link.src_arr ..)
    (fun _ => Map.Link.tgt_arr ..)
    (fun X => (h.link Y X).arr_id)
    (fun f g p => by
      rw [← p.src, ← p.tgt]
      exact Map.Link.arr_add _ _ f.on_self p.symm)
    (fun g f mid => by
      rw [← mid]
      exact Map.Link.arr_comp _ _ _ f.on_self ⟨mid.symm,rfl⟩)

instance (Y) : (h.rightMap Y).Total := ⟨fun _ => trivial⟩

def rightData (Y) : (h.rightMap Y).PPData where
  cut X := (h.link Y X).cut
  bot _ := Map.Link.cut_bot _
  full {X} _ := (h.link Y X).cut_full
  sup _ _ _ := Map.Link.cut_sup ..
  inf _ _ _ := Map.Link.cut_inf ..
  map {f _} _ _ _ := (h.link Y f.src).cut_map (h.link Y f.tgt) _ f.on_self
  comap {f _} _ _ _ := (h.link Y f.src).cut_comap (h.link Y f.tgt) _ f.on_self

instance (Y) : (h.rightMap Y).PP := (h.rightData Y).pp

theorem exists_lift : t.Laws w → Nonempty (t.Lift w) := fun h =>
  ⟨{
    toLaws := h
    L X := (h.action X).extend
    R := h.rightMap
    obL _ _ := rfl
    obR _ _ := rfl
    arrL X := (h.action X).extends_extend.arr
    arrR Y f := by
      change t.braid _ _ ⊚ (h.action Y).extend.arr f ⊚ (t.braid _ _).inv = _
      rw [h.inv_braid]
    cutL X := (h.action X).extends_extend.cut
    cutR Y X U hu := by
      refine ((h.rightData Y).cut_eq trivial hu).trans ?_
      refine ((h.link Y X).cut_eq hu).trans ?_
      exact congrArg (t.braid Y X).map ((h.action Y).extends_extend.cut hu)
  }⟩

end Whiskering.Laws

end OAI.NumberTheory.BSD.RADCOM.Builder
