/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.PowerData
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter

-- Word grid actions agree with the letter action and respect product decompositions.
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.WordGrid
open Sheet Sheet.Arr C11EC

variable {C : Sheet}

private theorem flip {X Y : C.Ob} {f a b : C.Arr}
    (hf : f :ₒ X ⟶ Y) (iso : f.Iso) (ha : a :ₒ X ⟶ X) (hb : b :ₒ Y ⟶ Y)
    (h : a ⊚ f.inv = f.inv ⊚ b) :
    f ⊚ a = b ⊚ f := by
  apply iso.inv.mono.cancel (by wt) (by wt)
  rwₒ [← comp_assoc, iso.inv_comp, id_comp, ← comp_assoc, ← h,
       comp_assoc, iso.inv_comp, comp_id]

variable [C.Linear KB] [C.Tensor] {W : C.Ob} {α Λ : Type} (g : WordGrid W α Λ)

private def rowPull {I : Type} (a : (I → GridBase α Λ) → KB) :
    GridBase (I × α) (I → Λ) → KB :=
  fun w => a (fun i => (w.1 i, fun j => w.2 (i,j)))

def power : PowerData W (GridBase α Λ) where
  act := g.letter.B
  acts I _ _ _ := (g.word I).B.comp (AlgHom.pi fun w =>
    Pi.evalAlgHom _ _ (fun i => (w.1 i, fun j => w.2 (i,j))))

variable {g}

theorem Integral.power {U : Type} {d : Words W U}
    (h : g.Integral d) : g.power.Integral d where
  letter p a := (h.letter p).B a
  word p a := (h.word p).B (rowPull a)

attribute [local wt] Ob.Hom.src_arr Ob.Hom.tgt_arr

theorem Valid.power (h : g.Valid) : g.power.Functorial where
  unary {I} _ _ _ _ i a := by
    have unit : (g.power.acts Unit (fun w => a (w ()))).arr = (g.power.act a).arr := by
      have e := h.unary.B a
      have := h.unary.on
      rwₒ [comp_id, id_comp] at e
      exact e
    -- Only this singleton identification uses transport between whole words.
    let e : Unit ≃ I := ⟨fun _ => i, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim ..⟩
    have step : W.wordRename e ⊚ (g.power.acts I (fun w => a (w i))).arr =
        (g.power.acts Unit (fun w => a (w ()))).arr ⊚ W.wordRename e := by
      apply flip (X := W.word I) (Y := W.word Unit)
        (by wt) (Ob.iso_reTen ..) (by wt) (by wt)
      exact (h.rename e).B (rowPull (fun w : Unit → GridBase α Λ => a (w ())))
    rw [W.wordRename_unique e, unit, id_comp (g.power.acts I _).on.tgt,
      comp_id ((g.power.act a).on.src.trans (W.word_unique I).symm)] at step
    exact step
  left {I J K} _ _ _ _ _ _ _ _ _ e a := by
    apply flip (X := W.word K) (Y := W.word I * W.word J)
      (by wt) (Ob.iso_splitTen ..) (by wt) (by wt)
    have t := (h.split e).B (rowPull a) 1
    simp only [Pi.one_apply, mul_one, map_one] at t
    exact t
  right {I J K} _ _ _ _ _ _ _ _ _ e a := by
    apply flip (X := W.word K) (Y := W.word I * W.word J)
      (by wt) (Ob.iso_splitTen ..) (by wt) (by wt)
    have t := (h.split e).B 1 (rowPull a)
    simp only [Pi.one_apply, one_mul, map_one] at t
    exact t

end OAI.NumberTheory.BSD.RADCOM.C11.WordGrid
