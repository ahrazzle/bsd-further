/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus

/-!
# Rational maps

Inverses, operation on cuts, degree control, subquotients, sums.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr} {X Y : W.G.Cut}

omit [W.Strict] in
theorem Integral.map_supermod (h : W.Integral A B f) (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) := by
  rw [← h.eta_lift]
  exact W.map_supermod (by wt) x y

namespace Rational

private theorem plusSwap' (a : W.Bundle A) (b : W.Bundle B) :
    W.Isom (A ⊞ B) (B ⊞ A) ((W.η.ob A).plusSwap (W.η.ob B)) :=
  W.isom (a.plus b) (by wt) (A.iso_plusSwap B)
    (by rwₒ [Ob.plusSwap, Ob.plusSwap, W.η.arr_pairT, W.η.arr_fstT, W.η.arr_sndT])

variable (h : W.Rational A B f)
include h

theorem inv (i : f.Iso) : W.Rational B A f.inv := by
  have on := h.on
  refine ⟨h.right,h.left,by wt, ?_⟩
  rw [← on.map_plusSwap_graph i]
  exact (plusSwap' h.left h.right).reg_map h.graph

theorem deg_graph_inv (i : f.Iso) :
    W.deg (B ⊞ A) f.inv.graph = W.deg (A ⊞ B) f.graph := by
  rw [← h.on.map_plusSwap_graph i, (plusSwap' h.left h.right).deg_map h.graph]

theorem pole_inv (i : f.Iso) :
    W.pole B A f.inv = W.pole A B f + (W.d B - W.d A) := by
  rw [pole, pole, h.deg_graph_inv i]
  ring

theorem reg_map (x : W.Reg A X) : W.Reg B (f.map X) :=
  h.integral.reg_map (h.below.reg_iff.mpr x)

theorem reg_comap (y : W.Reg B Y) : W.Reg A (f.comap Y) :=
  h.below.reg_iff.mp (h.integral.reg_comap y)

theorem reg_im : W.Reg B f.im := by
  rw [← Arr.map_full h.on.src]
  exact h.reg_map h.left.reg_full

theorem reg_ker : W.Reg A f.ker :=
  h.reg_comap h.right.reg_bot

/-! ## Subquotients -/

/-! ## Cancellation -/

theorem pole_postcomp_le (k : W.Integral B C g) :
    W.pole A C (g ⊚ f) ≤ W.pole A B f := by
  simpa only [k.pole_zero, zero_add] using k.rational.pole_comp h

/-! ## Pairing -/

theorem copair (k : W.Rational C B g) : W.Rational (A ⊞ C) B (f.copair g) :=
  (h.below.plus k.below).rational (h.integral.copair k.integral)

end Rational
end OAI.NumberTheory.BSD.RADCOM.Coh
