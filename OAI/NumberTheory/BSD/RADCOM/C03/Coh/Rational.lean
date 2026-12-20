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

set_option maxHeartbeats 60000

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

theorem map_supermod (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.integral.map_supermod x' y, h.below.deg_diff_le x',
    h.below.deg_le (x'.inf (h.integral.reg_comap y))]

theorem deg_ker_im :
    W.d A ≤ W.deg A f.ker + W.deg B f.im + W.pole A B f := by
  have := h.map_supermod h.left.reg_full h.right.reg_bot
  rwa [W.deg_full, h.right.deg_bot, add_zero, bot_sup_eq, Arr.map_full h.on.src,
    ← Arr.ker, inf_eq_right.mpr h.reg_ker.le] at this

/-! ## Subquotients -/

section
variable (x : W.Reg A X) (y : W.Reg B Y) (le : f.map X ≤ Y)
include x y le

end

/-! ## Cancellation -/

theorem pole_postcomp_le (k : W.Integral B C g) :
    W.pole A C (g ⊚ f) ≤ W.pole A B f := by
  simpa only [k.pole_zero, zero_add] using k.rational.pole_comp h

/-! ## Pairing -/

section
variable (k : W.Rational C D g)
include k

theorem plus : W.Rational (A ⊞ C) (B ⊞ D) (f ⊞ g) :=
  (h.below.plus k.below).rational (h.integral.plus k.integral)

end

theorem copair (k : W.Rational C B g) : W.Rational (A ⊞ C) B (f.copair g) :=
  (h.below.plus k.below).rational (h.integral.copair k.integral)

/-! ## Rational cancellation -/

end Rational
end OAI.NumberTheory.BSD.RADCOM.Coh
