/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Layered

/-!
# Saturating layered inequalities
-/

public section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory

variable {X : Type*} [Flags X]

namespace Layered
variable {f g : X → ℝ}

lemma eq (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (hf.le hg ht x (fun t => (h t).le)) (hg.le hf ht.symm x (fun t => (h t).ge))

lemma mul_const (hf : Layered f) (c : ℝ) : Layered (fun x => f x * c) := by
  simpa only [mul_comm _ c] using hf.const_mul c

end Layered

lemma pair_eq_prod (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y :=
  (Layered.pair_left y).eq (Layered.len.mul_const (len y))
    (by simp [ind_top, pair_comm _ y, pair_anchor, len_anchor, hr]) x (by simpa only [len_ind])

lemma pair_eq_prod₂ (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod hr x y (fun s => ?_)
  rw [pair_comm, mul_comm, ← len_ind]
  exact pair_eq_prod hr _ _ fun t => by rw [pair_ind, len_ind, inf_comm, h, mul_comm]

end OAI.NumberTheory.ShaFiniteness
