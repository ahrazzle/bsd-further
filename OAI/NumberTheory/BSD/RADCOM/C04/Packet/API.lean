/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic

/-!
# Typed packets and isomorphisms
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet Arr

variable {W : Coh} {P : GoodSet} {E : Curve} {s : Finset ℕ} {c : ℝ}

lemma Core.typed [W.Zonal] [W.RRegular P] {q : PacketRF W P E} (h : q.Core s c) :
    q.Typed s :=
  ⟨h.wall.laws.typed, h.le⟩

section Agreement
variable [W.Here] [W.RRegular P] {q q' : PacketRF W P E} {f k : HMat ℕ → (W.R P).Arr}

lemma Iso.congr (i : q.Iso s q' f)
    (e : ∀ ⦃A⦄, (WallDom.rat s).Valid A → f A = k A) : q.Iso s q' k where
  wall := i.wall.congr (WallDom.axes_closed ..) e
  cut_eq a v B w g b := by rw [← e a, i.cut_eq a v]

lemma Iso.symm (i : q.Iso s q' f) (t : q.Typed s) (t' : q'.Typed s) :
    q'.Iso s q (fun A => (f A).inv) where
  wall := i.wall.symm (WallDom.axes_closed ..) t.wall t'.wall
  cut_eq a v B w g b := by
    rw [← i.cut_eq a v, ← map_comp, ← Map.arr_compT _ (by wt), (i.wall.iso a).inv_comp,
      (i.wall.on a).src, Map.arr_idT, Ob.map_id]
    exact inf_eq_left.mpr (t.le a v ..)

end Agreement

end OAI.NumberTheory.BSD.RADCOM.PacketRF
