/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Panel
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C : W.C.Ob}

namespace Comm
variable (h : W.Comm A B)
include h

theorem meet_meet_of_below (k : W.Below C B) :
    W.meet (W.meet A B) C = W.meet A C := by
  have x := h.meet_right.comm_left k
  have y := h.trans k.comm.symm
  exact ((x.meet_left.trans h.meet_left).meet x.meet_right).antisymm
    ((y.meet_left.meet (y.meet_right.trans k)).meet y.meet_right)

theorem join_join_of_below (k : W.Below B C) :
    W.join (W.join A B) C = W.join A C := by
  have x := h.join_right.comm_right k
  have y := h.trans k.comm
  exact ((y.join_left.join (k.trans y.join_right)).join y.join_right).antisymm
    ((h.join_left.trans x.join_left).join x.join_right)

theorem gap_join_of_below (k : W.Below B C) :
    W.formGap (W.join A B) C = W.formGap A C := by
  rw [(h.join_right.comm_right k).gap_join, h.join_join_of_below k, (h.trans k.comm).gap_join]

end Comm

namespace Place

variable {v : W.Place} {X Y : W.G.Cut} {l u l' u' : ℝ}

namespace Dom

variable (x : v.Dom A X)
include x

private noncomputable def fee (v : W.Place) (l u : ℝ) (A B : W.C.Ob) (X : W.G.Cut) :=
  v.weight * u * len X - W.formGap (v.panel l u A X) B

private theorem fee_meet (b : v.Bound l u A B) :
    fee v l u A B X = v.weight * l * len X +
      (W.d (W.meet (v.panel l u A X) B) - W.d (v.shift l A)) := by
  rw [fee, ((x.hi_panel b.le).comm_left b.hi).gap_meet,
    x.d_panel b.le]
  ring

private theorem fee_lower (b : v.Bound l u A B) (p : l' ≤ l) :
    fee v l' u A B X = fee v l u A B X := by
  rw [fee, fee, ← x.panel_join p b.le, (x.comm_panel_shift (p.trans b.le) l).gap_join_of_below b.lo]

private theorem fee_upper (b : v.Bound l u A B) (p : u ≤ u') :
    fee v l u' A B X = fee v l u A B X := by
  rw [x.fee_meet (b.widen le_rfl p), x.fee_meet b, ← x.panel_meet b.le p,
    (x.comm_panel_shift (b.le.trans p) u).meet_meet_of_below b.hi]

private theorem fee_widen (b : v.Bound l u A B) (p : l' ≤ l) (q : u ≤ u') :
    fee v l' u' A B X = fee v l u A B X :=
  (x.fee_upper (b.widen p le_rfl) q).trans (x.fee_lower b p)

private theorem fee_indep (b : v.Bound l u A B) (b' : v.Bound l' u' A B) :
    fee v l u A B X = fee v l' u' A B X :=
  (x.fee_widen b (min_le_left ..) (le_max_left ..)).symm.trans
    (x.fee_widen b' (min_le_right ..) (le_max_right ..))

private theorem fee_formula (b : v.Bound l u A B) :
    fee v l u A B X / v.weight = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight := by
  rw [fee, ← (x.bound_panel b.le).gap_latticeCut b, x.latticeCut_panel b.le,
    Charge.gap, x.charge_winSpec b.le]
  have := v.pos
  field_simp
  ring

theorem J_eq (b : v.Bound l u A B) :
    v.J A B X = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight :=
  Classical.epsilon_spec (show ∃ r : ℝ, ∀ ⦃l u⦄, v.Bound l u A B →
      r = l * len X +
        W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight from
    ⟨fee v l u A B X / v.weight, fun _ _ b' => by
        rw [x.fee_indep b b', x.fee_formula b']⟩) b

private theorem weight_J (b : v.Bound l u A B) :
    v.weight * v.J A B X = fee v l u A B X := by
  rw [x.J_eq b, ← x.fee_formula b, mul_div_cancel₀ _ v.pos.ne']

theorem J_gap (b : v.Bound l u A B) :
    v.weight * v.J A B X = v.weight * u * len X - W.formGap (v.panel l u A X) B :=
  x.weight_J b

theorem J_sub_le (y : v.Dom A Y) (b : v.Bound l u A B) :
    v.J A B X - v.J A B Y ≤ u * gap X Y - l * gap Y X := by
  apply (mul_le_mul_iff_right₀ v.pos).mp
  rw [mul_sub, x.J_gap b, y.J_gap b]
  have e : len X = gap X Y - gap Y X + len Y := by
    rw [gap, gap, inf_comm]; ring
  rw [e]
  have c := (y.hi_panel b.le).comm_left (x.hi_panel b.le)
  linarith only [c.gap_triangle ((x.hi_panel b.le).comm_left b.hi), y.gap_panel_le b.le x]

theorem J_inc (y : v.Dom A Y) (b : v.Bound l u A B) (le : X ≤ Y) :
    l * (len Y - len X) ≤ v.J A B Y - v.J A B X ∧
    v.J A B Y - v.J A B X ≤ u * (len Y - len X) := by
  have e : gap X Y = 0 := by rw [gap, inf_of_le_left le, sub_self]
  have f : gap Y X = len Y - len X := by rw [gap, inf_of_le_right le]
  have h := x.J_sub_le y b
  have k := y.J_sub_le x b
  rw [e, f] at h k
  constructor <;> linarith only [h, k]

/-! ## Change of lattice -/

theorem lat (b : v.Lat A B) : v.Dom B X := b.comm.dom_iff.mp x

variable {s t : ℝ}

end Dom
end Place

namespace Reg
variable {v : W.Place} {X : W.G.Cut} {l u : ℝ} (x : W.Reg A X)
include x

theorem deg_lat (b : v.Lat A B) : W.deg B X = W.deg A X + v.weight * v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have y := x.shift v u
  have e : W.sat B X =
      (W.incl B (v.shift u A)).comap (W.sat (v.shift u A) X) := by
    rw [← y.sat_comap (W.incl_bundle_on ..), b.hi.eta_incl,
        comap_id, b.hi.eta, inf_of_le_left y.le]
  rwₒ [(x.dom v).J_gap b,
    ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, x.winSpec_eq_proj v b.le,
    W.charge.gap_map, b.comap_latticeCut, Charge.gap, charge_sat,
    v.deg_shift u x, inf_comm,
    ← W.charge.comap_mono_arr b.hi.mono_incl, ← e, charge_sat]
  ring

theorem deg_modif {h} {U} (p : 0 ≤ h) (u : U ≤ (v.red h A).full) :
    W.deg (v.modif h A U) X =
      W.deg A X - W.charge.gap (v.spec h A X) U := by
  have b := v.bound_modif p x.bundle U
  rw [x.deg_lat b.lat, (x.dom v).J_gap b, ← ((x.dom v).bound_panel b.le).gap_latticeCut b,
    (x.dom v).latticeCut_panel b.le, v.winSpec_neg_zero, v.latticeCut_neg_zero,
    v.modifCut_modif p x.bundle u]
  ring

end Reg

namespace Place.Lat

variable {v : W.Place} (b : v.Lat A B)
include b

end Place.Lat

namespace Map
variable {V : Coh} [V.Strict] {F : W.Map V} {v : W.Place} {w : V.Place} {X : W.G.Cut}

theorem Places.panel_reg (p : F.Places v w) (x : W.Reg A X) {l u} (e : l ≤ u) :
    F.c.ob (v.panel l u A X) = w.panel l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.panel
  rw [p.latticeOf ((x.dom v).winSpec_le e), p.winSpec_reg e x]

theorem SpecPlaces.J (p : F.SpecPlaces v w) (x : W.Host A X) (b : v.Lat A B) :
    w.J (F.c.ob A) (F.c.ob B) (F.g.cut X) = v.J A B X := by
  obtain ⟨l,u,b⟩ := b
  have d := p.left.dom x
  apply mul_left_cancel₀ w.pos.ne'
  rw [(p.dom d).J_gap (p.bound b), p.weight, d.J_gap b, F.len_cut x.le, ← p.panel b.le x,
      F.formGap ((d.hi_panel b.le).comm_left b.hi)]

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
