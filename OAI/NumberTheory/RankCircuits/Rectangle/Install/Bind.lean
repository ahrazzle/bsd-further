/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wide
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.WakeDigit
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Curtain
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Spill
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Light
public import OAI.NumberTheory.EllipticRank.Rebase.Mount
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Kernel
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Rendezvous
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.Boost
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Lift
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Regatta

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow

variable [PrismAPI] (z : Boat) [Fair z]

open HX.Obj

omit [PrismAPI] in
lemma kernel_zone {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} {f : X ⟶ₕ Y}
    (h : f.Surjective) (d : X.den = ⊥) :
    f.ker.zone.dim = X.dim - Y.dim := by
  have a := f.dim_ker_add_range
  rw [h.range, Sub.dim_top, Sub.dim, d, Zone.dim_bot, sub_zero] at a
  exact eq_sub_of_add_eq a

lemma kern {s p x} (hs : z.Live s) (hp : z.Has p) (hx : z.Wide x) :
    (z.launch₂ s p x).ker.zone = z.red₂ p (z.ev s x).ker.zone := by
  apply Eq.symm
  apply Zone.eq_of_le_of_dim_ge
  · exact z.launch₂_kernel hp hs hx.width
  · have r := (z.free_red₂ hp (z.ev s x).ker.zone).dim
    rw [Zone.dim_obj] at r
    rw [r, kernel_zone (z.ev_surj_large hs hx.width (by trop)) rfl,
      kernel_zone (z.launch₂_full hp hs hx) rfl, (z.free_hull₂ hp hs).dim,
      z.dim_V_mass hx.width, z.dim_X_mass hs]
    change (z.V₂ x p).dim - _ ≤ _
    rw [(z.free_V₂_mass hp hx.width).dim, mul_sub]

open Classical
lemma trays : TrayPage z.press where
  free_Y₂_mass s p := z.free_hull₂ p s
  ey₂_wide s p x := ⟨z.launch₂_full p s x, kern z s p x⟩
  roll_le_tray s p q := z.roll_basket p s q
  pour_surj s p q := z.drain_surj p s q
  pour_ker s p q := z.drain_ker p s q
  tray_unwind s p q := z.basket_unwind p s q
  pour_sub s p q a b h := z.drain_change p s q a b (flies_iff.mp h)
  ey₂_vy₂ s p := z.launch_iy₂ p s
  res₂_ey₂ s l p x := z.clip_launch₂ p s x.strip l
  pour_res s l p q a := z.drain_res p s q a l
  pour_ver s p q a b ok h := z.drain_ver p s q a b ok (flies_iff.mp h)
  pour_ey s p q x := z.drain_launch p s q x.strip
  pour_more s p q r a := z.drain_more p s q a r

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow

variable [PrismAPI] (z : Boat) [Fair z]

abbrev air : Air z.press where
  fly₂ := z.carry₂
  legal_fly₂ := by legal

lemma wind : AirPage z.air where
  aux_spec s p e n t m l g := by
    rw [Hom.image_le]
    exact z.aux s p e n t m l g
  fly₂_one s p := z.carry₂_one p s
  fly₂_add s p h k := z.carry₂_add p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_mul s p h k := z.carry₂_mul p s (flies_iff.mp h) (flies_iff.mp k)
  fly₂_mask s p := z.carry₂_mask p s
  pour_fly s p q a b h k := z.carry_drain p s q a b (flies_iff.mp h) (flies_iff.mp k)
  fly₂_ver s p := z.carry₂_ver p s
  emit₂_MM s p x y c h := z.spill_graph₂ p s x.width y.width c (flies_iff.mp h)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow

variable [PrismAPI] (z : Boat) [Fair z]

lemma flights : FlightPage z.press where
  flies_zero s p m n := flies_iff.mpr (z.visa_zero s p m n)
  flies_add h k := flies_iff.mpr ((flies_iff.mp h).add (flies_iff.mp k))
  flies_neg h := flies_iff.mpr (flies_iff.mp h).neg
  flies_mul h k := flies_iff.mpr ((flies_iff.mp h).mul (flies_iff.mp k))
  flies_res _ l h := flies_iff.mpr ((flies_iff.mp h).mono l)
  flies_ok h := (flies_iff.mp h).1
  flies_sep h e i l s := flies_iff.mpr (z.visa_ok h (Or.inl i) e l s)
  flies_coherent h i e l s := flies_iff.mpr (z.visa_ok h (Or.inr i) e l s)
  flies_twist s p m e := flies_iff.mpr (z.visa_twist s p m e)
  sub_shape e l s p := flies_iff.mpr (z.visa_shape e l s p)
  sub_sep s p := flies_iff.mpr (z.visa_sep s p)
  sub_ratio s p := flies_iff.mpr (z.visa_ratio s p)

lemma heat : HotPage z.press where
  free_Y_mass {_ _ m} s p _ := z.free_hull p s m
  resY_self s p := z.clipHull_self p s
  resY_comp s l p a := z.clipHull_comp p s a l
  resY_surj_canon s l p := z.clipHull_surj p s z.valid_canon l
  resY_surj_thick s l p a _ := z.clipHull_surj p s a l
  resY_ey s l p x := z.clip_launch p s x.strip l
  radY_on s p := z.radar_on p s
  resY_radY s l p a := z.clipHull_radar p s a l
  radY_rank_mass s p a := z.radar_rank p s a
  ey_surj s p x l := z.launch_full p s x (z.mild l)
  ey_vy s p := z.launch_iy p s
  fly_one s p := z.carry_one p s
  fly_add s p a b h k :=
    z.carry_add p s a b (flies_iff.mp h) (flies_iff.mp k)
  fly_mul s p a b c h k :=
    z.carry_mul p s a b c (flies_iff.mp h) (flies_iff.mp k)
  resY_fly s l p a b h := z.clipHull_carry p s a b l (flies_iff.mp h)
  radY_fly s p a b h := z.radar_carry p s a b (flies_iff.mp h)
  fly_mask_le s p a U f := z.carry_mask p s a f U
  Y_off s p a := congrArg Stage.obj (z.hull_off s p a)

  powY_range_le s p a h l := z.power_range_le p s a h (z.mild l)
  le_powY_range s p a h l := z.le_power_range p s a h (z.mild l)
  cost_canon s p := by
    change z.unit * z.wharf _ _ _ = _
    rw [z.wharf_canon p s,mul_zero]
  cost_twist_mass s p a h := by
    change z.unit * z.wharf _ _ _ = _
    rw [z.wharf_twist p s a h,mul_sub]
  dim_changeY_mass {i q m n} s p a b h := by
    apply ((div_eq_iff z.unit_pos.ne').mp (z.carry_dim p s a b (flies_iff.mp h))).trans
    change _ = z.B * (z.unit * z.G.res i.mu) - (z.unit * z.wharf i q n - z.unit * z.wharf i q m)
    ring

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow

variable [PrismAPI] (z : Boat) [Fair z]

lemma digits : DigitPage z.press where
  cut_vy p x y l := z.snip_iy p x y (z.mild l)
  cut_comp p x y w l _ := z.snip_comp p x.strip y.strip w.strip (z.mild l)
  arc_on p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).on
  arc_step p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).slice
  arc_shift {p x a} _ _ _ := z.lunar_shift p x a
  arc_free_mass p x := z.lunar_free p x.strip
  cut_arc {_ _ _ a} p x y l _ := z.snip_lunar p x.strip y.strip (z.mild l) a
  arc_shift_vy {_ _ _ _ a} p x y g _ := z.lunar_shift_iy p x y (z.mildEq g) a
  cut_shift_zero p x y g b l := z.snip_shift_zero p x y (z.mild g) b (z.mild l)
  ey_arc_surj s p x l := z.launch_arc p s x (.of_le l.le)
  ey_prefix_eq s p x b _ g h l :=
    z.level_eq s x.strip ⟨p,b.strip,z.mildEq g.symm⟩ h (z.mild l)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

lemma spring_chip (s : Stamp) (q : ℕ) (c : A.Chip) :
    (c.room (s.notch n q)).ghost = (c.room s).spring q := by
  rw [Cabin.ghost,Cabin.code,Cabin.spring]
  have j : (c.room (s.notch n q)).j = (c.room s).j := rfl
  rw [j]
  by_cases l : c.Lit s
  · rw [Chip.room_on (s := s.notch n q) l, Stamp.notch_m, Chip.room_on l]
  · rw [Chip.room_off (s := s.notch n q) l,Chip.room_off l,Nat.zero_min]

def trim {I J : Type} [Fintype I] (s : Stamp) (f : J → Gal(k₀.K/ℚ) → k₀.K)
    (l : I → J) (k : I → ℤ) : A.Rod I I :=
  fun c => (c.room s).trimNib f l k

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)

@[internal] def trim (s : Slot) (p : HPrime)
    (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) : z.Pen p :=
  ★[A := z.atlas p,t := z.finite](letI := @Fintype.ofFinite _ t; A.trim s f l k)

@[internal] def antiskew (k : z.L ⟶ᵢ fixed ℤ) : z.L ⟶ᵢ fixed ℤ := ★(-k)

lemma trim_cancel (s p) : z.trim s p f l k * z.trim s p f l (z.antiskew k) = 1 := by
  astd; funext; exact Cabin.trim_cancel ..

lemma trim_preserves (s p t a) :
    (z.trim s p f l k).Sends (z.berth t a) (z.berth t a) := by
  rw [← Rod.pull_iff]
  astd; intro c; exact Cabin.trim_preserves ..

variable {f} (u : ∀ j, z.k.TensorUnit p (f j))
include u

omit [PrismAPI] in
lemma whirl_ok : z.OkLocal (z.atPrime p (z.spin f l k)) := by
  standardize with u
  intro v σ i j; exact Cabin.whirl_ok l k u σ i j v

lemma boost_ghost {A B h} (uh : z.HasOrder A B l k h) (s) {r}
    (w : z.Note s r (z.atPrime p (z.spin f l k))) (q) :
    (z.nib (z.fromInt A) * (z.trim s p f l k * (r * z.nib (z.fromInt B)))).Sends
      (z.ghost (z.notch s q)) (z.ghost (z.notch s (q + h))) := by
  rw [← Rod.pull_iff]
  astd with u uh w
  intro c
  change lanes _ (c.room _).ghost ≤ (lanes _ (c.room _).ghost).comap _
  rw [Atlas.spring_chip, Atlas.spring_chip]
  exact Cabin.boost_ghost _ uh u q (w c)

end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)
variable (hp : z.Has p) (hs : z.Live s)

section
include hp hs

lemma plot_trim :
    z.Cruise (z.sail s s p .sep .sep (z.trim s p f l k)) (z.trim s p f l k) :=
  z.plot_sail hp hs hs z.valid_sep z.valid_sep (z.trim_preserves ..)

lemma bij_trim : (z.sail s s p .sep .sep (z.trim s p f l k)).Bijective := by
  have g := z.plot_trim f l k hp hs
  have h := z.plot_trim f l (z.antiskew k) hp hs
  have m := (z.model_hull hp hs z.valid_sep).idPlot
  -- The source and target are the same hull, so a right inverse suffices.
  have c := (g.comp h).eq m (z.trim_cancel ..)
  exact Hom.Surjective.bijective (fun _ y =>
    ⟨z.sail s s p .sep .sep (z.trim s p f l (z.antiskew k)) y, by simpa using Hom.congr c y⟩) le_rfl

end

open Classical in
/-- Gauge correction on separated mode. -/
def trueGlass (s : Slot) (p : HPrime) {J : NSA.Obj.{0}}
    (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) :
    (z.hull s p .sep).obj.Aut :=
  if h : z.Live s ∧ z.Has p then ⟨_,z.bij_trim f l k h.2 h.1⟩ else .refl _

include hp hs

lemma plot_trueGlass :
    z.Cruise (z.trueGlass s p f l k).hom (z.trim s p f l k) := by
  rw [trueGlass,dite_eq_left (And.intro hs hp)]
  exact z.plot_trim f l k hp hs

lemma fix_true {U L} (m : Marks (z.hull s p .sep) U L) (d : z.stern s .sep ≤ L)
    (h : (z.trim s p f l k).Sends L L) :
    (z.trueGlass s p f l k).hom.image U = U :=
  HX.Obj.Sub.eq_of_le_of_dim_ge ((z.plot_trueGlass f l k hp hs).paints.maps m m d h)
    ((z.trueGlass s p f l k).dim_image U).ge

lemma true_canon :
    (z.trueGlass s p f l k).hom.image (z.carry s p .canon .sep 1).range =
      (z.carry s p .canon .sep 1).range := by
  refine z.fix_true f l k hp hs (z.carry_one_range hp hs z.valid_canon z.valid_sep ?_)
    (z.stern_top hp hs z.valid_sep z.valid_canon)
    ((Wind.sends ..).mpr (z.trim_preserves ..))
  exact z.visa_one (by standardize; decide) (z.berth_shape (by standardize; decide) (by standardize; decide) _)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

variable {J : NSA.Obj.{0}}
variable (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K) (l : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ)
variable (hp : z.Has p) (hs : z.Live s)

/-- Tail via kernel toward notched slot. -/
def fishtail (s : Slot) (p : HPrime) (q : ℕˢ) :=
  (z.clipHull s (z.notch s q) p .sep).ker

include hp hs

lemma marks_fishtail (q) :
    Marks (z.hull s p .sep) (z.fishtail s p q)
      (z.stern (p := p) s .sep ⊔ z.ghost (z.notch s q)) := by
  have m := (z.plot_clipHull hp hs z.valid_sep (z.notch_le s q)).ker
  rwa [Rod.one_pull,stern,← z.berth_pad (z.notch_le s q),Wind.sup,z.ghost_wind] at m

lemma raise_tail {r : z.Pen p} {g : (z.hull s p .sep).obj.End} (c : z.Cruise g r)
    {a b} (d : r.Sends (z.ghost (z.notch s a)) (z.ghost (z.notch s b))) :
    g.image (z.fishtail s p a) ≤ z.fishtail s p b :=
  c.paints.maps (z.marks_fishtail hp hs _) (z.marks_fishtail hp hs _) le_sup_left
    ((c.low.to le_sup_left).sup (d.to le_sup_right))

variable {f} (u : ∀ j, z.k.TensorUnit p (f j))
include u

lemma true_torque {A B h} (uh : z.HasOrder A B l k h) (q) :
    ((z.upright s p .sep .sep (z.fromInt A)).comp
      ((z.trueGlass s p f l k).hom.comp
      ((z.carry s p .sep .sep (z.atPrime p (z.spin f l k))).comp
      (z.upright s p .sep .sep (z.fromInt B))))).image (z.fishtail s p q)
        ≤ z.fishtail s p (q+h) := by
  have n := z.note_poem s (z.atPrime p (z.spin f l k))
  have c := z.cruise_note hp hs z.valid_sep z.valid_sep n
    (n.stable _ (z.whirl_ok l k u) (Or.inl le_rfl))
  exact z.raise_tail hp hs
    ((z.cruise_upright hp hs z.valid_sep (z.ok_fromInt A)).comp
      ((z.plot_trueGlass f l k hp hs).comp
        (c.comp (z.cruise_upright hp hs z.valid_sep (z.ok_fromInt B)))))
    (z.boost_ghost l k u uh s n q)

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow

variable [PrismAPI] (z : Boat) [Fair z]

open Hinge

lemma lenses : LensPage z.press where
  lo_surj := full_Lo (z := z)
  hi_surj := full_Hi (z := z)
  dim_Lens_mass := glass_dim (z := z)
  lo_ey := sights_launch (z := z)
  ey_joint h x g := sights_fill (z := z) h x (.of_le g.le)
  le_lo_ker h := ker_Lo_above (z := z) h
  lo_ker_le h := ker_Lo_below (z := z) h
  le_hi_ker h g := ker_Hi_above (z := z) h (z.mild g)
  hi_ker_le h g := ker_Hi_below (z := z) h (z.mild g)
  lo_ker_layer h := ker_Lo_layer (z := z) h
  focus_comm h := shrink_sights (z := z) h
  beam_comm h := shine_comm (z := z) h

lemma gauges : Gauges z.press where
  correct f l k hs hp u :=
    ⟨z.trueGlass _ _ f l k, z.true_canon f l k hp hs, z.true_torque l k hp hs u⟩
  sep_surj hs hp l := z.clipHull_surj hp hs z.valid_sep l

end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow

variable [PrismAPI] (z : Boat) [Fair z]

theorem fitted : Pages z.press where
  toSectionPage := z.hoist_sections _
  toColdPage := z.hoist_cold _
  toFlightPage := z.flights
  toHotPage := z.heat
  toTrayPage := z.trays
  toDigitPage := z.digits
  toLensPage := z.lenses

end Boat

theorem regatta [PrismAPI] : Regatta := by
  intro z fair
  exact ⟨z.stencil,z.fitted,z.gauges,z.air,z.wind⟩

end OAI.NumberTheory.RankCircuits.Square
