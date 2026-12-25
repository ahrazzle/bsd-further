/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Object

/-!
# Subspaces

`X.Sub` for `X : C.Obj`. Membership notation as for zones:
`x ∈ₕ U` expands to `U.contains x`, so annotate the RHS if needed.
`U ≤ V` means inclusion on elements at every precision. Checking top
precision alone suffices (`Obj.Sub.le_iff`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

namespace Obj

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

/-- Subspaces, presented as the zones between the denominator
and numerator (inclusive). -/
protected structure Sub (X : C.Obj) where
  zone : C.Zone X.wire
  lo : X.den ≤ zone
  hi : zone ≤ X.num

namespace Sub

instance : Law X.Sub C.zoneSpace := Law.pull zone

instance : AllLegal X.Sub := ⟨fun U => legal_all U.zone⟩

@[legal] theorem legal_mk : Legal (@Obj.Sub.mk G kx C) := by
  legal_intro I X hX U hU lo hlo hi hhi
  exact hU

@[legal] theorem legal_zone : Legal (@zone G kx C) := by
  legal_intro I X hX U hU
  exact hU

theorem zone_injective : Function.Injective (@zone G kx C X) := by
  rintro ⟨z,_,_⟩ ⟨z',_,_⟩ h
  change z = z' at h; subst z; rfl

variable {U V : X.Sub} {x y : X.El s}

@[simp] theorem zone_inj : U.zone = V.zone ↔ U = V := zone_injective.eq_iff

def contains (U : X.Sub) (x : X.El s) : Prop :=
  ∃ p, ∃ h : p ∈ₕ U.zone, x = X.view p (U.hi h)

@[simp] theorem view_mem {p : C.Pin s X.wire} {h : p ∈ₕ X.num} :
    X.view p h ∈ₕ U ↔ p ∈ₕ U.zone := by
  constructor
  · rintro ⟨q,k,e⟩
    simpa using U.zone.add_mem (U.lo (view_eq.mp e)) k
  · exact fun hp => ⟨p,hp,rfl⟩

@[simp] theorem zero_mem (U : X.Sub) : (0 : X.El s) ∈ₕ U := ⟨0,U.zone.zero_mem,rfl⟩

theorem add_mem (U : X.Sub) (hx : x ∈ₕ U) (hy : y ∈ₕ U) : x + y ∈ₕ U := by
  obtain ⟨p,h,rfl⟩ := hx
  obtain ⟨q,k,rfl⟩ := hy
  exact ⟨_,U.zone.add_mem h k,rfl⟩

@[simp] theorem neg_mem_iff : -x ∈ₕ U ↔ x ∈ₕ U := by induction x using El.ind; simp
theorem neg_mem (U : X.Sub) (hx : x ∈ₕ U) : -x ∈ₕ U := neg_mem_iff.mpr hx
theorem sub_mem (U : X.Sub) (hx : x ∈ₕ U) (hy : y ∈ₕ U) : x - y ∈ₕ U :=
  sub_eq_add_neg x y ▸ U.add_mem hx (U.neg_mem hy)

@[simp] theorem exists_mem (U : X.Sub) : ∃ x : X.El s, x ∈ₕ U := ⟨0,U.zero_mem⟩

@[ext] theorem ext (h : ∀ x : X.El ⊤, x ∈ₕ U ↔ x ∈ₕ V) : U = V := by
  apply zone_injective
  ext p
  constructor
  · intro hp; exact view_mem.mp ((h (X.view p (U.hi hp))).mp (view_mem.mpr hp))
  · intro hp; exact view_mem.mp ((h (X.view p (V.hi hp))).mpr (view_mem.mpr hp))

-- Keep inclusion on elements so that callers can apply a containment proof to a member.
instance : LE X.Sub := ⟨fun U V => ∀ ⦃s⦄ ⦃x : X.El s⦄, x ∈ₕ U → x ∈ₕ V⟩
instance : LT X.Sub := ⟨fun U V => U ≤ V ∧ ¬ V ≤ U⟩
instance : Bot X.Sub := ⟨⟨X.den, le_rfl, X.le⟩⟩
instance : Top X.Sub := ⟨⟨X.num, X.le, le_rfl⟩⟩
instance : Min X.Sub := ⟨fun U V => ⟨_, le_inf U.lo V.lo, inf_le_left.trans U.hi⟩⟩
instance : Max X.Sub := ⟨fun U V => ⟨_, U.lo.trans le_sup_left, sup_le U.hi V.hi⟩⟩

private theorem zone_leAt_iff : U.zone ⊆[s] V.zone ↔ ∀ ⦃x : X.El s⦄, x ∈ₕ U → x ∈ₕ V := by
  simp only [Zone.leAt_iff, forall_view, view_mem]
  exact ⟨fun h p _ hp => h hp, fun h p hp => h p (U.hi hp) hp⟩

@[simp] theorem zone_le : U.zone ≤ V.zone ↔ U ≤ V :=
  forall_congr' fun s => zone_leAt_iff (s := s) (U := U) (V := V)

@[simp] theorem zone_bot : (⊥ : X.Sub).zone = X.den := rfl
@[simp] theorem zone_top : (⊤ : X.Sub).zone = X.num := rfl
@[simp] theorem zone_inf (U V : X.Sub) : (U ⊓ V).zone = U.zone ⊓ V.zone := rfl
@[simp] theorem zone_sup (U V : X.Sub) : (U ⊔ V).zone = U.zone ⊔ V.zone := rfl

instance : Lattice X.Sub :=
  zone_injective.lattice zone zone_le
    (by
      intro A B
      rw [lt_iff_le_not_ge, zone_le, zone_le]
      exact Iff.rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder X.Sub where
  bot_le U := zone_le.mp U.lo
  le_top U := zone_le.mp U.hi

instance : IsModularLattice X.Sub where
  sup_inf_le_assoc_of_le {_ V _} h :=
    zone_le.mp (sup_inf_le_assoc_of_le V.zone (zone_le.mpr h))

@[simp] theorem mem_bot : x ∈ₕ (⊥ : X.Sub) ↔ x = 0 := by
  induction x using El.ind; simp

@[simp] theorem mem_top : x ∈ₕ (⊤ : X.Sub) := by
  induction x using El.ind with | view p h => simpa

@[simp] theorem mem_inf : x ∈ₕ U ⊓ V ↔ x ∈ₕ U ∧ x ∈ₕ V := by
  induction x using El.ind; simp

@[hx_mem] theorem mem_sup :
    x ∈ₕ U ⊔ V ↔ ∃ y ∈ₕ U, ∃ z ∈ₕ V, y + z = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,hq,r,hr,rfl⟩ := Zone.mem_sup.mp (show p ∈ₕ U.zone ⊔ V.zone from h)
    exact ⟨X.view q (U.hi hq), view_mem.mpr hq,
      X.view r (V.hi hr), view_mem.mpr hr, rfl⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩
    rw [add_view, view_mem, zone_sup]
    exact Zone.mem_sup.mpr ⟨q,hq,r,hr,rfl⟩

@[legal] theorem legal_bot : Legal (fun X : C.Obj => (⊥ : X.Sub)) := by legal
@[legal] theorem legal_top : Legal (fun X : C.Obj => (⊤ : X.Sub)) := by legal
@[legal] theorem legal_inf : Legal (fun (X : C.Obj) (U V : X.Sub) => U ⊓ V) := by legal
@[legal] theorem legal_sup : Legal (fun (X : C.Obj) (U V : X.Sub) => U ⊔ V) := by legal

theorem le_iff : U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, x ∈ₕ U → x ∈ₕ V := by
  rw [← zone_le, ← leAt_top, zone_leAt_iff]

instance : ObsOrder X.Sub G where
  holds s U V := ∀ ⦃x : X.El s⦄, x ∈ₕ U → x ∈ₕ V
  holdsTop _ _ := le_iff.symm
  spec _ _ _ h := fun _ hx => h hx
  transitive _ _ _ _ h g := fun _ hx => g (h hx)

theorem leAt_zone : U.zone ⊆[s] V.zone ↔ U ⊆[s] V := zone_leAt_iff

theorem leAt_iff : U ⊆[s] V ↔ ∀ ⦃x : X.El s⦄, x ∈ₕ U → x ∈ₕ V := .rfl

theorem eqAt_iff : U ≡[s] V ↔ ∀ x : X.El s, x ∈ₕ U ↔ x ∈ₕ V :=
  ⟨fun h _ => ⟨fun hx => h.1 hx, fun hx => h.2 hx⟩,
    fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem eqAt_mem (h : U ≡[s] V) : x ∈ₕ U ↔ x ∈ₕ V := eqAt_iff.mp h x

def dim (U : X.Sub) : G.R := U.zone.dim - X.den.dim

@[legal] theorem legal_dim : Legal (@dim G kx C) := by unfold dim; legal

@[simp] theorem dim_bot : (⊥ : X.Sub).dim = 0 := by simp [dim]

def leak (U V : X.Sub) : G.R := U.dim - (U ⊓ V).dim

@[legal] theorem legal_leak : Legal (@leak G kx C) := by unfold leak; legal

@[simp] theorem leak_zone (U V : X.Sub) : U.zone.leak V.zone = U.leak V := by
  simp [Zone.leak, leak, dim]

theorem leAt_iff_vanish : U ⊆[s] V ↔ s.Vanish (U.leak V) := by
  rw [← leAt_zone, Zone.leAt_iff_vanish, leak_zone]

@[simp] theorem leak_eq_zero : U.leak V = 0 ↔ U ≤ V := by
  rw [← leak_zone, Zone.leak_eq_zero, zone_le]

theorem dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  sub_le_sub_right (Zone.dim_mono (zone_le.mpr h)) _

theorem eq_of_le_of_dim_ge (h : U ≤ V) (d : V.dim ≤ U.dim) : U = V :=
  zone_injective (Zone.eq_of_le_of_dim_ge (zone_le.mpr h) ((sub_le_sub_iff_right _).mp d))

theorem leak_nonneg (U V : X.Sub) : 0 ≤ U.leak V :=
  leak_zone U V ▸ Zone.leak_nonneg U.zone V.zone

theorem dim_nonneg (U : X.Sub) : 0 ≤ U.dim :=
  dim_bot ▸ dim_mono bot_le

@[simp] theorem dim_eq_zero : U.dim = 0 ↔ U = ⊥ :=
  ⟨fun h => (eq_of_le_of_dim_ge bot_le (by rw [dim_bot, h])).symm,
    by rintro rfl; exact dim_bot⟩

theorem dim_inf_add_sup (U V : X.Sub) :
    (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  rw [dim, dim, dim, dim, zone_inf, zone_sup,
    sub_add_sub_comm, Zone.dim_inf_add_sup, ← sub_add_sub_comm]

theorem leak_eq (U V : X.Sub) : U.leak V = (U ⊔ V).dim - V.dim := by
  rw [← leak_zone, Zone.leak_eq, dim, dim, zone_sup, sub_sub_sub_cancel_right]

end Sub

/-- Length of an object. -/
def dim (X : C.Obj) : G.R := (⊤ : X.Sub).dim

@[legal] theorem legal_dim : Legal (@dim G kx C) := by unfold dim; legal
@[simp] theorem Sub.dim_top : (⊤ : X.Sub).dim = X.dim := rfl

theorem dim_nonneg (X : C.Obj) : 0 ≤ X.dim := Sub.dim_nonneg _
theorem Sub.dim_le (U : X.Sub) : U.dim ≤ X.dim := Sub.dim_mono le_top

/-- Intersect with the numerator and take the image. -/
def hull (X : C.Obj) (U : C.Zone X.wire) : X.Sub :=
  ⟨U ⊓ X.num ⊔ X.den, le_sup_right, sup_le inf_le_right X.le⟩

@[legal] theorem legal_hull : Legal (@hull G kx C) := by unfold hull; legal

@[hx_mem] theorem mem_hull {U : C.Zone X.wire} {x : X.El s} :
    x ∈ₕ X.hull U ↔ ∃ p ∈ₕ U, ∃ h, X.view p h = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    change p ∈ₕ U ⊓ X.num ⊔ X.den at h
    obtain ⟨q,hq,r,hr,rfl⟩ := Zone.mem_sup.mp h
    obtain ⟨hu,hn⟩ := Zone.mem_inf.mp hq
    exact ⟨q, hu, hn, view_eq.mpr (by simpa)⟩
  · rintro ⟨p,h,k,rfl⟩
    rw [Sub.view_mem]
    exact (show U ⊓ X.num ≤ (X.hull U).zone from le_sup_left) (Zone.mem_inf.mpr ⟨h,k⟩)

end Obj
end OAI.NumberTheory.RankCircuits.HX
