/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.TrailMass
public import OAI.NumberTheory.RankCircuits.Weave.ArcPair

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
variable {s l r : Slot} {g : Scale}

theorem arcFlags_sup (hs : z.Live s) (hl : l ≤ s) (X Y) :
    z.arcFlags s l (X ⊔ Y) = z.arcFlags s l X ⊔ z.arcFlags s l Y := by
  ext1; simp [z.cut_arcFlags hs hl,Hom.image_sup]

theorem arcFlags_shift (hs : z.Live s) (hl : l ≤ s) (X a ma) :
    z.arcFlags s l (X.shift a ma) = (z.arcFlags s l X).shift a ma := by
  rw [z.arcFlags_eq hs hl,CutMap.map_shift]

theorem fits_arcFlags (hs : z.Live s) (hl : l ≤ s) {X : (z.X s).Flag} (hx : X.Fits g) :
    (z.arcFlags s l X).Fits g := by
  rw [z.arcFlags_eq hs hl]; exact hx.map _


theorem sisters_slice (hs : z.Live s) (p : s.Sisters l r) :
    (z.rad s).slice l.a l.b = z.rad s l.b ∧
      (z.rad s).slice r.a r.b = Hom.id _ - z.rad s l.b := by
  rw [p.1,(z.rad_sized hs).slice_left, RadialView.slice,p.2.2.1,(z.rad_sized hs).right,p.2.1]
  exact ⟨rfl,rfl⟩

theorem dim_image_res (hs : z.Live s) (sub : l.RadSub s) (U) :
    ((z.res s l).image U).dim = (((z.rad s).slice l.a l.b).image U).dim := by
  rw [←z.widen_res hs sub,Hom.image_comp,(z.widen_inj hs sub).dim_image]

theorem sisters_dim (hs : z.Live s) (p : s.Sisters l r) (U) :
    ((z.res s l).image U).dim + ((z.res s r).image U).dim =
      U.dim + ((z.rad s l.b).image U).leak U := by
  rw [z.dim_image_res hs p.left,z.dim_image_res hs p.right,
      (z.sisters_slice hs p).1,(z.sisters_slice hs p).2,
      ((z.rad_sized hs).proj _).leak]
  ring

theorem sisters_tr (hs : z.Live s) (p : s.Sisters l r) (X) :
    (z.arcFlags s l X).tr + (z.arcFlags s r X).tr = X.tr + X.leak (z.rad s l.b) X := by
  layer t
  rw [z.cut_arcFlags hs p.left.le,z.cut_arcFlags hs p.right.le]
  have whole := z.sisters_dim hs p ⊤
  simp [ (z.res_surj hs p.left.le).range,(z.res_surj hs p.right.le).range] at whole
  have cell := z.sisters_dim hs p (X.cut t)
  simp only [Obj.Flag.cut_zero]
  split <;> simp <;> linarith

variable {X Y : (z.X s).Flag} (hs : z.Live s)
include hs

theorem radMass_tr (x : (z.rad s).Pieced g X) :
    s.RadMass g (fun v => (z.arcFlags s v X).tr) where
  legal := by legal
  sisters {m l r} sub p := by
    have e := z.sisters_tr (hs.mono sub.le) p (z.arcFlags s m X)
    rw [z.arcFlags_arcFlags hs sub.le p.left.le,
        z.arcFlags_arcFlags hs sub.le p.right.le] at e
    rtrop only [e,z.pieced_arcFlags hs sub.le x l.b]

end Station
end OAI.NumberTheory.RankCircuits.Square
