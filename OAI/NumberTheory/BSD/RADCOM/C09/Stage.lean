/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Arithmetic

public import OAI.NumberTheory.BSD.RADCOM.C09.Spine
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Collision
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Fun
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Star
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Pan
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Service
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Price
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Base.Shade
import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Supply
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LawProof

namespace OAI.NumberTheory.BSD.RADCOM.C09
open Energy

/--
Equality of costs on lower-semicontinuous profiles suffices:
scaling is only needed there, and packets are lsc.
-/
private theorem scaling {G : QGroup} {h : Price G} (k : KernelPrice G) [k.Basic]
    (he : ∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k.cost w P)
    : ScalingLaw h := by
  constructor
  · intro P hP w _
    rw [he w hP]
    exact KernelPrice.Basic.lower hP w
  · intro P hP w _ z
    rw [he _ (hP.rt z), he w hP]
    exact KernelPrice.Basic.rt hP w z
  · intro P hP w _ r hr
    rw [he _ (hP.scale r), he w hP]
    exact KernelPrice.Basic.scale hP w hr

private theorem transfer {G : QGroup} {h : Price G} (k : KernelPrice G) {a : ℕ}
    (he : ∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k.cost w P)
    (pb : PacketBound a h) : PacketBound a k.cost := by
  obtain ⟨C,hC,hb⟩ := pb
  refine ⟨C, hC, ?_⟩
  intro p t ht
  rw [← he _ (p.lsc_profile G)]
  exact hb p ht

private theorem copy_masked {W : Coh} [W.Strict] {G : QGroup} (L : Weaver W G) [L.Masked] (z)
    : Weaver.Masked { L with second := z } where
  clear_mask := L.clear_mask
  mask_anti := L.mask_anti
  len_mask := L.len_mask
  pressure d w _ _ _ _ c _ hp _ hx _ hm _ _ hd _ hc :=
    L.pressure d w ⟨c.color, c.width⟩ hp hx hm hd hc

public theorem stage
    [EvalTheory] [Sheet.UPTheory] [C08.PhasePriceTheory] [PhaseRF.CollisionThm]
    (arithmetic : OAI.NumberTheory.RankCircuits.Arithmetic) (energy : Statement.{1})
    [Coh.Pan.Theory] [Coh.NSatTheory] [SoftHard.Service.{0}] [TensorPressureTheory]
    [C10.Room.Service]
    : Spine := by
  constructor
  intro E a hord W _ _ _ _ _ _ P G hG R htrace hready
  obtain ⟨F, h⟩ := hready
  have tapes := h.toPrefull.hasTapes
  have law := Rotation.rotor_law h.rotation_haar
  -- Form the ramp law once for this rotation. It rules out excess rank
  -- and controls the cost of constructing independent points.
  have hc := PhaseRF.CollisionThm.collision h
  have hs := scaling R.rotor.price h.toPrefull.h_eq_price
  let m : Model (W.evalBase P) G := ⟨R, _, _, hc, hs⟩
  have ramps := hord.ramps m hG.neg_one_mem htrace arithmetic.rh
  refine ⟨arithmetic.upper E a m hG.neg_one_mem htrace ramps, ?_⟩
  intro ha
  have bound := transfer R.rotor.price h.toPrefull.h_eq_price (energy ramps hG htrace hc hs)
  -- Build the tapes and masks first. The volume then supplies the second kernels.
  obtain ⟨L₀, base, hn, hr, _⟩ := Masks.masks R.rotor
  obtain ⟨z, S, link, basic⟩ := Weaver.Formula.exists_sky_link hG R.rotor ha bound L₀ base hn hr
  let L : Weaver W G := { L₀ with second := z }
  have masked : L.Masked := copy_masked L₀ z
  have laws := link.laws
  exact ⟨tapes, C10.Room.Service.exists_room hG R.rotor L S link⟩

end OAI.NumberTheory.BSD.RADCOM.C09
