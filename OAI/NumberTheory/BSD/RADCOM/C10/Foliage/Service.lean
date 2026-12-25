/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.LimitAtom
import OAI.NumberTheory.BSD.RADCOM.C10.Calib.Proof
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Star
import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Code
import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Grow

namespace OAI.NumberTheory.BSD.RADCOM.C10
open C09 Weaver

public theorem Room.service : Room.Service where
  exists_room := by
    intro _ W _ _ G _ a R _ _ L _ S hS link
    let h : Hut W G a := { R, L, S, link, short := Cloth.shortening link }
    have := h.queryLaw
    have := h.rounded
    have : h.room.sky.Laws := hS
    exact ⟨h.room, rfl, {
      toQueryLaw := h.queryLaw
      toTrialLaw := h.trialLaw
      toSecants := Calib.secants h.room
      skyLaw := hS
      atomLaw := h.room.limit_atomLaw h.stable (fun _ _ _ _ _ _ _ => rfl)
      calib := Calib.calibration h.room
    }⟩

end OAI.NumberTheory.BSD.RADCOM.C10
