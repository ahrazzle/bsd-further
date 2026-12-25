/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.JM.Layer
public import OAI.NumberTheory.HeckeWeil.AR.Angle
public import OAI.NumberTheory.HeckeWeil.AR.Calibrate

/-!
# Capacity from AR
-/

public section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR

theorem supports_of_cost {X : Type*} [Flags X] [CutTheory X] {f : X → WithTop ℝ} (h : BTCost f)
    : Supports (fun x => f (ind x)) (hn f) where
  submod x y := by simp only [ind_inf, ind_sup]; exact h.submod ..
  support x := h.toConeCost.support _
  equal t := h.cut_value t

end OAI.NumberTheory.HeckeWeil.JM
