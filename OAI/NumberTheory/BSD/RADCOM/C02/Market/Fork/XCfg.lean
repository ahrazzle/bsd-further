/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Config.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

variable {S : Scene} {K α β γ : Type} [Field K]

namespace XCfg

variable {x y z : XCfg S K α} {B : Type*} {f : α → B} {p : S.Site}
variable {q : Script K} {u : α → q.A} {c s t : ℝ}

def base (x : XCfg S K α) : Config S K α := ⟨x.records,x.sensors,0⟩

@[simp]
theorem base_sensors : x.base.sensors = x.sensors := rfl
@[simp]
theorem base_zero : (0 : XCfg S K α).base = 0 := rfl
@[simp]
theorem base_add : (x + y).base = x.base + y.base := rfl
@[simp]
theorem base_pull (g : β → α) : (pull g x).base = Config.pull g x.base := rfl
@[simp]
theorem base_record : (record (K := K) p f).base = Config.record p f := rfl
@[simp]
theorem base_sensor (z : Sensor K α) : (sensor (S := S) z).base = Config.sensor z := rfl
@[simp]
theorem base_play : (play (S := S) q u c s).base = 0 := rfl

@[simp]
theorem base_holds : x.base.Holds p f ↔ x.Holds p f := .rfl

theorem Good.base (h : x.Good) : x.base.Good := ⟨h.1, fun z hz => False.elim (Multiset.notMem_zero z hz)⟩

theorem Valid.base (h : x.Valid) : x.base.Valid := ⟨h.sep,h.good.base⟩

theorem Mix.base (h : Mix t x y z) : Config.Mix t x.base y.base z.base := by
  induction h with
  | refl => exact .refl _
  | add _ _ i j => exact i.add j
  | record f h => exact .record f h
  | mask => exact .mask
  | play => exact .refl 0

end XCfg
end OAI.NumberTheory.RankCircuits
