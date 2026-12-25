/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.BoxSpec
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Iterate
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.CellProof
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.GridProof
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Waste
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Compile

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

variable {c : Scale}

/-- Plug together one stage of advancement -/
theorem advance
    (large : radixFee (radixD c.M) ≤ c.r0) (π : c.Partition)
    (s : Stage c) (box : Box s.layout s.focus)
    : Advance π s := by
  intro r
  obtain ⟨m⟩ := mid s r large
  let g := Splice.spliced π (Substitute.cell m box)
  refine ⟨Compile.rep g, g.part s.Waste, g.saving, fun x => ?_⟩
  rw [Compile.rep_eval]
  exact g.near x

public theorem speed (large : radixFee (radixD c.M) ≤ c.r0) (boxed : Boxed c) : c.Speed := by
  obtain ⟨layout, boxes⟩ := boxed
  apply iterate layout
  rintro π s rfl
  obtain ⟨box⟩ := boxes s.focus
  exact advance large π s box

open Filter

public theorem large (k : ℕ) : Scale.Large k (fun c => radixFee (radixD c.M) ≤ c.r0) := by
  refine Eventually.of_forall fun M =>
    (eventually_ge_atTop (radixFee (radixD M))).mono fun R0 h =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  rintro c _ rfl rfl _ _
  rw [c.r0_eq]
  exact h.trans Nat.lt_two_pow_self.le

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
