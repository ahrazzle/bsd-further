/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Endpoint penalties on calls

This API allows a possibly nonclosed regularity domain: assume the degree
extends to a closed system. Still the penalty limit computes interval calls.

`addCuts` is charging by cut indicators, `penalizeSeg` the particular
two-endpoint penalty, both unnormalized.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

namespace Deg

variable {L : Type*} [Min L] [Len L] (d : Deg L ℝ)

def addCuts {ι : Type*} [Fintype ι] (F : ι → L) (a : ι → ℝ) : Deg L ℝ :=
  d.plus fun Y ↦ ∑ i, a i * len (Y ⊓ F i)

def penalizeSeg (A B : L) (r : ℝ) : Deg L ℝ :=
  (d.addCuts (fun i : Bool ↦ if i then B else A) (fun _ ↦ r)).shift (-r)

lemma addCuts_deg {ι : Type*} [Fintype ι] (F : ι → L) (a : ι → ℝ) (Y) :
    (d.addCuts F a).deg Y = d.deg Y + ∑ i, a i * len (Y ⊓ F i) := rfl

end Deg

lemma Deg.penalizeSeg_deg {L : Type*} [ValLat L] (d : Deg L ℝ) (A B : L) (r : ℝ) (Y : L) :
    (d.penalizeSeg A B r).deg Y =
      d.deg Y + r * len A - r * (gap A Y + gap Y B) := by
  simp [penalizeSeg, shift, addCuts, plus, gap, inf_comm Y A]
  ring

end OAI.NumberTheory.BSD.RADCOM
