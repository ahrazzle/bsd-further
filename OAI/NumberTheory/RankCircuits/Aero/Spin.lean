/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Flex

/-! # Chip cost: spinning to infinite temperature then infinite steepness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (r : d.Rep S)

def spin : Ultrafilter (ℕ × d.State S) :=
  (Ultrafilter.of atTop).bind fun n => r.u.map (Prod.mk n)

lemma eventually_spin {P : ℕ × d.State S → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ i in r.f, P (n,i)) :
    ∀ᶠ x in d.spin r, P x :=
  eventually_bind.mpr (h.filter_mono (Ultrafilter.of_le _))

lemma tendsto_snd_spin : Tendsto Prod.snd (d.spin r).toFilter r.f :=
  fun _ h => d.eventually_spin r (.of_forall fun _ => h)
