/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# CAT comparison in pointed ultralimits

The CAT comparison argument adapts MetricProduct's (see modification
notice and credits in Basic).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology unitInterval

namespace UL

variable
  {ι : Type*} {U : Ultrafilter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
  {o : ∀ i, X i} {x y : ∀ i, X i}

variable [∀ i, Space (X i)] {a b : UL U o}

lemma Near.chord (hx : Near U x o) (hy : Near U y o) (t : ι → I) :
    Near U (fun i => chord (x i) (y i) (t i)) o := by
  refine Near.trans ?_ hx
  obtain ⟨C, hC⟩ := hx.trans hy.symm
  exact ⟨C, hC.mono fun i h => (dist_chord_left _ _ (t i)).le.trans
    ((mul_le_of_le_one_left dist_nonneg (t i).2.2).trans h)⟩

instance : Space (UL U o) where
  segment a b t := by
    obtain ⟨x, hx⟩ := a.exists_lim
    obtain ⟨y, hy⟩ := b.exists_lim
    obtain ⟨c, hc⟩ := (hx.bounded.chord hy.bounded (fun _ => t)).lim
    refine ⟨c, fun d => ?_⟩
    have hd := d.lim_rep
    exact le_of_tendsto_of_tendsto' ((hd.dist hc).pow 2)
      ((((hd.dist hx).pow 2).const_mul _).add (((hd.dist hy).pow 2).const_mul _)
        |>.sub (((hx.dist hy).pow 2).const_mul _))
      (fun _ => cn ..)

lemma Lim.chord (hx : Lim x a) (hy : Lim y b)
    {s : ι → I} {t : I} (ht : Tendsto s U (𝓝 t)) :
    Lim (fun i => chord (x i) (y i) (s i)) (chord a b t) := by
  obtain ⟨c, hc⟩ := (hx.bounded.chord hy.bounded s).lim
  have h := (continuous_subtype_val.tendsto t).comp ht
  refine (eq_chord (a := a) (b := b) (t := t) (z := c) ?_ ?_) ▸ hc
  · exact le_of_tendsto_of_tendsto' (hc.dist hx) (h.mul (hx.dist hy))
      (fun _ => (dist_chord_left ..).le)
  · exact le_of_tendsto_of_tendsto' (hc.dist hy) ((h.const_sub 1).mul (hx.dist hy))
      (fun _ => (dist_chord_right ..).le)

end UL
end OAI.NumberTheory.Transcendence.Schanuel.CAT
