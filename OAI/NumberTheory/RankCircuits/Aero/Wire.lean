/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Raw
public import OAI.NumberTheory.RankCircuits.Aero.Copy

/-! # Wire routing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


namespace Inner
scoped instance decSite : DecidableEq S.Site := fun _ _ => Classical.propDecidable _
variable (d : Inner K L)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def air (p : d.Rep S) (a : S.Apt E) :
    Air (d.State S) (FloorSpace E) L S.Site where
  u := p.u
  site _ := a.site
  av := d.w
  width i := i.price.width
  price := d.price
  metric x y := p.good.step (.apt a x y)

lemma limit_width [MeasurableSpace E] [BorelSpace E] (p : d.Rep S)
    (a : S.Apt E) {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    Tendsto (fun i => i.price.width (s.image a.site)) p.f (𝓝 (gwidth s)) :=
  (d.air p a).width_limit s hs

end

variable [Finite α] [Nonempty α]

lemma raw_copy (i : d.State S) {x : Config S K α} {I : Type} (a : I → S.Site)
    {s r : Finset I} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ j ∈ s, x.Holds (a j) f) :
    d.raw i (x + ∑ j ∈ r, record (a j) f) ≤ d.raw i x +
      coin ((i.price.width (r.image a) - i.price.width (s.image a)) * rangeLog f) := by
  have := d.algClosed
  have hh : Hand (d.raw i x) (∑ k ∈ s.image a, stamp _ k f) := by
    refine hand_sum fun k hk => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact d.raw_hand i (h j hj)
  simp only [map_add,map_sum,raw_record]
  refine hh.pay (le_trans ?_ (stamps_copy (d.price i) (hs.image a)
    (Finset.image_subset_image hr) f))
  exact (stock_sum (fun _ _ => stock_stamp ..)).gather (fun _ hj =>
    Finset.single_le_sum (f:=fun k => stamp (d.market i) k f) (fun _ _ => (stock_stamp ..).pos) (Finset.mem_image_of_mem a hj))
