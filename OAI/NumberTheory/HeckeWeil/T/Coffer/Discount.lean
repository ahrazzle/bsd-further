/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Stripe

import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [NumberField K] [Ports K] [Fintype X] [Fintype Y]

/-- One tile paying a discounted bill. -/
structure Discount (p : Price K S) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset (Obj K S)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} {I : Type 1} (f : S → T) (P : Policy K T I) (scale err : I → ℝ)
    : (∀ i, 0 ≤ scale i) → (∀ i, P.slope i = scale i * slope)
      → (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i)
      → Bond P (Obj.map f tile) (-1) (fun i => scale i * (p tile - 20) + 2 * err i)

variable [Laws] {p : Price K S} {L : Layout S X} {v : X → K}

/-- Use one label test for the whole summation cost at each place.
The second error allowance pays for the individual column test. -/
theorem discount_columns (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : Till K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 < r)
    (split : ∀ t, ∃ s : Finset S, s.Nonempty ∧ L.supp ⊆ s ∧
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (w : Y → X → K) (j : Y → ℤ),
      v = ∑ i, w i ∧
      ∀ i, ColumnBound hr t (w i) (u t + j i) Y ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width (Subtype.val : s → S) * bits Y - r * j i)) :
    Nonempty (Discount p) := by
  choose s hs hL Y fY ne w j eq h using split
  let bit t := (Raw.label K (Subtype.val : s t → S) (Y t)).obj
  let F t i := (Raw.of L (w t i)).obj
  let test t := insert (bit t) (Finset.univ.image (F t))
  refine ⟨⟨_, hn, Finset.univ.biUnion test, _, hr.le, ?_⟩⟩
  intro T I f P scale err nn sl low
  refine Bond.columns (J := Y) (L := L.map f) hr hv hu fun t =>
    ⟨s t, inferInstance, f ∘ Subtype.val, ?_, w t, j t, eq t, fun i => ⟨(h t i).1, fun k live => ?_⟩⟩
  · rw [Layout.supp_map]
    exact Set.image_subset_iff.mpr fun x hx => ⟨⟨x, hL t hx⟩, rfl⟩
  have bound x (hx : x ∈ test t) := low k x (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hx⟩)
  have := (hs t).to_subtype
  have width := bound (bit t) (Finset.mem_insert_self ..)
  unfold bit at width
  rw [← Raw.map_obj, Raw.map_label, TensorPrice.Price.label, TensorPrice.Price.label] at width
  change Obj.map f (F t i) ≠ 0 at live
  have lx : F t i ≠ 0 := fun e => live (by rw [e, map_zero])
  change P.price k (Obj.map f (F t i)) ≤ _
  apply (bound _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans
  rw [sl]
  linarith only [width, mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
