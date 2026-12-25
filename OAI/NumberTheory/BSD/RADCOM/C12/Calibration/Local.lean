/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Convenience lemmas for finite measurable partition arguments. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open Set Topology

/-- Suppose `f` maps a measurable set `A` into a compact set `K`. A property
which is stable under disjoint union in `A`, and holds on the pieces of `A` that `f`
maps close enough to any given point of `K`, holds on `A`.

We cover `K` by finitely many of the given neighborhoods. Each new neighborhood `V`
splits a piece into the part over `V` and the rest. -/
lemma of_local_preimage {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    {K : Set Y} {A : Set X} (hK : IsCompact K) (ha : MeasurableSet A) (hle : A ⊆ f ⁻¹' K)
    (P : Set X → Prop) (he : P ∅)
    (hu : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → s ⊆ A → t ⊆ A → Disjoint s t →
      P s → P t → P (s ∪ t))
    (hl : ∀ y ∈ K, ∃ U ∈ 𝓝 y, ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ f ⁻¹' U → P s) :
    P A := by
  obtain ⟨_, _, le, h⟩ : ∃ B, MeasurableSet B ∧ K ⊆ B ∧
      ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ f ⁻¹' B → P s := by
    refine hK.induction_on ⟨_, .empty, Subset.rfl, ?_⟩ ?_ ?_ ?_
    · exact fun s _ _ h => by simpa only [subset_empty_iff.mp h] using he
    · exact fun _ _ h ⟨B, hb, le, g⟩ => ⟨_, hb, h.trans le, g⟩
    · rintro _ _ ⟨B, hb, b, g⟩ ⟨C, hc, c, h⟩
      refine ⟨_, hb.union hc, union_subset_union b c, ?_⟩
      intro s hs sa sub
      have hsB := hs.inter (hf hb)
      have hsC := hs.diff (hf hb)
      have inA : s ∩ f ⁻¹' B ⊆ A := inter_subset_left.trans sa
      have outA : s \ f ⁻¹' B ⊆ A := sdiff_subset.trans sa
      rw [← inter_union_sdiff s (f ⁻¹' B)]
      exact hu hsB hsC inA outA disjoint_inf_sdiff
        (g hsB inA inter_subset_right)
        (h hsC outA fun _ hx => (sub hx.1).resolve_left hx.2)
    · intro y hy
      obtain ⟨U, u, g⟩ := hl y hy
      obtain ⟨V, v, o, hy⟩ := mem_nhds_iff.mp u
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (o.mem_nhds hy), V, o.measurableSet,
        Subset.rfl, fun _ hs sa h => g hs sa (h.trans (preimage_mono v))⟩
  exact h ha Subset.rfl (hle.trans (preimage_mono le))

/-- A property of measurable sets that is stable under disjoint
union, and holds on all small enough sets, holds on any
relatively compact measurable set. -/
lemma of_local_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {K A : Set X}
    (hK : IsCompact K) (ha : MeasurableSet A) (hle : A ⊆ K)
    (P : Set X → Prop) (he : P ∅)
    (hu : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → Disjoint s t →
      P s → P t → P (s ∪ t))
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ U → P s) :
    P A :=
  of_local_preimage measurable_id hK ha hle P he (fun _ _ hs ht _ _ => hu hs ht) hl

end OAI.NumberTheory.BSD.RADCOM.C12
