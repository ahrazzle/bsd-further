/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Compactness.Compact

/-! A few utilities for limit arguments in the swing. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Filter
open scoped Topology

variable {ι : Type*}

lemma extract {X : Type*} [TopologicalSpace X] {u : Ultrafilter ι} {s : Set X}
    {x : ι → X} (h : IsCompact s) (hx : ∀ᶠ i in (u : Filter ι), x i ∈ s) :
    ∃ a ∈ s, Tendsto x (u : Filter ι) (𝓝 a) :=
  h.ultrafilter_le_nhds (u.map x) (le_principal_iff.mpr hx)

lemma ultra {l : Filter ι} {p : ι → Prop} (h : ∃ᶠ i in l, p i) :
    ∃ u : Ultrafilter ι, (u : Filter ι) ≤ l ∧ ∀ᶠ i in (u : Filter ι), p i := by
  have hne := frequently_iff_neBot.mp h
  obtain ⟨hl, hp⟩ := le_inf_iff.mp (Ultrafilter.of_le (l ⊓ 𝓟 {i | p i}))
  exact ⟨_, hl, le_principal_iff.mp hp⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
