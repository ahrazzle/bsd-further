/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Basic

/-!
# Working with finite images

Elementary helpers for reasoning about families (of points, places,
automorphisms) that needn't be finite but only have finitely many distinct
restrictions to a given finite stage.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

variable {α β γ : Type*} {s : Set α} {f : α → β}

/--
Choose finitely many representatives, one per image, allowing us
to specify some preferred choices.
-/
theorem samples_extending (h : (f '' s).Finite) {p : Set α} (hp : p ⊆ s) (hinj : p.InjOn f)
    : ∃ t : Finset α,
      (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧ (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b)
        ∧ (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) ∧ (∀ ⦃a⦄, a ∈ p → a ∈ t) := by
  obtain ⟨u, hpu, hus, e, inj⟩ := hinj.exists_subset_injOn_subset_range_eq hp
  have hu : u.Finite := .of_finite_image (e ▸ h) inj
  refine ⟨hu.toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset]
  refine ⟨hus, fun a ha => ?_, fun _ ha _ hb => inj ha hb, hpu⟩
  obtain ⟨b, hb, eq⟩ := e.symm ▸ Set.mem_image_of_mem f ha
  exact ⟨b, hb, eq.symm⟩

theorem samples (h : (f '' s).Finite)
    : ∃ t : Finset α,
      (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧ (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b)
        ∧ (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) := by
  obtain ⟨t, mem, get, inj, _⟩ := samples_extending h (Set.empty_subset _) (by simp)
  exact ⟨t, mem, get, inj⟩

theorem samples_with (h : (f '' s).Finite) {a : α} (ha : a ∈ s)
    : ∃ t : Finset α,
      a ∈ t ∧ (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧ (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b)
        ∧ (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) := by
  obtain ⟨t, mem, get, inj, inc⟩ :=
    samples_extending h (Set.singleton_subset_iff.mpr ha) (Set.injOn_singleton _ _)
  exact ⟨t, inc rfl, mem, get, inj⟩

/-- Transfer finiteness of the image along a factorization. -/
lemma finite_via (h : (f '' s).Finite)
    {g : α → γ} (hg : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → f a = f b → g a = g b) :
    (g '' s).Finite := by
  obtain ⟨t, mem, get, _⟩ := samples h
  apply (t.finite_toSet.image g).subset
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, eq⟩ := get ha
  exact ⟨b, hb, (hg ha (mem hb) eq).symm⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
