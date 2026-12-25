/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite interpolation in a ring of functions -/

public section

namespace OAI.NumberTheory.RankCircuits.Spectrum

/-- Elementary finite interpolation: `f` lies in a ring of functions containing the constants
as soon as unit differences in that ring separate the values of `f`. -/
lemma interpolate {R α : Type*} [CommRing R] [Finite α] (B : Subring (α → R))
    (hc : ∀ r, (fun _ => r) ∈ B) (f : α → R)
    (sep : ∀ i j, f i ≠ f j → ∃ g ∈ B, IsUnit (g i - g j)) :
    f ∈ B := by
  classical
  let := Fintype.ofFinite α
  have localize (i : α) : ∃ g ∈ B, g i = 1 ∧ ∀ j, f i ≠ f j → g j = 0 := by
    have pair (j : α) : ∃ g ∈ B, g i = 1 ∧ (f i ≠ f j → g j = 0) := by
      by_cases h : f i = f j
      · exact ⟨1,B.one_mem,rfl,fun e => False.elim (e h)⟩
      obtain ⟨g,hg,u⟩ := sep i j h
      obtain ⟨r,e⟩ := isUnit_iff_exists_inv.mp u
      exact ⟨_,B.mul_mem (B.sub_mem hg (hc (g j))) (hc r), e,fun _ => by simp⟩
    choose g hg hi hj using pair
    refine ⟨∏ j, g j, B.prod_mem fun _ _ => hg _, by simp [hi], ?_⟩
    intro j h
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hj j h)
  have aux (s : Finset α) : ∃ z ∈ B, ∀ i ∈ s, z i = f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,B.zero_mem,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,h⟩ := ih
      obtain ⟨g,hg,hi,e⟩ := localize i
      refine ⟨_,B.add_mem hz (B.mul_mem hg (B.sub_mem (hc (f i)) hz)),?_⟩
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Finset.mem_insert]
      rintro j (rfl|hj)
      · simp [hi]
      rw [h j hj]
      by_cases h : f i = f j
      · simp [h]
      · simp [e j h]
  obtain ⟨z,hz,h⟩ := aux Finset.univ
  rwa [← show z = f from funext fun _ => h _ (Finset.mem_univ _)]

/-- Over a field every nonzero difference is a unit, so separation alone suffices. -/
lemma mem_of_sep {K α : Type*} [Field K] [Finite α] (M : Subalgebra K (α → K))
    (f : α → K) (sep : ∀ a b, f a ≠ f b → ∃ g ∈ M, g a ≠ g b) : f ∈ M :=
  interpolate M.toSubring M.algebraMap_mem f fun a b h =>
    (sep a b h).imp fun _ hg => ⟨hg.1, (sub_ne_zero.mpr hg.2).isUnit⟩

end OAI.NumberTheory.RankCircuits.Spectrum
