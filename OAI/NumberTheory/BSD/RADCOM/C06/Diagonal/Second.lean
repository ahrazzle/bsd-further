/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Naturality

/-!
# Diagonal transfer preserving images of translated systems
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Sheet

private theorem ink_transfer
    [UPTheory] [WallFreezeTheory]
    {T : Tower} [T.BasicLaws]
    {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Linear KB]
    {g : Chart} {W : ℕ → WallRep C ℤ} {B : Batch g g.r W} {m : ℕ → MarkMap T C} (I : B.Ink m)
    (U : Ultrafilter ℕ) [FreeUl U]
    : Transfer U g.l g.r W m (I.transfer U) where
  acts := I.acts_transfer U
  preserves := by
    intro D _ _ _ F _ _ G _ lift b hb c _ N std f hom kept A H u ha h hu
    obtain ⟨L⟩ := Batch.build g.minScope hb std
    let P : Comparison U D L B := {
      l := .id U D
      r := { F := F, G := G, lift := lift }
      sub := Finset.Subset.refl _
      z := 0
      valid := WallDom.valid_zero ..
      f := f
      hom := fun i => by rw [WallRep.shift_zero]; exact hom i
    }
    have k : P.Keeps m := by
      intro i A H u ha h hu
      rw [show P.z = 0 from rfl, zero_add]
      exact kept i ha h hu
    have e := P.transfer_im I k ha h hu
    rw [show P.z = 0 from rfl, zero_add, Comparison.thinMap, Comparison.thinMap,
        ← UP.cut_im (P.fits ha), ← UP.cut_im (P.fits (ha.add h))]
      at e
    exact e

/-- Final diagonal transfer to the rank ultrapower, preserving images of
translated systems. -/
public theorem exists_transfer [UPTheory] [WallFreezeTheory]
    {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Linear KB]
    (U : Ultrafilter ℕ) [FreeUl U] {l r : Finset ℕ}
    {W : ℕ → WallRep C ℤ} {m : ℕ → MarkMap T C}
    (pair : Pairable l r) (std : ∀ i, (W i).IsRat (l ∪ r) (scale l i))
    (acts : ∀ i, Acts (l ∪ r) l (W i) (m i)) : ∃ n, Transfer U l r W m n := by
  obtain ⟨g, rfl, rfl, _⟩ := pair.chart (Finset.Subset.refl r) pair.disj
  obtain ⟨B⟩ := Batch.build_std g.minScope std
  obtain ⟨I⟩ := B.ink acts
  exact ⟨_, ink_transfer I U⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
