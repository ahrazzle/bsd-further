/- Modified by the bsd-further project. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Expand

/-!
# Deriving the line stabilizer law from windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02
open OAI.NumberTheory.HeckeWeil.G SlotsLA

namespace SlotsLA

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma only_eq_single (I : Slots) [DecidableEq I] (i : I)
    {T : Type*} [Zero T] (x : T) : I.only i x 0 = Pi.single i x := by
  funext j
  simp [Slots.only, Pi.single_apply]

lemma mem_rect_only (I : Slots) [DecidableEq I] (i : I) (B : Submodule ℚ V) (x : I → V) :
    x ∈ rect I (I.only i B ⊥) ↔ ∃ v ∈ B, Pi.single i v = x := by
  rw [mem_rect]
  constructor
  · intro h
    refine ⟨x i, by simpa [Slots.only] using h i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp
    rw [Pi.single_eq_of_ne hj]
    exact Eq.symm (by simpa [Slots.only, hj] using h j)
  · rintro ⟨v, hv, rfl⟩ j
    by_cases hj : j = i
    · subst j; simpa [Slots.only] using hv
    rw [Pi.single_eq_of_ne hj]
    exact Submodule.zero_mem _

lemma rect_map_only (I : Slots) (B : Submodule ℚ V)
    (g : I.GLQ) (i j : I) (hg : I.Single g i j) :
    (rect I (I.only i B ⊥)).map (expand V g.toLinearMap) = rect I (I.only j B ⊥) := by
  classical
  obtain ⟨c, hc⟩ := hg
  rw [only_eq_single, only_eq_single] at hc
  have cn : c ≠ 0 := by
    rintro rfl
    rw [Pi.single_zero, map_eq_zero_iff _ g.injective] at hc
    simpa using congrFun hc i
  have h (v : V) :
      expand V g.toLinearMap (Pi.single i v) = Pi.single j (c • v) := by
    funext k
    rw [expand_single, LinearEquiv.coe_coe, hc]
    by_cases hk : k = j
    · subst k; simp
    rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, zero_smul]
  ext x
  rw [Submodule.mem_map, mem_rect_only]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (mem_rect_only ..).mp hy
    exact ⟨_, B.smul_mem c hv, (h v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, (mem_rect_only ..).mpr ⟨_, B.smul_mem c⁻¹ hv, rfl⟩, ?_⟩
    rw [h, smul_smul, mul_inv_cancel₀ cn, one_smul]

end SlotsLA

namespace Cell

variable
  {X : Type*} {Pt : Slots → Type*} [∀ I, Lattice (Pt I)]
  {c : Cell Pt} {pack : ∀ I : Slots, (I → X) → Pt I}

theorem Win.mix_only
    {x u : X} (w : c.Win (basedEnd pack u) (basedEnd pack x))
    (b : c.Based pack)
    (I : Slots) (g : I.GLQ) (i j : I) (hg : I.Single g i j)
    : c.mix I g (pack I (I.only i x u)) = pack I (I.only j x u) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := w
  have h (k) : d.rel (pack I (I.only k x u)) (rect I (I.only k ⊤ ⊥)) := by
    refine d.rel_pack b I fun l => ?_
    simp only [Slots.only]
    split
    · exact d.ceiling
    · exact d.bottom
  have t := d.mix I g (h i)
  rw [rect_map_only _ _ _ i j hg] at t
  exact d.uniq t (h j)

end Cell
end OAI.NumberTheory.BSD.RADCOM.C02

namespace OAI.NumberTheory.HeckeWeil.G.Web

open OAI.NumberTheory.BSD.RADCOM.C02

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [BlockData W]

theorem Windows.mix_only
    (w : W.Windows) (b : W.BaseData)
    (I : Slots)
    {A : F}
    (g : I.GLQ) (i j : I) (hg : I.Single g i j)
    (x u : W A) (h : u ≤ x)
    : mix I g (stack I (I.only i x u)) = stack I (I.only j x u) :=
  Cell.Win.mix_only (pack := W.pack A) (w u x h) (b.based A) I g i j hg

end OAI.NumberTheory.HeckeWeil.G.Web
