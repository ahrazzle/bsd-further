/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Cube.Base
public import OAI.NumberTheory.HeckeWeil.T.Coffer.Discount
import OAI.NumberTheory.HeckeWeil.T.Cube.Proof
import OAI.NumberTheory.HeckeWeil.T.Coffer.Short
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice Cube.FlatGrid

variable {E : Type}

section
variable [Nonempty E]

theorem fence_flat {K} [Field K] [NumberField K] [Ports K] (H : Price K E)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → E), IsEmpty (Discount (H.pull f))) :
    IsEmpty (Discount H) := by
  classical
  constructor
  intro d
  let D := insert d.tile d.tests
  let S := insert (Classical.arbitrary E) (⋃ x ∈ D, x.supp)
  have : Finite S := ((D.finite_toSet.biUnion fun x _ => x.finite_supp).insert _).to_subtype
  have : Nonempty S := ⟨⟨_, Set.mem_insert ..⟩⟩
  let f : S → E := Subtype.val
  let g := Function.invFun f
  have eq x (hx : x ∈ D) : Obj.map f (Obj.map g x) = x := by
    rw [Obj.map_map, Obj.map_congr (f := f ∘ g) (g := id) (fun y hy => Function.invFun_eq
      (show y ∈ Set.range f from ⟨⟨_, Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx, hy⟩)⟩, rfl⟩)), Obj.map_id]
  have live := eq d.tile (Finset.mem_insert_self ..)
  refine (h f).false ⟨Obj.map g d.tile, fun e => d.live ?_, d.tests.image (Obj.map g),
    d.slope, d.nonneg, ?_⟩
  · rwa [e, map_zero, eq_comm] at live
  intro T I u P scale err nn sl low
  rw [Price.pull_apply, live, Obj.map_map]
  apply d.bond _ _ _ _ nn sl
  intro i x hx
  have test := low i _ (Finset.mem_image_of_mem _ hx)
  rwa [Price.pull_apply, eq x (Finset.mem_insert_of_mem hx), Obj.map_map] at test

end

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

public theorem exists_fence [Laws] (K : Type) [Field K] [NumberField K]
    (seed : ∃ h : Price ℚ E, h.d = dist) :
    ∃ H : Price K E, H.d = dist ∧ Homog H ∧ ∀ [Ports K], IsEmpty (Discount H) := by
  obtain ⟨u, hu⟩ := seed
  obtain ⟨q, g⟩ := extend_field (Rat.castHom K) u
  let := Cube.Geodesic.geometry (Classical.arbitrary (K →+* ℂ))
  obtain ⟨H, h⟩ := base ⟨q, (extended_d _ u q g).trans hu⟩
  exact ⟨H, h.dist, h.homog, by intro; exact fence_flat H (fence_square H h.dist (square h))⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
