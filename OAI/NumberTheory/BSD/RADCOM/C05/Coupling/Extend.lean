/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iteration
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Agree
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PaddedMap
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Unfubini

/-!
# The property of being able to extend

Agreement on valid arguments suffices. May pass to a rank ultrapower.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

variable [UPTheory]

/-- Existence of the desired extension in a rank ultrapower. -/
@[expose] def CanExtend
    (T : Tower)
    {C : Sheet} [C.Length] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear KB]
    (Y : TensorWalls C) (z p : Finset ℕ)
    : Prop :=
  ∃ U : Ultrafilter ℕ, FreeUl U ∧ ∃ W : Padded T (UPow U C), W.IsExtension z p (Y.map (UP.diag U C))

variable {T : Tower}
variable {C : Sheet} [C.Length] [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear KB]
variable {Y Y' : TensorWalls C} {z p : Finset ℕ}

theorem CanExtend.agree (h : CanExtend T Y z p) (h' : Y.Agree p WallDom.rat Y')
    : CanExtend T Y' z p := by
  obtain ⟨U, hU, W, h⟩ := h
  exact ⟨U, hU, W, h.agree_right (h'.map _)⟩

theorem CanExtend.of_up {V : Ultrafilter ℕ} (h : CanExtend T (Y.map (UP.diag V C)) z p)
    : CanExtend T Y z p := by
  obtain ⟨U, _, W, h⟩ := h
  let e (i j : ℕ) := Encodable.encode (i, j)
  have he : fubiniOn.Inj e := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases Encodable.encode_injective h
    rfl
  have : Fact (fubiniOn.Inj e) := ⟨he⟩
  let l := fubiniOn U (fun _ => V) e
  let F := UP.unfubini U (fun _ => V) e (fun _ => C)
  refine ⟨l, fubiniOn.free he, W.map F, ?_⟩
  have diag : ((Y.map (UP.diag V C)).map (UP.diag U _)).map F = Y.map (UP.diag l C) := by
    rw [TensorWalls.map_map, TensorWalls.map_map]
    exact Y.map_congr (fun X => UP.unfubini_ob (UP.Fits.const _ X))
      (fun f => UP.unfubini_arr (UP.FitsArr.const _ f))
  rw [← diag]
  exact h.map F F.ob_bijective.injective

end OAI.NumberTheory.BSD.RADCOM.C05
