/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Grid.KArray

/-!
Three-axis notation. See Grid/KArray.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA

namespace NF

variable {k : NF} {I : Obj} {J : Obj} {L : Obj}

instance : One (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨★(1)⟩
instance : Mul (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x y => ★(x*y)⟩
instance : Inv (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x => ★(x⁻¹)⟩

variable (x y : I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) (a : I)

theorem stack_one : (1 : I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) a = 1 := by standardize; rfl
theorem stack_mul : (x*y) a = x a*y a := by standardize; rfl

end NF
end OAI.NumberTheory.RankCircuits.Square
