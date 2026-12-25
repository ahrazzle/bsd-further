/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Presentation

/-!
Box product ample twists: high extension, presentations,
separation of variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

section Box

variable [Fintype I] (x : I → (X ⟶ M))

/-- Exterior product of twice theta in the given coordinate system. -/
def boxL : Line X := ∑ i, (2 • theta).pull (x i)

lemma pull_boxL (f : Y ⟶ X) :
    (boxL x).pull f = boxL (fun i => f ≫ x i) := by
  rw [boxL, boxL, line_pull_sum]
  simp_rw [← Line.pull_comp]

lemma boxL_eq :
    boxL x = 2 • ∑ i, theta.pull (x i) := by
  simp only [boxL, Line.pull_nsmul, Finset.smul_sum]

/-- Exterior products of sections, in the `n`th box twist. -/
def boxGen (n : ℕ) (s : I → (n • (2 • theta)).sects) : X.Fn := ∏ i, (x i).comap (s i).val

lemma boxGen_mem (n : ℕ) (s : I → (n • (2 • theta)).sects) :
    boxGen x n s ∈ (n • boxL x).sects := by
  rw [boxGen, boxL, Finset.smul_sum]
  apply Line.prod_mem
  intro i _
  rw [← Line.pull_nsmul]
  exact Line.comap_mem _ _ (s i).property

end Box

instance : IsIso (axes (axis (I := I))) := inferInstanceAs (IsIso (𝟙 _))

end OAI.NumberTheory.BSD.RADCOM.C11EC
