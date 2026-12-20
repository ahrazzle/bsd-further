/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Coefficient subrings
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

variable {S : Type} [SetLike S ℍ] {s : S}
variable {A B : QMat ι κ}

@[simp] theorem entriesIn_scalar {q : ℍ} : (scalar q).EntriesIn s ↔ q ∈ s :=
  ⟨fun h => h () (), fun h _ _ => h⟩

theorem EntriesIn.adj [StarMemClass S ℍ] (hA : A.EntriesIn s) :
    A.adj.EntriesIn s :=
  fun i j => star_mem (hA j i)

section Subring

variable [SubringClass S ℍ]

@[simp] theorem entriesIn_zero (s : S) : (0 : QMat ι κ).EntriesIn s :=
  fun _ _ => zero_mem s

theorem EntriesIn.add (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A+B).EntriesIn s := by
  intro i j
  rw [add_apply]; exact add_mem (hA i j) (hB i j)

theorem EntriesIn.neg (hA : A.EntriesIn s) : (-A).EntriesIn s := by
  intro i j
  rw [neg_apply]; exact neg_mem (hA i j)

theorem EntriesIn.sub (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A-B).EntriesIn s := by
  intro i j
  rw [sub_apply]; exact sub_mem (hA i j) (hB i j)

theorem EntriesIn.smul (hA : A.EntriesIn s) {r : ℝ} (hr : (r : ℍ) ∈ s) :
    (r • A).EntriesIn s := by
  intro i j
  rw [smul_apply, ← Quaternion.coe_mul_eq_smul]
  exact mul_mem hr (hA i j)

theorem EntriesIn.mul {B : QMat κ γ} (hA : A.EntriesIn s) (hB : B.EntriesIn s) :
    (A * B).EntriesIn s := by
  obtain ⟨t, ht⟩ := A.exists_cols
  intro i j
  rw [mul_apply_of_cols ht]
  exact sum_mem (fun k _ => mul_mem (hA i k) (hB k j))

private theorem entriesIn_ite {P : ι → κ → Prop} [∀ i j, Decidable (P i j)] {q : ℍ}
    (hA : ∀ i j, A i j = if P i j then q else 0) (hq : q ∈ s) : A.EntriesIn s := by
  intro i j
  rw [hA]
  split
  · exact hq
  · exact zero_mem s

@[simp] theorem entriesIn_select (s : S) [Finite ι] (f : ι → κ) :
    (select f).EntriesIn s := by
  classical
  exact entriesIn_ite (select_apply f) (one_mem s)

@[simp] theorem entriesIn_pick (s : S) (t : Finset ι) :
    (pick t).EntriesIn s :=
  entriesIn_select s _

@[simp] theorem entriesIn_one (s : S) [Finite ι] :
    (1 : QMat ι ι).EntriesIn s :=
  entriesIn_select s _

@[simp] theorem entriesIn_diagId (s : S) (t : Finset ι) :
    (diagId t).EntriesIn s := by
  classical
  exact entriesIn_ite (diagId_apply t) (one_mem s)

@[simp] theorem entriesIn_single {i : ι} {j : κ} {q : ℍ} :
    (single i j q).EntriesIn s ↔ q ∈ s := by
  classical
  constructor
  · intro h; simpa [single_apply] using h i j
  · exact entriesIn_ite (single_apply i j q)

@[simp] theorem entriesIn_unitRow (s : S) (i : ι) : (unitRow i).EntriesIn s :=
  entriesIn_single.mpr (one_mem s)

@[simp] theorem entriesIn_unitCol (s : S) (i : ι) : (unitCol i).EntriesIn s :=
  entriesIn_single.mpr (one_mem s)

end Subring

section Subfield

variable [SubfieldClass S ℍ]

theorem EntriesIn.rat_smul (hA : A.EntriesIn s) (r : ℚ) :
    (r • A).EntriesIn s := by
  intro i j
  rw [rat_smul_apply, Rat.smul_def]
  exact mul_mem (SubfieldClass.ratCast_mem s r) (hA i j)

variable [StarMemClass S ℍ]

end Subfield

end OAI.NumberTheory.BSD.RADCOM.QMat
