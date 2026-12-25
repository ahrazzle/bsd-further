/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.Data.Finsupp.Encodable
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.QField

/-! # Countability of matrices with entries in a countable field -/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

instance : Countable qRat := (Set.countable_range (fun q : ℚ => (q : ℍ))).to_subtype

variable {ι κ : Type} [Countable ι] [Countable κ] {S : Type} [SetLike S ℍ]

/-- A matrix is determined by its finitely supported function of entries.
Only countably many values can occur. Adjoin zero for the default value
even when none of the sets of allowed entries contains it. -/
lemma QMat.countable_of_entries {P : QMat ι κ → Prop} (K : ι → κ → Set ℍ)
    [∀ i j, Countable (K i j)] (h : ∀ A, P A → ∀ i j, A i j ∈ K i j) :
    Countable {A // P A} := by
  let values : Set ℍ := insert 0 (⋃ i, ⋃ j, K i j)
  let : Zero values := ⟨⟨0, Set.mem_insert ..⟩⟩
  have : Countable values := by
    have hc := Set.countable_iUnion fun (i : ι) => Set.countable_iUnion fun (j : κ) =>
      Set.countable_coe_iff.mp (show Countable (K i j) from inferInstance)
    exact (hc.insert 0).to_subtype
  let encode (A : {A // P A}) : (ι × κ) →₀ values :=
    Finsupp.ofSupportFinite
      (fun ij => ⟨A.val ij.1 ij.2, Set.mem_insert_of_mem _
        (Set.mem_iUnion₂.mpr ⟨ij.1, ij.2, h _ A.property ..⟩)⟩)
      (by
        obtain ⟨rows, cols, hs⟩ := A.val.isFinite
        apply (rows.finite_toSet.prod cols.finite_toSet).subset
        exact fun _ hn => hs fun hz => hn (Subtype.ext hz))
  apply Function.Injective.countable (f := encode)
  intro A B he
  apply Subtype.ext
  exact QMat.ext fun i j => congrArg Subtype.val (DFunLike.congr_fun he (i, j))

theorem QMat.countable_entriesIn (s : S) [Countable s]
    : {A : QMat ι κ | A.EntriesIn s}.Countable :=
  Set.countable_coe_iff.mp (countable_of_entries (fun _ _ => s) (fun _ h => h))

theorem HMat.countable_entriesIn (s : S) [Countable s] : {A : HMat ι | A.EntriesIn s}.Countable :=
  (QMat.countable_entriesIn s).preimage mat_injective

end OAI.NumberTheory.BSD.RADCOM
