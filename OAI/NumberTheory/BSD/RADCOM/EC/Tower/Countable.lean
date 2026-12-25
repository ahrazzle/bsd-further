/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Countable
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width

/-! Countability of some graded matrix sets. -/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

instance : Countable qRatH := by
  let f (v : ℚ × ℚ × ℚ × ℚ) : ℍ := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  have h : (qRatH : Set ℍ) ⊆ Set.range f := by
    intro x hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_qRatH.mp hx
    exact ⟨(a, b, c, d), by ext <;> assumption⟩
  exact ((Set.countable_range f).mono h).to_subtype

instance : Countable qRatI :=
  (Set.countable_coe_iff.mp (show Countable qRatH from inferInstance)
    |>.mono qRatI_le_qRatH).to_subtype

instance (a : Color) : Countable a.coeff := by
  cases a
  · exact inferInstanceAs (Countable qRat)
  · exact inferInstanceAs (Countable qRatI)

instance (g : Prop) (a : Color) : Countable (Color.intCoeff g a) :=
  (Set.countable_coe_iff.mp (show Countable a.coeff from inferInstance)
    |>.mono (Color.intCoeff_subset a)).to_subtype

variable {ι κ C S : Type} [Countable ι] [Countable κ] [SetLike S ℍ]

namespace QMat

instance (K : S) [Countable K] : Countable {A : QMat ι κ // A.EntriesIn K} :=
  (countable_entriesIn K).to_subtype

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C) (d : κ → C)
    : Countable {A : QMat ι κ // A.Graded K c d} :=
  countable_of_entries (fun i _ => K (c i)) (fun _ h => h.mem)

end QMat

namespace HMat

instance (K : S) [Countable K] : Countable {A : HMat ι // A.EntriesIn K} :=
  (countable_entriesIn K).to_subtype

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C)
    : Countable {A : HMat ι // A.Graded K c} := by
  have h : {A : QMat ι ι | A.Graded K c c}.Countable :=
    Set.countable_coe_iff.mp
      (show Countable {A : QMat ι ι // A.Graded K c c} from inferInstance)
  exact (h.preimage mat_injective).to_subtype

lemma countable_allowed : {A : HMat ℕ | A.Allowed}.Countable :=
  Set.countable_coe_iff.mp (inferInstanceAs (Countable {A // Allowed A}))

lemma countable_width (s : Finset ℕ) : {A | Width A s}.Countable :=
  countable_allowed.mono fun _ h => h.allowed

instance (s : Finset ℕ) : Countable {A // Width A s} := (countable_width s).to_subtype

end HMat
end OAI.NumberTheory.BSD.RADCOM
