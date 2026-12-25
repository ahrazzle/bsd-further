/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Scale
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import OAI.NumberTheory.BSD.RADCOM.HMat.ElimOrder

/-!
# Positive matrices: combining blocks, positive completion
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type} {s t : Finset ι} {A B : HMat ι}

theorem posDefOn_onSet_self : (A.onSet s).PosDefOn s ↔ A.PosDefOn s :=
  posDefOn_onSet _ _ (Set.Subset.refl _)

theorem PosDefOn.onSet_self (h : A.PosDefOn s) : (A.onSet s).PosDefOn s := posDefOn_onSet_self.mpr h

theorem PosDefOn.of_onSet_le (h : A.PosDefOn s) (hab : A.onSet s ≤ B.onSet s) : B.PosDefOn s :=
  posDefOn_onSet_self.mp (h.onSet_self.of_le hab)

theorem PosDefOn.of_onSet_eq (h : A.PosDefOn s) (hab : A.onSet s = B.onSet s) : B.PosDefOn s :=
  h.of_onSet_le hab.le

theorem PosDefOn.scale (h : A.PosDefOn s) (u : Set ι) {r : ℚ} (hr : r ≠ 0)
    : (A.scale u r).PosDefOn s := by
  classical
  intro x hx ne
  rw [quad_scale]
  apply h
  · intro i j hne
    apply hx (j := j)
    intro hz
    exact hne (by rw [QMat.rowsScale_apply, hz, smul_zero])
  · intro hz
    refine ne (QMat.ext fun i j => ?_)
    have hij : (x.rowsScale u r) i j = 0 := by simp [hz]
    rw [QMat.rowsScale_apply] at hij
    exact (smul_eq_zero.mp hij).resolve_left (by split <;> simp [hr])

variable [DecidableEq ι]

theorem diagId_union_le (s t : Finset ι) : diagId (s ∪ t) ≤ diagId s + diagId t := by
  rw [← Finset.union_sdiff_self_eq_union, diagId_union Finset.disjoint_sdiff]
  exact add_le_add le_rfl (diagId_mono Finset.sdiff_subset)

theorem PosDefOn.add_union (ha : A.PosDefOn s) (hb : B.PosDefOn t) (has : A.On s) (hbt : B.On t)
    : (A + B).PosDefOn (s ∪ t) := by
  obtain ⟨a, a0, ha⟩ := ha.exists_pos_lower has
  obtain ⟨b, b0, hb⟩ := hb.exists_pos_lower hbt
  have h0 := lt_min a0 b0
  apply ((posDefOn_diagId _).smul h0).of_le
  calc
    _ ≤ min a b • (diagId s + diagId t) := smul_le_smul_of_nonneg_left (diagId_union_le s t) h0.le
    _ ≤ _ := by
      rw [smul_add]
      exact add_le_add ((smul_le_smul_of_nonneg_right (min_le_left ..) (diagId_nonneg _)).trans ha)
        ((smul_le_smul_of_nonneg_right (min_le_right ..) (diagId_nonneg _)).trans hb)

theorem posDefOn_add_union_iff (ha : A.On s) (hb : B.On t) (hst : Disjoint s t)
    : (A + B).PosDefOn (s ∪ t) ↔ A.PosDefOn s ∧ B.PosDefOn t := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.add_union h.2 ha hb⟩
  · exact (h.mono Finset.subset_union_left).of_onSet_eq
      (by rw [onSet_add, hb.onSet_eq_zero hst.symm, add_zero])
  · exact (h.mono Finset.subset_union_right).of_onSet_eq
      (by rw [onSet_add, ha.onSet_eq_zero hst, zero_add])

theorem PosDefOn.extend_nonneg (h : A.PosDefOn s) (ha : A.On (s ∪ t))
    : ∃ r : ℚ, 0 < r ∧ 0 ≤ A + r • diagId t := by
  -- After eliminating s, only the axes in t can contribute a negative term.
  have hon := h.elimOn_on ha
  obtain ⟨r, hr, hle⟩ :=
    (posDefOn_diagId t).exists_le_rat_smul (on_diagId t) hon.neg
  exact ⟨r, hr, (neg_le_iff_add_nonneg'.mp hle).trans (add_le_add h.elimOn_le le_rfl)⟩

/-- Positive completion: enough extra identity on t makes the larger block positive definite. -/
theorem PosDefOn.extend (h : A.PosDefOn s) (t : Finset ι)
    : ∃ r : ℚ, 0 < r ∧ (A + r • diagId t).PosDefOn (s ∪ t) := by
  -- Reserve a positive multiple of the identity on the whole union before completion.
  have hp : (A.onSet (s ∪ t : Finset ι)).PosDefOn s :=
    (posDefOn_onSet _ _ (Finset.coe_subset.mpr Finset.subset_union_left)).mpr h
  obtain ⟨ε, hε, hsub⟩ := hp.exists_sub_rat_smul (diagId (s ∪ t))
  obtain ⟨r, hr, hle⟩ :=
    hsub.extend_nonneg (t := t) ((on_onSet_coe ..).sub ((on_diagId _).rat_smul ε))
  rw [sub_add_eq_add_sub, sub_nonneg] at hle
  have hon : (diagId t).On (s ∪ t) := (on_diagId _).mono Finset.subset_union_right
  refine ⟨r, hr, ?_⟩
  rw [← posDefOn_onSet_self, onSet_add, onSet_rat_smul, hon.onSet_eq]
  exact ((posDefOn_diagId _).rat_smul hε).of_le hle

theorem On.le_add_small (ha : A.On (s ∪ t)) (hz : A.onSet s = 0) {ε : ℚ} (he : 0 < ε)
    : ∃ r : ℚ, 0 < r ∧ A ≤ ε • diagId s + r • diagId t := by
  have h : (ε • diagId s - A).PosDefOn s :=
    ((posDefOn_diagId s).rat_smul he).of_onSet_eq (by rw [onSet_sub, hz, sub_zero])
  obtain ⟨r, hr, h⟩ :=
    h.extend_nonneg ((((on_diagId _).mono Finset.subset_union_left).rat_smul ε).sub ha)
  exact ⟨r, hr, sub_nonneg.mp (by simpa only [sub_add_eq_add_sub] using h)⟩

theorem On.le_add_smul_sq
    (ha : A.On (s ∪ t)) (hst : Disjoint s t) (hs : A.onSet s = 0) (ht : A.onSet t = 0)
    {ε : ℚ} (he : 0 < ε)
    : ∃ r : ℚ, 0 < r ∧ ∀ n : ℚ, n • A ≤ r • diagId s + n ^ 2 • ε • diagId t := by
  obtain ⟨r, hr, hb⟩ := On.le_add_small (t := s) (by rwa [Finset.union_comm]) ht he
  refine ⟨r, hr, fun n => ?_⟩
  have h := scale_mono t n hb
  rw [ha.scale_eq hst, hs, ht, smul_zero, add_zero, sub_zero, sub_zero, zero_add, scale_add,
      ((on_diagId _).rat_smul ε).scale_self, ((on_diagId _).rat_smul r).scale_disjoint hst,
      add_comm]
    at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.HMat
