/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Double
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Normal
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pad
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagonalPrime

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open CategoryTheory AG AG.Space

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]
variable {I : OptI F} {ι : Type} [Fintype ι] {c : ι → Color}
variable {L : Line (E.powX F c)} {W : HMat ι}

/-- Restriction to a constant value of one coordinate. -/
public theorem hasWidth_insert (h : E.HasWidth I c L W) (j : ι) (b : pt F ⟶ (coord E c j).X F)
    : E.HasWidth I (tailColor c j) (L.pull (insertAxis E c j b))
      (W.select (Subtype.val : {i // i ≠ j} → ι)) := by
  let f : {i // i ≠ j} → ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hi : (QMat.select f).Integral I.isSome (c ∘ f) c := .select (fun _ => rfl)
  have k := h.affine hi.adj ((0 : pt F ⟶ _) ≫ insertAxis E c j b)
  rw [E.lin_select_adj I c hf, HMat.pull_adj] at k
  let g : E.powX F (tailColor c j) ⟶ E.powX F c := E.pad F c f
  have e : insertAxis E c j b = g ≫ translate (0 ≫ insertAxis E c j b) := by
    refine Curve.axes_ext (fun i => ?_)
    rw [comp_translate, (E.axis_additive ..).add_comp, Category.assoc, Category.assoc]
    by_cases hj : i = j
    · subst i
      have h0 : g ≫ E.axis F c j = 0 :=
        E.pad_axis_of_notMem F c (f := f) (fun ⟨a, ha⟩ => a.property ha)
      rw [insertAxis_self, h0, zero_add]
      rfl
    · rw [insertAxis_ne E c j b hj, (E.axis_additive ..).zero_comp, Hom.comp_zero, add_zero]
      exact (E.pad_axis F c hf ⟨i, hj⟩).symm
  rw [e]
  exact k

public theorem exists_doubleModel (h : E.HasWidth I c L W) (hd : W.Diagonal)
    : ∃ d, (∀ j, (d j : ℝ) = 4 * W.diagonal j) ∧ DoubleModel L d := by
  obtain ⟨p, hp⟩ := h.normal
  have hd' : ((4 : ℕ) • W).Diagonal := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact hd.smul _
  refine ⟨fun j => ⌊((4:ℕ) • W).diagonal j⌋, fun j => ?_, fun j => p ≫ E.axis F c j, ?_⟩
  · obtain ⟨a, ha⟩ := (h.integral.nsmul 4).int_diagonal j
    dsimp only
    rw [← ha, Int.floor_intCast, ha, ← Nat.cast_smul_eq_nsmul ℝ, HMat.diagonal_smul, Nat.cast_ofNat]
  · rw [hp, E.width_of_diag I c (HMat.on_univ _) hd', map_sum, Curve.pairing_fintype,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_zsmul, Category.id_comp, Category.assoc]

public theorem lin_comp {B C : QMat ι ι}
    (hB : B.Integral I.isSome c c) (hC : C.Integral I.isSome c c)
    (n : ℕ) (he : B * C = n • 1) : E.lin I c c C ≫ E.lin I c c B = n • 𝟙 _ := by
  have ho : (1 : QMat ι ι).Integral I.isSome c c := .one
  rw [← E.lin_mul I hB hC, he, E.lin_nsmul I ho, E.lin_one]

omit [Fintype ι] in
public theorem hasWidth_wall (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.HasWidth I c (wall E c j b) (QMat.unitRow j).sq := by
  have h := Curve.HasWidth.theta_affine (E := E) (I := I) (c := c) (.unitRow j) (-b)
  rw [E.row_unitRow, comp_translate, Hom.comp_neg, ← sub_eq_add_neg] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.RRAux
