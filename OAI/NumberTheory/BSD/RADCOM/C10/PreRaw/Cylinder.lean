/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Spectator
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Base
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltPenalty
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Slope

/-!
# Cylinder with a spectator of rank one

Combining vertical-test freezing with horizontal penalized slope convolution.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

variable (e : J ⊕ K ≃ I) (A : (L.W J).Col) (B : (L.W K).Col)

private theorem horizontal_freeze
    {n : Type} [Fintype n]
    {p : Pens n E.D.G.Cut} (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ A.total.full)
    (x)
    : ((L.hor (L.joint e A B) x).penalize (p.map (· * B.total.full))).slope
      = ((L.hor A (L.left e * x)).penalize p).slope
        * ((L.display.cell B).h (L.right e * x)).slope := by
  have l := L.valid.form_amp (L.hm (L.left e * x)) A
  have r := L.valid.form_amp (L.hm (L.right e * x)) B
  have h := Coh.TiltCompat.penalize_left l.bundle r.bundle hp (fun i => by rw [l.eta]; exact le i)
  rw [r.eta] at h
  have s : ((L.display.cell B).h (L.right e * x)).slope = _ := L.slope_display ..
  rw [hor, Realize.horizontal, joint, L.valid.ampObj_split, ← L.hm_left, ← L.hm_right, s]
  exact h

private theorem cylinder
    (rk : B.total.rk = 1) (z : (L.vd B).deg B.total.full = 0)
    : ∃ m, (L.display.cell A).Cylinder (L.display.cell B) (L.display.cell (L.joint e A B))
        (L.left e) (L.right e) m := by
  have lenB : len B.total.full = 1 := rk
  let m (u : A.total.Lat) : (L.joint e A B).total.Lat :=
    ⟨u.val * B.total.full, Cut.mul_le_full u.property le_rfl⟩
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (⊥ : E.D.G.Cut) * B.total.full = ⊥
    simp
  · apply Subtype.ext
    exact (Ob.full_mul A.total B.total).symm
  · intro u v
    exact Subtype.ext (Cut.inf_mul_cut u.property v.property le_rfl)
  · intro u v
    exact Subtype.ext (Cut.sup_mul_cut ..)
  · intro u
    change len (u.val * B.total.full) = len u.val
    rw [Cut.len_mul u.property le_rfl, lenB, mul_one]
  · intro u hu
    exact (L.boxed_quad e 0).reg_mul hu (L.full B)
  · intro u hu x
    refine ((L.boxed_quad e x).deg_mul hu (L.full B)).trans ?_
    have g : (L.quat.probe (L.right e * x)).deg B B.total.full = 0 := by
      change ((L.vd B).deg _).quad _ = _
      rw [z, HMat.zero_quad]
    rw [g, lenB, mul_one, mul_zero, add_zero]
    rfl
  · intro n _ p Y hp reg hY t
    rw [L.cell_P_test, L.cell_P_test]
    exact (L.test_freeze e A B hY (v := p.map Subtype.val) hp reg t).trans (by rw [rk, mul_one])
  · intro n _ p hp _ x
    rw [L.cell_slope_penalize, L.cell_slope_penalize]
    exact L.horizontal_freeze e A B (p := p.map Subtype.val) hp (fun i => (p.tgt i).property) x

theorem display_base : L.display.Base where
  base := L.base
  slope_one {I} _ _ _ A hA x := by
    change (L.display.h A x).slope = (L.display.h (L.W I).oneCol x).slope
    rw [L.slope_display, L.slope_display, hor, hor, L.valid.horizontal_oneCol]
    change E.D.slope (E.D.amp A (L.realize.wordObj (L.hm x))) =
      E.D.slope (L.realize.wordObj (L.hm x))
    rw [(L.valid.form_word _).slope_amp, hA, one_smul]
  cylinder {I J K} _ _ _ _ _ _ _ _ _ e rk z A := by
    let B := (L.W K).oneCol
    exact ⟨L.joint e A B, L.cylinder e A B rk z,
      Nat.card_congr (show (L.joint e A B).I ≃ A.I from Equiv.prodPUnit _)⟩

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
