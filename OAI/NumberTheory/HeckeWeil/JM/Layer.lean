/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Cost
public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR MeasureTheory

variable {X : Type*} [Flags X]

/-- Pairing with an indicator. -/
def value (x : Obj X) (p : X) : ℝ := pair (ind x) p

/-- Rank in the upper level. -/
def upper (x : Obj X) (p : X) (t : ℝ) := len (x ⊓ cut p t)

/-- Value integrand. -/
def density (x : Obj X) (p : X) (t : ℝ) :=
  upper x p t - if t ≤ 0 then len x else 0

variable [CutTheory X]

omit [CutTheory X] in
theorem value_top (p : X) : value ⊤ p = len p := by simp [value]

theorem value_anchor (x : Obj X) (t : ℝ) : value x (anchor t) = t * len x := by simp [value]

theorem value_shift (x : Obj X) (p : X) (t : ℝ) :
    value x (shift p t) = value x p + t * len x := by
  simp [value, pair_shift_right]

private theorem density_eq (x : Obj X) (p : X) :
    density x p = layer (fun u => pair (ind u) (ind x)) p := by
  funext t
  rw [density, upper, layer, pair_ind, pair_ind, top_inf_eq, inf_comm]

variable [ScoreTheory X]

theorem integrable_density (x : Obj X) (p : X) : Integrable (density x p) := by
  rw [density_eq]
  exact integrable_layer_pair ..

theorem value_integral (x : Obj X) (p : X) : value x p = ∫ t, density x p t := by
  simp only [density_eq]
  rw [integral_layer_pair, value, pair_comm]

variable {p q : X} {x y : Obj X}

private theorem subId (x y z w : Obj X) (p q r s : X)
    (rank : len x - len y = len z - len w)
    (h : ∀ t, len (x ⊓ cut p t) - len (y ⊓ cut q t) =
      len (z ⊓ cut r t) - len (w ⊓ cut s t)) :
    value x p - value y q = value z r - value w s := by
  simp only [value_integral]
  rw [← integral_sub (integrable_density ..) (integrable_density ..),
    ← integral_sub (integrable_density ..) (integrable_density ..)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [density, upper]
  split <;> linarith [h t]

theorem meetBill (x : Obj X) (p : X) (t : ℝ) :
    value (x ⊓ cut p t) p - t * len (x ⊓ cut p t) =
      value x (p ⊔ anchor t) - t * len x := by
  rw [← value_anchor, ← value_anchor x]
  refine subId _ _ _ _ _ _ _ _ (by simp) (fun s => ?_)
  rw [cut_anchor, cut_sup, cut_anchor]
  split
  next h =>
    rw [inf_eq_left.mpr ((inf_le_right (a := x)).trans (antitone_cut p h))]
    simp
  next h =>
    rw [inf_assoc, inf_eq_right.mpr (antitone_cut p (le_of_not_ge h))]
    simp

theorem joinBill (x : Obj X) (p : X) (t : ℝ) :
    value (cut p t ⊔ x) p - value (cut p t) p =
      value x (p ⊓ anchor t) - t * len (x ⊓ cut p t) := by
  rw [← value_anchor]
  refine subId _ _ _ _ _ _ _ _ (by rw [inf_comm x]; linarith [len_val (cut p t) x]) (fun s => ?_)
  rw [cut_inf, cut_anchor]
  split
  next h =>
    have le := antitone_cut p h
    rw [sup_inf_assoc_of_le x le, inf_eq_left.mpr le, inf_top_eq, inf_top_eq,
        sup_comm, ← gap_eq_sup, gap_eq, inf_assoc, inf_eq_right.mpr le]
  next h =>
    have le := antitone_cut p (le_of_not_ge h)
    rw [inf_eq_right.mpr (le.trans le_sup_left), inf_eq_right.mpr le]
    simp

/-- Off mass above threshold `t`: integral of the gap of the upper level modulo `x`. -/
def outside (x : Obj X) (p : X) (t : ℝ) :=
  let q := (shift p (-t)) ⊔ 0
  len q - value x q

theorem outside_eq (x : Obj X) (p : X) (t : ℝ) :
    outside x p t =
      value (cut p t) p - value (x ⊓ cut p t) p - t * gap (cut p t) x := by
  unfold outside; dsimp only
  have h := meetBill ⊤ p t
  rw [top_inf_eq] at h
  rw [← value_top, show shift p (-t) ⊔ 0 = shift (p ⊔ anchor t) (-t) by simp [shift_sup, shift_anchor],
    value_shift, value_shift, gap_eq, inf_comm (cut p t)]
  linear_combination meetBill x p t - h

/-- Scope of the supporting property (used with augmented costs). -/
structure Supports (g : Obj X → WithTop ℝ) (p : X) : Prop where
  submod : Submod g
  support (x : Obj X) : (↑(-value x p) : WithTop ℝ) ≤ g x
  equal (t : ℝ) : g (cut p t) = ↑(-value (cut p t) p)

namespace Supports

variable {g : Obj X → WithTop ℝ}
variable (h : Supports g p)
include h

theorem drop (x : Obj X) (t : ℝ) :
    g (x ⊓ cut p t) ≤ g x + ↑(value x (p ⊓ anchor t) - t * len (x ⊓ cut p t)) := by
  have ineq := (add_le_add_right (h.support (cut p t ⊔ x)) _).trans (h.submod (cut p t) x)
  rw [inf_comm, h.equal] at ineq
  refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (ineq.trans ?_)
  rw [← joinBill, add_assoc, ← WithTop.coe_add, sub_add_eq_add_sub, add_neg_cancel,
    zero_sub, add_comm]

theorem raise (x : Obj X) (t : ℝ) :
    g (cut p t ⊔ x) ≤ g x + ↑(-outside x p t - t * gap (cut p t) x : ℝ) := by
  have ineq := (add_le_add_left (h.support (cut p t ⊓ x)) _).trans (h.submod (cut p t) x)
  rw [inf_comm, h.equal, add_comm] at ineq
  refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (ineq.trans ?_)
  rw [add_assoc, ← WithTop.coe_add, add_comm _ (g x)]
  exact add_le_add le_rfl (WithTop.coe_le_coe.mpr (by rw [outside_eq]; linarith))

end Supports

end OAI.NumberTheory.HeckeWeil.JM
