/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Realization
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Structural

/-!
# The tautological chart on bundles

The chart laws of `Coh.chart` and some consequences, including a strips
calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Ob Sheet.Arr

/-! ## Strips -/

section
variable {W : Coh} {A B : W.C.Ob} {U U' V V' : W.C.Cut}

variable [W.Strict] {X X' Y Y' : W.G.Cut}

theorem Reg.strips (x : W.Reg A X) (y : W.Reg B Y)
    (x' : W.Reg A X') (y' : W.Reg B Y') (hx : X' ≤ X) (hy : Y' ≤ Y) :
    W.deg (A * B) (X' * Y') + W.deg (A * B) (X' * Y ⊔ X * Y') =
      W.deg (A * B) (X' * Y) + W.deg (A * B) (X * Y') := by
  rw [x'.deg_bend x hx y' y hy, add_comm, sub_add_cancel]

end

/-! ## The tautological chart -/

variable (W : Coh) [W.Strict] {A B : W.C.Ob} {g : W.G.Arr}

def tautological :
    Envelope.Realization W W.chart W.shellBox (1 : W.C.Ob) where
  send := id
  bundle := id
  eta _ := rfl
  plus _ _ := rfl
  box _ _ := rfl
  unit := rfl
  reg _ := Iff.rfl
  deg _ := rfl

theorem chart_integral :
    W.chart.Integral A B g ↔ W.Integral A B g :=
  ⟨W.tautological.integral,
   fun h => (W.tautological.integral_iff h.left h.right).mp h⟩

theorem chart_tight :
    W.chart.Tight A B g ↔ W.Integral A B g ∧ W.Saturated B (W.lift A B g).im :=
  ⟨fun h => (W.tautological.tight_iff h.ok_src h.ok_tgt).mp h,
   fun h => (W.tautological.tight_iff h.1.left h.1.right).mpr h⟩

theorem chart_isom :
    W.chart.Isom A B g ↔ W.Isom A B g :=
  ⟨W.tautological.isom,
   fun h => (W.tautological.isom_iff h.left h.right).mp h⟩

theorem tight {f : W.C.Arr} (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (e : W.η.arr f = g) (s : W.Saturated B f.im) :
    W.chart.Tight A B g :=
  W.chart_tight.mpr ⟨W.integral a b hf e, by rwa [W.lift_eq a b hf e]⟩

theorem Isom.chart_match {W : Coh} [W.Strict] {A B g} (h : W.Isom A B g) :
    W.chart.Match A B g := by
  refine ⟨h.left, h.right, h.on, h.iso, ?_, ?_⟩
  · intro X x
    refine ⟨h.reg_map, fun y => ?_⟩
    have s := h.reg_comap y
    rw [h.iso.mono.comap_map (by rw [h.on.src]; exact x)] at s
    exact s
  · intro X x
    have e := Reg.deg_map_of_iso x (W.lift_on ..) h.iso_lift
    rw [h.eta_lift] at e; exact e

theorem chart_law : W.chart.Law where
  ok := fun x => Reg.toHost x |>.bundle
  le := fun x => Reg.toHost x |>.le
  full := Bundle.reg_full
  law := Bundle.law
  reg_box_iff _ _ := W.reg_box_iff
  deg_box := Reg.deg_box
  integral_id a := W.chart_integral.mpr (W.integral_id a)
  match_swap {A B} a b := by
    simp only at *
    exact (W.isom (a.plus b) (by wt) (iso_plusSwap A B) (W.η.arr_plusSwap (by wt) (by wt))).chart_match
  match_assoc {A B C} a b c := by
    simp only at *
    exact (W.isom ((a.plus b).plus c) (by wt) (iso_plusAssoc A B C)
      (W.η.arr_plusAssoc (by wt) (by wt) (by wt))).chart_match
  match_swap23 {A B C} a b c := by
    simp only at *
    exact (W.isom (a.plus (b.plus c)) (by wt)
      ((iso_id A).plus (iso_plusSwap B C))
      (by rwₒ [W.η.arr_plusT, W.η.arr_idT, W.η.arr_plusSwap])).chart_match

theorem chart_full : W.chart.Full W.shapes where
  incl {A X} x := by
    change W.Reg A X at x
    exact W.tight x.bundle_pre x.bundle (W.inc_on ..) x.eta_inc x.saturated_inc
  proj {A X} x := by
    change W.Reg A X at x
    apply W.tight x.bundle x.bundle_post (W.proj_on ..) x.eta_proj
    rw [(W.epi_proj ..).im, tgt_proj]; exact W.saturated_full _
  move a s i := W.chart_isom.mpr (W.transport_isom a s i)

theorem chart_closed [W.Metric] : W.chart.Closed :=
  fun _ a => Bundle.good a

theorem chart_monoidal : W.chart.Monoidal W.shellBox (1 : W.C.Ob) where
  reg_mul := Reg.mul
  deg_mul h k := (Reg.deg_mul h k).trans (add_comm ..)
  strips x' x hx y' y hy := Reg.strips x y x' y' hx hy
  plusMul {A B C} a b c := by
    simp only [shellBox_box] at *
    exact (W.isom ((a.plus b).mul c) (by wt) (iso_plusMul A B C)
      (W.η.arr_plusMul (by wt) (by wt) (by wt))).chart_match
  mulPlus {A B C} a b c := by
    simp only [shellBox_box] at *
    exact (W.isom (a.mul (b.plus c)) (by wt) (iso_mulPlus A B C)
      (W.η.arr_mulPlus (by wt) (by wt) (by wt))).chart_match
  ok := W.bundle_one
  eta := W.η.ob_one
  left a := by
    simp only [shellBox_box, one_mul]
    exact W.chart_isom.mpr (W.isom_id a)
  right a := by
    simp only [shellBox_box, mul_one]
    exact W.chart_isom.mpr (W.isom_id a)
  swap {A B} a b := by
    simp only [shellBox_box] at *
    exact W.chart_isom.mpr
      (W.isom (a.mul b) (by wt) (iso_swap A B) (W.η.arr_swapT _ _))
  assoc {A B C} a b c := by
    simp only [shellBox_box] at *
    rw [← mul_assoc, ← W.η.ob_mulT, ← W.η.ob_mulT]
    exact W.chart_isom.mpr (W.isom_id ((a.mul b).mul c))

theorem chart_isom_eq (h : W.chart.Isom A B (W.η.ob A).id) : A = B :=
  (W.chart_isom.mp h).eq

end OAI.NumberTheory.BSD.RADCOM.Coh
