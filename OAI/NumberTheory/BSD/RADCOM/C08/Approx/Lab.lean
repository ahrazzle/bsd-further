/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.CylinderFacts
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Ring
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Spec
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Regular
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Arr
import Mathlib.Tactic.Linarith

/-!
# Realizing the local rank rules
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

/-- Additional hypotheses for the approximate commutation lemma. -/
class Ready (C : Sheet) [C.Tensor] [C.Length] : Prop where
  split : EpiLift C
  scale : ∀ r : ℝ, 0 < r → ∃ X : C.Ob, X.rk = r
  rational : Nonempty (ℚ →+* (1 : C.Ob).End)

variable [C.Ab] [C.ProductLength] [Ready C]

private lemma cyl_regular [C.Ranked] {s : Set ℕ} {x : Cyl C} (h : Cyl.Local s x) (hs : s.Nonempty) :
    ∃ y, Cyl.Local s y ∧ x*y*x = x := by
  obtain ⟨v,l,f,rfl⟩ := h
  obtain ⟨S, g, hS, hg, e⟩ := Lift.regular Ready.split f.arr
  have p : 0 < S.rk := hS.symm ▸ one_pos
  let a := (Slot.right v.ob S).op f
  let b : (v.ob * S).End := ⟨g, by wt⟩
  have k : a*b*a = a := by
    apply Hom.ext
    change (f.arr * S.id ⊚ g) ⊚ f.arr * S.id = f.arr * S.id
    rwₒ [comp_assoc, e]
  obtain ⟨i,hi⟩ := hs
  obtain ⟨n,fresh⟩ := v.fresh S p i
  let w := Word.single (C := C) ⟨i,n,S,p⟩
  have d : Disjoint v.set w.set := by simpa [w]
  refine ⟨(v.join w d).cyl b, Cyl.local_cyl ?_ _, ?_⟩
  · rw [Word.colors_join]
    exact Set.union_subset l (by simpa [Word.colors,w])
  · rw [← Word.cyl_first d, ← map_mul, ← map_mul]
    exact congrArg _ k

section
omit [C.Tensor] [C.Rectangle] [C.Ab] [C.ProductLength] [Ready C]

lemma nullity_end {X : C.Ob} (f g : X.End) :
    len (g*f).arr = len f.arr - len (f.arr.im ⊓ g.arr.ker) := by
  rwₒ [← len_im, Hom.arr_mul, im_comp, len_map, gap_eq, len_im]

private lemma ker_end {X : C.Ob} (f g x : X.End) (h : g * (f*x) = 0) :
    len (g*f).arr + len (f*x).arr ≤ len f.arr := by
  have k : (f*x).arr.im ≤ f.arr.im ⊓ g.arr.ker := by
    refine le_inf (im_comp_le_im ..) ?_
    rintro _ ⟨z,_,rfl⟩
    exact mem_ker.mpr ⟨by wt, by
      rw [← comp_apply, ← Hom.arr_mul, h]; rfl⟩
  rw [nullity_end, ← len_im (f*x).arr]
  linarith only [len_mono k]
end

variable [C.Ranked]

instance : Lab (Cyl C) where
  rk := Cyl.density
  rk_nn x := by
    obtain ⟨v,f,rfl⟩ := x.exists₁
    rw [Cyl.density_cyl]
    exact div_nonneg f.arr.len_nonneg v.pos.le
  rk_zero := by
    rw [← map_zero Word.nil.cyl, Cyl.density_cyl]; simp
  rk_one := by
    rw [← map_one Word.nil.cyl, Cyl.density_cyl, Hom.arr_one, len_id,
      div_self Word.nil.pos.ne']
  add_le x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_add, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl, ← add_div]
    exact div_le_div_of_nonneg_right (len_add_le ..) v.pos.le
  mul_le_l x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_mul, Cyl.density_cyl, Cyl.density_cyl]
    exact div_le_div_of_nonneg_right (len_comp_le_left ..) v.pos.le
  mul_le_r x y := by
    obtain ⟨v,f,g,rfl,rfl⟩ := x.exists₂ y
    rw [← map_mul, Cyl.density_cyl, Cyl.density_cyl]
    exact div_le_div_of_nonneg_right (len_comp_le_right ..) v.pos.le
  ker_le x y z h := by
    obtain ⟨v,f,g,k,rfl,rfl,rfl⟩ := x.exists₃ y z
    rw [← map_mul, ← map_mul, ← map_zero v.cyl] at h
    rw [← map_mul, ← map_mul, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl, ← add_div]
    exact div_le_div_of_nonneg_right (ker_end _ _ _ (v.cyl_injective h)) v.pos.le
  On := Cyl.Local
  on_univ := Cyl.local_univ
  on_zero _ := Cyl.local_nil Word.nil.has.zero_mem
  on_one _ := Cyl.local_nil Word.nil.has.one_mem
  on_sub := Cyl.Local.sub
  on_mul := Cyl.Local.mul
  on_mono := Cyl.Local.mono
  shrink := Cyl.Local.shrink
  pinv := by exact cyl_regular
  commute := Cyl.Local.commute
  independent := Cyl.Local.independent
  ren := Cyl.shifting
  rk_ren := Cyl.density_shift
  on_ren := Cyl.Local.move
  ren_eq := Cyl.Local.shift_eq
  ren_refl := Cyl.shift_refl
  ren_trans := Cyl.shift_trans

lemma Word.rk_cyl (v : Word C) (x) :
    Lab.rk (v.cyl x) = len x.arr / v.ob.rk :=
  Cyl.density_cyl ..

lemma Word.ren_cyl (σ : Equiv.Perm ℕ) (v : Word C) (x) :
    ren σ (v.cyl x) = (v.move σ).cyl x :=
  Cyl.shift_cyl ..

lemma Word.on_cyl (v : Word C) {s} (h : v.colors ⊆ s) (x) : Lab.On s (v.cyl x) :=
  Cyl.local_cyl h x

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
