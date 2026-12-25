/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Line
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Force
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Lines and the normal form

A line acts strictly across chosen biproducts, tags, subobjects and
quotients (even on arbitrary coherent objects). In each case the
comparison isomorphism is generically identity. To conclude it's the
identity, check roof compatibility, reducing to the case of bundle
inputs.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable (W : Coh) [W.Strict] {A B : W.C.Ob} {r : ℝ}

namespace Line

variable {W} {L : W.C.Ob} (l : W.Line L)
include l

private theorem eta_mulPlus (A B) :
    W.η.arr (L.mulPlus A B) = (W.η.ob (L * A ⊞ L * B)).id := by
  rwₒ [mulPlus, W.η.arr_pairT, l.eta_arr, l.eta_arr,
    ← W.η.arr_pairT, pair_fst_snd_id, W.η.arr_idT,
    W.η.ob_plusT, W.η.ob_plusT, l.eta_ob, l.eta_ob]

private theorem mulPlus_bundle (a : W.Bundle A) (b : W.Bundle B) :
    L.mulPlus A B = (L * A ⊞ L * B).id :=
  W.compare_tgt (mulPlus_on ..) (iso_mulPlus ..) (l.eta_mulPlus A B)
    (fun n => (n (l.bundle.mul (a.plus b))).elim)

theorem mulPlus_id (A B) :
    L.mulPlus A B = (L * A ⊞ L * B).id := by
  apply W.compare_tgt (mulPlus_on ..) (iso_mulPlus ..) (l.eta_mulPlus A B)
  intro _
  rwₒ [l.roof_mul, W.roof_plus,
    mulPlus_nat_on (Z := L) (W.roof_on A) (W.roof_on B),
    l.mulPlus_bundle, comp_id, W.roof_plus, l.roof_mul, l.roof_mul]

theorem mul_fst (A B) :
    L.id * A.fst B = (L * A).fst (L * B) := by
  rwₒ [← fst_mulPlus, l.mulPlus_id, comp_id]

theorem mul_snd (A B) :
    L.id * A.snd B = (L * A).snd (L * B) := by
  rwₒ [← snd_mulPlus, l.mulPlus_id, comp_id]

theorem strictAdd : L.tensorLeft.StrictAdd where
  zero := mul_zero L
  fst _ _ _ _ := l.mul_fst ..
  snd _ _ _ _ := l.mul_snd ..

variable {U : W.C.Cut}

theorem mul_proj (u : U ≤ A.full) :
    L.id * A.proj U = (L * A).proj (L.full * U) := by
  apply W.force_proj (B := L * A.quot U) (by wt) (by wt)
  · rwₒ [l.bundle.flat.ker_id_mul, ker_proj]
  · rwₒ [l.eta_arr, l.eta_ob, l.eta_cut, W.η.arr_projT]
  · rw [l.bundle_mul]
    intro n
    rwₒ [l.roof_mul, l.roof_mul, W.roof_quot u n, id_mul_comp]

theorem mul_quot (u : U ≤ A.full) :
    L * A.quot U = (L * A).quot (L.full * U) := by
  simpa using congrArg Arr.tgt (l.mul_proj u)

private theorem mul_incl_of (u : U ≤ A.full)
    (r : ¬ W.Bundle (A.sub U) →
      L.id * (W.roof A).src.incl ((W.roof A).comap U) =
        (L * (W.roof A).src).incl (L.full * (W.roof A).comap U)) :
    L.id * A.incl U = (L * A).incl (L.full * U) := by
  apply W.force_incl (A := L * A.sub U) (by wt)
    (l.bundle.flat.mono_id_mul (mono_incl ..))
  · rwₒ [im_mul, im_incl, im_id]
  · rwₒ [l.eta_arr, l.eta_ob, l.eta_cut, W.η.arr_inclT]
  · rw [l.bundle_mul]
    intro n
    rwₒ [l.roof_mul, l.roof_mul, ← id_mul_comp, W.roof_sub u n,
      id_mul_comp, src_mul, src_id, l.bundle.flat.comap_id_mul, r n]

theorem mul_incl (u : U ≤ A.full) :
    L.id * A.incl U = (L * A).incl (L.full * U) := by
  apply l.mul_incl_of u
  intro _
  apply l.mul_incl_of (by wt)
  intro n
  exact (n (by wt)).elim

theorem mul_sub (u : U ≤ A.full) :
    L * A.sub U = (L * A).sub (L.full * U) := by
  simpa using congrArg Arr.src (l.mul_incl u)

theorem strictSub [L.FlatCylinder] : L.tensorLeft.StrictSub where
  incl _ _ _ _ u := l.mul_incl u

end Line
end OAI.NumberTheory.BSD.RADCOM.Coh
