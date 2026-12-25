/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.LinkTen

/-! # Letter structure transported along links -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Finset Ob

variable {C C' J : Type*} [Fintype C] [Fintype C'] [Fintype J] {D : Sheet} [D.Tensor]

namespace Link

variable {G : Sheet} [G.Tensor] {F : G.Map D} [F.Sym] (m : F.Link)

def env (C : Type*) [Fintype C] (y : F.Link) : F.Link :=
  (univ.ten fun _ : C => m) * y

@[simp, wt] theorem src_env (y : F.Link) : (m.env C y).src = m.src.letter C y.src := by
  simp [env, letter]
@[simp, wt] theorem tgt_env (y : F.Link) : (m.env C y).tgt = m.tgt.letter C y.tgt := by
  simp [env, letter]

theorem env_mul (y z : F.Link) : m.env C (y*z) = m.env C y * z :=
  (mul_assoc ..).symm

theorem arr_withCoeff (y z : F.Link) {f : G.Arr} (h : f :ₒ y.src ⟶ z.src) :
    (m.env C y).arr (m.env C z) (m.src.withCoeff C f) =
      m.tgt.withCoeff C (y.arr z f) := by
  unfold env withCoeff
  rwₒ [arr_mul, arr_id_of, tgt_ten]

theorem arr_rename (e : C ≃ J) (y : F.Link) :
    (m.env J y).arr (m.env C y) (m.src.rename e y.src) = m.tgt.rename e y.tgt := by
  unfold env rename
  rwₒ [arr_mul, arr_reTen (fun _ => m), arr_id]

theorem arr_peel (e : C ⊕ C' ≃ J) (y z : F.Link) :
    (m.env J (y*z)).arr (m.env C y * m.env C' z) (m.src.peel e y.src z.src) =
      m.tgt.peel e y.tgt z.tgt := by
  have h := arr_interchange (univ.ten fun _ : C => m) (univ.ten fun _ : C' => m) y z
  simp only [src_ten, tgt_ten] at h
  unfold env
  rwₒ [peel_eq, peel_eq, arr_comp _ (((univ.ten fun _ : C => m) * (univ.ten fun _ : C' => m)) * (y*z)),
    h, arr_mul, arr_splitTen (fun _ => m), arr_id_of, tgt_mul]

end Link
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
