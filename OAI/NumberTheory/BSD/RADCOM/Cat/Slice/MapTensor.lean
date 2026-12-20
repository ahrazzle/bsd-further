/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! Monoidal functors commute with tensor product of slices. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Slice
variable {C D : Sheet} [C.Tensor] [D.Tensor]
  (F : C.Map D) [F.Sym] {s t : C.Slice}

variable [F.StrictMul]

theorem slice_mul (h : s.Valid) (k : t.Valid)
    (a : F.SliceDom s) (b : F.SliceDom t) :
    F.slice (s*t) = F.slice s * F.slice t := by
  refine Slice.ext (F.ob_mul a.host b.host) (F.ob_mul a.mid b.mid)
    (F.ob_mul a.obj b.obj) ?_ ?_
  · rwₒ [i_slice,i_mul,i_mul,i_slice,i_slice,arr_mul]
  · rwₒ [p_slice,p_mul,p_mul,p_slice,p_slice,arr_mul]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
