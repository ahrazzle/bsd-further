/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Lift prescribed generic slices

`exists_sliceLift`: any valid generic slice with regular endpoints lifts
(literal equality) on specified host. `Sat.ext`: unique saturated lift.

Also: change objects in a saturated slice; reflecting nested slicing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Slice
variable {W : Coh} {s t u : W.C.Slice} {f : W.C.Arr}

namespace Sat
variable (h : W.Sat s)
include h

theorem postHost (a : f.src = s.host) (m : f.Mono) (b : W.Bundle f.tgt)
    (c : W.Saturated f.tgt f.im) : W.Sat (s.postHost f) := by
  refine ⟨h.valid.postHost a m,b,h.obj,?_⟩
  rw [host_postHost,hi_postHost]
  exact h.hi.map_of_mono ⟨a,rfl⟩ m c

theorem postHost_iso (a : f.src = s.host) (i : f.Iso) : W.Sat (s.postHost f) := by
  refine h.postHost a i.mono ?_ ?_
  · exact h.host.of_iso ⟨a,rfl⟩ i
  · rw [i.epi.im]; wt

@[wt] theorem preMid (a : f.tgt = s.mid) (i : f.Iso) : W.Sat (s.preMid f) :=
  h.same (h.valid.same_preMid a i).symm

theorem eta_postHost (a : f.src = s.host) :
    W.η.slice (s.postHost f) = (W.η.slice s).postHost (W.η.arr f) :=
  W.η.slice_postHost h.valid (by wt) a (by wt)

variable [W.Strict]

variable {z : W.G.Slice}

end Sat

variable {z : W.G.Slice} {A : W.C.Ob} [W.Strict]

end OAI.NumberTheory.BSD.RADCOM.Coh
