/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Mapping wall and marker systems

Raw data of the image under a functor. Includes tensoring with an object.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {C C' : Sheet}

namespace WallRep

variable {J : Type} (W : WallRep C J) (F : C.Map C')

def map : WallRep C' J where
  X A := F.ob (W.X A)
  d p A := F.arr (W.d p A)

@[simp] theorem map_X (A) : (W.map F).X A = F.ob (W.X A) := rfl

@[simp] theorem map_d (p A) : (W.map F).d p A = F.arr (W.d p A) := rfl

theorem map_into (p A) : (W.map F).into p A = F.arr (W.into p A) := rfl

variable [C.Tensor] (x : C.Ob)

end WallRep

namespace MarkMap

variable {T : Tower} (m : MarkMap T C) (F : C.Map C')

def map : MarkMap T C' := fun H A s => F.arr (m H A s)

@[simp] theorem map_apply (H A s) : m.map F H A s = F.arr (m H A s) := rfl

variable [C.Tensor] (x : C.Ob)

end MarkMap

end OAI.NumberTheory.BSD.RADCOM
