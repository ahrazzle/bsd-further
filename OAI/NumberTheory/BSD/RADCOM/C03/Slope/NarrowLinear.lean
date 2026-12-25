/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower

/-! # Linear structure on wide subcategories -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} [C.Ab]

/-- Restriction to a wide subcategory. -/
def Center.narrow (P : C.Ob → Prop) [Wide P] (s : C.Center) : (C.narrow P).Center where
  app X :=
    (s.app X.widen).narrow (by rw [(s.on _).src]; exact X.widen_property)
      (by rw [(s.on _).tgt]; exact X.widen_property)
  on X := Arr.widen_on.mp (s.on X.widen)
  natural f := Arr.widen_injective (s.natural f.widen)
  stable X U h := s.stable X.widen U.widen h

variable {P : C.Ob → Prop} [Wide P]

variable {K L : Type*} [Field K] [Field L] [C.Linear K]

instance : (C.narrow P).Linear K where
  scalar a := (Linear.scalar a).narrow P
  add X a b := Arr.widen_injective (Linear.add X.widen a b)
  mul X a b := Arr.widen_injective (Linear.mul X.widen a b)
  one X := Arr.widen_injective (Linear.one (K := K) X.widen)

instance : (C.narrowIncl P).Linear K where
  sca _ _ _ := rfl

instance [C.Tensor] [WideTensor P] [C.Compatible K] : (C.narrow P).Compatible K where
  tensor X Y a := Arr.widen_injective (Compatible.tensor X.widen Y.widen a)

end OAI.NumberTheory.BSD.RADCOM.Sheet
