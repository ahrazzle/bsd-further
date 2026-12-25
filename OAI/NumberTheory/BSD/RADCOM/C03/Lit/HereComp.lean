/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp

/-! # Composition for Here -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

variable {U W V : Coh} [U.Here] [W.Here] [V.Here]

namespace Map

instance : (id W).Here where
  places r := {
    line := fun _ => rfl
    left := W.extended r
    right := W.extended r
    spec := fun _ _ => rfl
  }

end Map

namespace Strong

instance : (id W).Here := by
  rw [id_toMap]
  infer_instance

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh
