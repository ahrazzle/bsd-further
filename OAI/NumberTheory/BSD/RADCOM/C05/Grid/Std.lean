/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap

/-! # Standard point -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

variable {k : Kinds} (s : Shape k)

theorem critical_std : s.Critical ∅ s.std s.I :=
  critical_empty.mpr (Classical.epsilon_spec s.exists_point)

theorem point_std : s.Point s.std := s.critical_std.point

theorem cost_std : s.std.cost = s.I := (critical_empty.mp s.critical_std).2

theorem cap_std (A) : s.cap s.std A = 1 := (s.critical_std.cap_eq A).symm.trans s.cap_empty_self

end OAI.NumberTheory.BSD.RADCOM.C05.Shape
