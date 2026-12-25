/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial
public import OAI.NumberTheory.BSD.RADCOM.C13.BankTask

/-!
# A trial at fixed target widths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section
variable [EvalTheory]

structure Route extends Inputs where
  [transfer : M.Transfer]
  q : PacketRF D Ps T.E
  w : ℚ
  A : ℚ
  t : Fin d → ℚ
  b : Bank D T.E
  wp : 0 < w
  Ap : 0 < A
  stock : Stock i Q R K M j o (d := d) v V Q' s
  posts : PostsOK p j
  model : Model q s.q d K (Vertical.base v o) o.J
  balance (B) : Balance d B (V.pen B B.mass)
  opened : Opened q b w t V

attribute [scoped instance] Route.transfer

namespace Route

variable (r : Route)
abbrev aim := r.b.loom r.M r.p r.t r.A
abbrev base := Vertical.base r.v r.o

end Route
end

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
