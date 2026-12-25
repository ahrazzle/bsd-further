/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Maps
public import OAI.NumberTheory.RankCircuits.Collision.Book

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Pas
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}
variable {S : NSA.Obj.{0}}

lemma moment_kernel {f : V ⟶ₕ W} (p : f.Surjective) (X : V.Flag) :
    X.moment f.ker = X.tr - (p.push X).tr := by
  unfold Flag.moment
  layer t
  rw [p.cut_push, ← p.push_zero, p.cut_push]
  rw [inf_comm f.ker, inf_comm f.ker]
  linarith [f.dim_inf_ker_add_image (X.cut t),
    f.dim_inf_ker_add_image ((0 : V.Flag).cut t)]

end OAI.NumberTheory.RankCircuits.Collision
