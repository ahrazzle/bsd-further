/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Loom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace HX.Obj.Sub

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

theorem flag_box (u : V.Sub) : u.flag.box 1 :=
  u.flag_within.mono (by trop) le_rfl

theorem flag_fits (u : V.Sub) (g : Scale) : u.flag.Fits g :=
  ⟨1,by trop,u.flag_box⟩

end HX.Obj.Sub

namespace Arena.Obj

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} (V W : (C.views g).Obj)

def flashFlag (u : V.carrier.Sub) : V.Pt :=
  V.project u.flag (u.flag_fits _)

@[legal] theorem legal_flashFlag : Legal (@flashFlag G g κ C) := by unfold flashFlag; legal

theorem projects_flashFlag (u) : V.Projects u.flag (V.flashFlag u) :=
  V.projects_project ..

variable {V W} {I : NSA.Obj.{0}} [G.Small I]

end Arena.Obj
end OAI.NumberTheory.RankCircuits
