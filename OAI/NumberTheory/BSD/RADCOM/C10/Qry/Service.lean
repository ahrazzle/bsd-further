/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Seq
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

theorem Kit.fullScale (s : Kit) [s.PlugLaw] : s.N.FullScale where
  has_scale r hr := by
    exact
      ⟨_, (s.rk_plug_ind (.ind 0) (w := fun _ => r - 0) hr (fun _ => le_rfl)).trans (sub_zero _)⟩

end OAI.NumberTheory.BSD.RADCOM.C10
