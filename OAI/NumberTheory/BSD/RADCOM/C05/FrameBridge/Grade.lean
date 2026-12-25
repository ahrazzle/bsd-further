/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneFlag

/-!
# Gradings and their gap
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR Energy OAI.NumberTheory.ShaFiniteness
  Gauss MeasureTheory

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

/-- Bundled usable grading. -/
structure Grade (A : Data) where
  c : FChain A.L
  valid : A.Valid
  usable : A.Graded c

namespace Grade

variable {A : Data} (G : Grade A)

abbrev L := G.c.Gr

def d : Deg G.L (Form A.v) := A.d.grade G.c

def p (u : A.lane.U) : F G.L := G.c.gradeF (A.p u)

theorem good : G.d.EIGood A.e := G.usable.good

def defect (u : A.lane.U) : ℝ := ‖u‖ ^ 2 + pair (G.p u) (G.p (-u))

def gap : ℝ := avg (gauss _) (fun z ↦ G.defect (A.lane.slope z))

end Grade

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
