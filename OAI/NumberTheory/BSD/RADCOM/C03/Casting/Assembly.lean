/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.AssemblyTask
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Fusion

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

/-- Construct a symbolic carpet on grades using exact models. -/
public theorem exists_pattern [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]
    {P : Type} {ν : P → ℝ} (S : Stage ν) (h : S.Refined) :
    ∃ (U : Studio) (Q : Carpet U) (D : Drawing Q ν), Pattern S D := by
  obtain ⟨m⟩ := materialExists S h
  let c : Loom := {
    P := P
    ν := ν
    S := S
    g := m.grading
    pol := ⟨fun _ _ => ⟨m.gen ..⟩⟩
    loc v := ⟨fun _ _ => ⟨m.loc v _ _⟩⟩
    robust := m.robust
    trimmed := m.trimmed
  }
  exact ⟨c.studio, c.carpet, c.drawing, c.pattern⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
