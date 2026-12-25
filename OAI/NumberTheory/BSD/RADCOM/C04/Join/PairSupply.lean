/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receive
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Incoming
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Stitch

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open FA Lift OAI.NumberTheory.HeckeWeil AR

/-- A common receiving system for the diagrams of all the curves. -/
class PairSupply [RecognitionAPI.{1}] : Prop where
  supply [Receive] :
    ∃ (D₀ : ℕ → ℕ) (t : ∀ E, Tariff E),
      (∀ E, (t E).Valid) ∧
        ∀ (s : Finset Curve), s.Nonempty → ∀ p : Triple,
          ∃ (W : Coh) (_ : W.Coords),
            LitReady D₀ W ∧ ∀ E ∈ s, ∃ B : Bay, B.Incoming p (t E) ∧ B.Receives W

end OAI.NumberTheory.BSD.RADCOM.C04.Join
