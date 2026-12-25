/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Incoming
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Stitch
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Outer
public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Hamper
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideHarvest
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvidePacer
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideRipen
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.Provide

/-!
# Final assembly wiring
-/

namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Lift Sheet

/-- One system receives the diagrams of all triples and gives wall data for all the curves. -/
public theorem exists_hampers
    [UPTheory] [Outer.{0}] [RestrictionTheory] [SlotTheory]
    [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}]
    {ι : Type} (E : ι → Curve) (T : ∀ i, Tariff (E i)) (valid : ∀ i, (T i).Valid)
    (P : GoodSet) (hp : ∀ i p, p ∈ P → (E i).PGood p)
    (D₀ : ℕ → ℕ)
    (h : ∀ t : Triple, ∃ W : Coh, ∃ _ : W.Coords,
      LitReady D₀ W ∧ ∀ i, ∃ B : Bay, B.Incoming t (T i) ∧ B.Receives W) :
    ∃ W : Coh, ∃ _ : W.Coords,
      LitReady D₀ W ∧ ∃ _ : W.RRegular P,
        ∀ i, ∃ H : Recovery.Hamper W P (E i), H.Family (T i).C := by
  obtain ⟨U, free, pace⟩ := Folner.exists_pace P
  choose W inst ready step using fun b : Plan => h b.t
  obtain ⟨V, coords, hv, stitch⟩ := Relay.exists_relays U D₀ W ready
  have := hv.formComplete
  have := hv.torComplete
  have := hv.scaled
  refine ⟨V, coords, hv, inferInstance, fun i => ?_⟩
  choose B incoming receives using fun b : Plan => step b i
  choose D ripe using fun b => (incoming b).exists_ripe
  obtain ⟨r⟩ := stitch B receives
  exact Orchard.exists_hamper ⟨T i, valid i, hp i _, U, pace, B, D, ripe, r⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA
