/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Period

/-!
# Slot completion
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Coh Completion Filter

private theorem isRF [SlotTheory] {W : Coh} [W.Here] [W.FormComplete] [W.TorComplete] (s : Seed W)
    : s.rf.IsRF s.P where
  toSharpRF := by
    refine SlotTheory.upgrade s.periodRF ?_ (fun B u v _ ↦ (s.slope_exact B u v).le)
    intro B p hp u v le
    exact ((W.place p).vanishes_iff _ ((s.slot_laws B).valid.rad p u v).tgt).mp (s.rf_lower B hp le)
  bound := ⟨_, s.bound⟩
  crossing {_} hp {_} hd {_ _} align := s.rf_crossing hp hd align
  full := s.rf_full

/-- Late kernels are the kernels of a radial family. -/
public theorem Sheet.Table.LateKernels.exists_rf [SlotTheory]
    {W : Coh} [W.Here] [W.FormComplete] [W.TorComplete]
    {T : W.C.Radial} {P : GoodSet} {c : ℝ} {K : Box → ℝ → W.G.Cut} (h : T.LateKernels P c K) :
    ∃ F : W.C.RF, F.IsRF P ∧ F.tape = T ∧ F.Bound c ∧ ∀ B, ∀ᶠ w in atTop, F.evalKer B w = K B w := by
  obtain ⟨a, ha, b, hb, ab⟩ := P.exists_pair
  let s : Seed W := ⟨T, P, c, K, h, a, b, ha, hb, ab⟩
  exact ⟨s.rf, isRF s, rfl, s.bound, fun B ↦ (s.late B).mono fun _ ↦ Seed.evalKer⟩

end OAI.NumberTheory.BSD.RADCOM
