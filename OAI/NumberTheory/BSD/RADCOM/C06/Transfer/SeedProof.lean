/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.State
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Symmetrize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateLimit

/-!
# Seed with full permutation symmetry via the machine
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Filter

/-- Seed a fully symmetric state with the required price bounds. -/
public theorem seed [UPTheory] [JetLaw] {W : Coh} [W.Coords] [W.Scaled]
    {P : GoodSet} [W.RRegular P] {E : Curve} {C : Controls E} {K : ℝ} {q : PacketRF W P E}
    (H : Facility W P C)
    (init : ∀ s, let w := q.shift (- HMat.diagId s); w.Full s 1 K ∧ w.Triangle s) :
    ∃ d : State W P E, d.Valid 1 ∧ ∀ s, (d.window s).Full s 1 K := by
  have hq : Seed.Chorus q 1 K := ⟨zero_le_one, fun s => (init s).1, fun s => (init s).2⟩
  let G n := FPerm.supported (Finset.range n)
  choose d hd hf using fun n => Seed.symmetrize hq (G n)
  let U := hyperfilter ℕ
  have h : Admissible C U d (fun n => G n) := by
    refine ⟨hd, ?_, ?_⟩
    · intro σ
      obtain ⟨s, hs⟩ := σ.exists_on
      refine ((eventually_gt_atTop (s.sup id)).filter_mono (FreeUl.le_atTop U)).mono ?_
      exact fun n hn =>
        hs.mono fun i hi => Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hn)
    · intro s r hr
      exact ⟨_, .of_forall fun n => (hf n s).priceBound (C.valid hr)⟩
  obtain ⟨M, l⟩ := H.simple U
  exact ⟨
    _,
    l.state_valid h,
    fun s => by
      rw [Machine.window_state]
      exact l.full (.of_forall fun n => hf n s)
  ⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
