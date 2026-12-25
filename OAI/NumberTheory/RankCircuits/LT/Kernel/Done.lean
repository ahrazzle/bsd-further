/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Performance
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Gain

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

/--
The kernel traces are recorded spectrally, after sufficiently high
powers of the parabolic killer.
-/
theorem records
    {K : Type} [Field K] [NumberField K]
    {s : ℝ} {σ : GL2 (Ade K) → GL2 (Ade K)} {D : Amp (GL2 (Ade K))} {S : Set (Amp (GL2 (Ade K)))}
    (d : DeckReady s D) (p : PanelReady D S) (hσ : σ = id ∨ ∃ j : K →+* K, σ = GL2.map (Ade.map j))
    : ∀ᶠ m : ℕ in atTop, Nonempty (Tape s σ D S (2 * m)) := by
  have : Fact (0 < s) := ⟨d.pos⟩
  have t := spin_of s hσ
  filter_upwards [d.eventually_soft, eventually_gt_atTop 0] with m soft hm
  obtain ⟨e⟩ := ensemble d.selfadj p hm soft
  have tone i : D.act (e.v i).val = e.t i • (e.v i).val := (sound_eigen_iff ..).mp (e.tone i)
  exact ⟨{
    τ := response s σ (D ^ (2 * m))
    read := response_read t e.soft2
    cyclic := fun hc h => response_cyclic t e.soft2 (hc.pow_right _) h
    I := e.I
    v := fun i => (e.v i).val
    t := e.t
    ξ := e.factor σ
    cont := fun i => (audible (e.v i)).cont
    bounded := fun i => (audible (e.v i)).bound
    periodic := fun i => (audible (e.v i)).periodic
    cusp := fun i =>
      d.kills.cusp_eigen (audible (e.v i)).cont (audible (e.v i)).periodic (e.active i) (tone i)
    nonzero := fun i h => e.live i (Subtype.ext h)
    separate := e.separate
    tone := tone
    tone_ne := e.active
    eigen := fun h i => by
      obtain ⟨b, h₁, h₂⟩ := e.knob i h
      exact ⟨b, (sound_eigen_iff ..).mp h₁, (sound_eigen_iff ..).mp h₂⟩
    fixed := e.fixed
    covers := fun hc hb hp => e.covers ⟨hc, hp, hb⟩
    plays := e.plays t
  }⟩

end OAI.NumberTheory.RankCircuits.LT.Kernel
