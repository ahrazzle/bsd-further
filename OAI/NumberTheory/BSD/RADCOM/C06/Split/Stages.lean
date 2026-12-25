/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Descent
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Duel
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

/-!
# Internal stages of splitting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory TopologicalSpace Filter
open scoped Topology

variable {W : Coh} {G : Type} [MeasurableSpace G] [Group G] {o : Root W G}

/-- The events witnessing splitting are retained. -/
def Shore.Kept (s : Shore o) : Prop := ∃ R : Retention s.B, R.Good ∧ ∀ E, R.Keep o.A (s.U.cut E)

/-- Cuts for exact descent can be retained. -/
def CopyRetained (W : Coh) : Prop :=
  ∀ (P B : W.C.Ob) (y : W.G.Cut),
    W.Neutral P → Spectator B → W.Clear (P * B) y → y * (gen B).full = gcyl B P B y
      → ∃ R : Retention B, R.Good ∧ R.Keep P y

structure Compactness (W : Coh) : Prop where
  desc : DescLimits W
  duel
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G}
    (w : ℕ → Duel o) (hw : ∀ n, (w n).Valid) (hl : Tendsto (fun n => W.slope (w n).l.B) atTop (𝓝 1))
    (hr : Tendsto (fun n => W.slope (w n).r.B) atTop (𝓝 1))
    : ∃ d : Duel o,
      d.Valid ∧ W.slope d.l.B = 1 ∧ W.slope d.r.B = 1
        ∧ ∃ f : Filter ℕ,
          f.NeBot ∧ f ≤ atTop ∧ Tendsto (fun n => o.game.prob (w n)) f (𝓝 (o.game.prob d))

structure SplitGen (W : Coh) : Prop where
  descent : QuantDesc W
  split
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G}
    : o.Valid → o.Solved

end OAI.NumberTheory.BSD.RADCOM.Split
