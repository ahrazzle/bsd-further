/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spectrum.Test
public import OAI.NumberTheory.RankCircuits.Config.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open NumberField
open scoped RealInnerProductSpace

/-- Continuity, with arbitrarily small slack, of analytic-window constraints. -/
def EnvelopeStable (S : Scene) (L : Type) [NormedField L] : Prop :=
  ∀ {β : Type} {N : Word S L β → ℝ}
    {F : Frame S} {U : Set F.M}, F.Window U →
    ∀ {g : ℝ → ℝ}, Continuous g →
      ∀ {w}, Meets N w F U g → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N' in 𝓝 N, Realizable.{1} N' → Meets N' w F U (fun r => g r - ε)

/-- Constraint on all positive slabs within (a,b). -/
def Slabs {S : Scene} {L α : Type} (N : Word S L α → ℝ)
    (w : Word S L α) (F : Frame S) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (i : Band), a ≤ i.a → i.b ≤ b → ∀ t : ℝ, (∀ r ∈ Ioo i.a i.b, t ≤ g r) →
    N (w.cut F (F.slab i) (F.slab_cell i)) ≤ Real.exp (-t)

end OAI.NumberTheory.RankCircuits.Spectrum
