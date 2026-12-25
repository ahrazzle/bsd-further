/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Has infinitely many pairwise coprime places. No extended specialization required. -/
def InfPlaces (W : Coh) : Prop := ∃ v : ℕ → W.Place, Pairwise fun i j => (v i).Coprime (v j)

theorem InfPlaces.of_infinite
    {W : Coh} {ι : Type*} [Infinite ι]
    (v : ι → W.Place) (h : Pairwise fun i j => (v i).Coprime (v j))
    : W.InfPlaces :=
  ⟨v ∘ Infinite.natEmbedding ι, fun _ _ hne => h ((Infinite.natEmbedding ι).injective.ne hne)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
