/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Bank
public import OAI.NumberTheory.HeckeWeil.Flats.CheckSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

@[oom_hint]
def pairCost (I C α : Type) [Bus C] [Bus α] :=
  2 ^ shield 1000000 * (1 + Nat.card C) ^ 8 * (1 + Nat.card I)
    * (1 + width C + width α + Nat.clog 2 (Nat.card I))

@[oom_hint]
def radixFee (D : ℕ) := 2 ^ (shield 1000000000000000 * D)
@[oom_hint]
def radixExtra := 2 ^ shield 20
@[oom_hint]
def radixSlots (D n b : ℕ) := radixExtra * D * n / b

end OAI.NumberTheory.HeckeWeil.Flats.Speed
