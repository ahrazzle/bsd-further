/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Gets
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
public import OAI.NumberTheory.RankCircuits.Aero.Raw
public import OAI.NumberTheory.RankCircuits.Virtual.Logic
public import OAI.NumberTheory.RankCircuits.World

/-! # Spectral worlds seen in the limit of legacy configurations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Spectrum Momentum
open Filter Topology MeasureTheory

variable {S : Scene} {p : Nat.Primes}
variable {K : Type} [Field K]
variable {Ω α : Type}

-- Legacy receipt.
def raw (v : K →+* Cp p) (c : Config S K Ω) : Ledger S p Ω :=
  pack fun i => (Aero.Inner.fin v).raw i.pf c

variable [Finite Ω]

/-- World seen in the limit in bare legacy configurations. -/
structure SeesWorst
    (v : K →+* Cp p)
    {J : Type*} (l : Filter J) (c : J → Config S K Ω)
    (port : Ω → α) (w : World S p α)
    : Prop where
  valid : ∀ᶠ j in l, (c j).Valid ∧ (c j).Holds 0 port
  conv (z : Word S (Cp p) α)
    : Tendsto (fun j => Virtual.worst v (c j) 0 0 (z.map port)) l (𝓝 (w.N z))

end OAI.NumberTheory.BSD.RADCOM.Dusk
