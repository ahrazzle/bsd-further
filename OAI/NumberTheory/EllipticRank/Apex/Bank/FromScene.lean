/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.API
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cellar
import OAI.NumberTheory.EllipticRank.Apex.Bank.Earn
import OAI.NumberTheory.EllipticRank.Apex.Burn.Hot

public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner

open OAI.NumberTheory.BSD.RADCOM Rostrum.Winery

/-- Build costs with Bank arenas at every finite place. -/
theorem from_table {K : Type} [Field K] [NumberField K]
    {D : Rostrum.Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+} (T : TPM.Table B u) :
    ∃ C : XCfg.Costs D.S K, ∀ (p : Nat.Primes) (v : FinEmb K p),
      ∃ R : XArena C v, Bank R := by
  obtain ⟨C, agree⟩ := realized T
  refine ⟨C, fun p v => ?_⟩
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  let O := EngineCell.pool C ⟨p,v⟩ (T.mean (.fin ⟨p,v⟩)) (fun c _ => agree ⟨p,v⟩ c)
  exact ⟨_,pool_bank O (fun i => hydro (fin v) _ (hotSolid i) hd)⟩

end OAI.NumberTheory.EllipticRank.Apex
