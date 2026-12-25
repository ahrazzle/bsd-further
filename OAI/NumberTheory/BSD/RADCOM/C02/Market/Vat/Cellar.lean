/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Brew
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Basket
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Chipped
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Render

/-!
# Config-cost assembly

Providers for the pressure backend's input: cost and spectral data
at the same TPM table and lift.

-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg

variable {K : Type} [Field K] [NumberField K]
variable {D : Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+}

section
variable (T : TPM.Table B u)

def system : Costs D.S K where
  cost := retail T
  prod v _ _ hx hy := Retail.prod T v hx hy
  pull v _ hx e := Retail.pull T v hx e
  mono := Retail.mono T
  free v _ hx _ _ _ h := Retail.free T v hx h
  shift := Retail.shift T
  convex v _ _ _ hx hy _ ht hz := Retail.convex T v hx hy ht hz
  diag v _ _ _ a := Retail.diag T v a
  copy hv _ hx a _ _ hs hr _ _ h := Retail.copy T hv hx a hs hr h
  held_sensor hv _ hx _ hz h := Retail.held_sensor T hv hx hz h
  play_zero hv _ hx q := Retail.play_zero T hv hx q
  scale := Retail.scale T
  arch_held hx _ hz h _ _ hb := Retail.arch_held T hx hz h hb
  fees := fees standard
  fin_le := Retail.fin_le T
  arch_le := Retail.arch_le T
  pf := Retail.pf T
  cert hd c _ hε := Retail.cert T hd c hε

def complete (l : Lift B u) (hl : l.Good) : Brew T l where
  C := system T
  engine p v := EngineCell.pool _ ⟨p,v⟩ (T.mean (.fin ⟨p,v⟩)) (fun _ _ => rfl)
  charge σ q := ⟨Allowance.cap σ q, fun hx _ h _ hr => Retail.charge T σ q hx h hr⟩
  render v := emit v
  pull v _ _ _ _ _ _ f := emit_pull v f
  legacy v _ x := emit_legacy v x
  record v _ _ _ _ p := emit_record v p
  submit v d _ _ _ x := emit_submit v d x
  pos v _ _ _ _ hx := emit_pos v hx.good
  holds v _ _ _ _ _ _ _ hf := emit_holds v hf
  zero v _ _ _ _ _ q := emit_zero v q
  price v _ _ _ _ hx := emit_price v hx
  bounded v _ _ _ _ hx := emit_bounded v hx
  avg v _ _ _ _ hx := congrArg (T.mean (.fin v)).avg (funext fun s => at_sample v hl s hx)
  cold v _ _ _ _ hx s := (at_sample v hl s hx).le.trans (Retail.hot T hx s)
  convex v _ _ _ _ _ _ hx hy _ ht hz s := by
    rw [at_sample v hl s hx, at_sample v hl s hy, at_sample v hl s (hz.valid ht hx hy)]
    exact Frost.convex (hotSolid s) hx hy hz ht

end

/-- The finite-place prices of the system are the averages of the sample prices. -/
public theorem realized (T : TPM.Table B u) :
    ∃ C : XCfg.Costs D.S K, ∀ (v : FinPlace K)
      {α : Type} [Finite α] [Nonempty α] (x : XCfg D.S K α),
      C.cost (.fin v) x = (T.mean (.fin v)).avg fun s => (hotRep s).price x :=
  ⟨system T, fun _ _ _ _ _ => rfl⟩

public theorem provide : BrewService :=
  fun T l hl => ⟨complete T l hl⟩

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
