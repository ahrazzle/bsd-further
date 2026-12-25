/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Housing.MCash.Triangle
public meta import OAI.NumberTheory.EllipticRank.Housing.MCash.Solve

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
open Lean Meta Proof Parse

structure Config extends Settings where
  zeta : Bool := true
  expand : Nat := 8
  checkProof : Bool := false

declare_config_elab elabConfig Config
def proveMeta
    (goal : Expr)
    (cfg : Config := {}) (extras : Array Expr := #[]) (useHyps : Bool := true)
    (toUnfold : NameSet := {}) (field? : Option Expr := none)
    : MetaM Expr :=
  proveWith "mcash" cfg.zeta cfg.expand cfg.checkProof
    (fun t w st s => run t w st s cfg.toSettings)
    goal extras useHyps toUnfold field?

open Elab Tactic
open Lean.Parser.Tactic

/-- Magnitude profile of lcash; syntax as there. -/
syntax (name := tacticMCash)
  &"mcash" optConfig (&" only")? (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")?
  (colGt &" over " term:max)?
  : tactic

elab_rules : tactic
  | `(tactic| mcash $c:optConfig $[only%$o]? $[[$ts,*]]?
              $[unfold [$ds,*]]? $[over $k]?) =>
    closeMainGoalUsing ``tacticMCash fun goal _ => do
      let cfg ← elabConfig c
      let extras ← (ts.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
      let field? ← k.mapM fun t => Term.withSynthesize (Term.elabType t)
      let un ← resolveUnfold (ds.map (·.getElems) |>.getD #[])
      proveMeta (← instantiateMVars goal) cfg (← extras.mapM instantiateMVars) o.isNone un
        (← field?.mapM instantiateMVars)

end OAI.NumberTheory.RankCircuits.Cash.L.Magnitude
