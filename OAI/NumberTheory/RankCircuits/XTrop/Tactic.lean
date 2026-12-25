/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XTrop.Dependency
public import OAI.NumberTheory.RankCircuits.XTrop.Augment
public import OAI.NumberTheory.RankCircuits.XTrop.Adapter
public import OAI.NumberTheory.RankCircuits.Cash.Field
public meta import OAI.NumberTheory.RankCircuits.Trop.Parse
public meta import OAI.NumberTheory.RankCircuits.XTrop.Solve
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.ConfigEval

/-!
Both tactics use the same parser and search. The default for
`trop` skips generating extra factor products and raises the effort limit.
Messages and traces from that search use the name `xtrop`.
-/
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean Meta Elab Tactic

public section

syntax (name := xtropTac)
  &"xtrop" Lean.Parser.Tactic.optConfig (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")?
  (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")?
  : tactic

end

meta section

private def ensure (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "xtrop: got metavariables in {e}"
  return e

private def collectArgs
    (hook : Parse.Hook) (auto : Bool) (goal : Expr) (args : Array Expr)
    : MetaM (Array (Expr × Expr) × Array Expr × Array Expr) := do
  unless ← isProp goal do
    throwError "xtrop: expected proposition"
  let mut facts := #[]
  let mut hints := #[]
  let mut hintTypes := #[]
  for a in args do
    let a ← ensure (← hook.arg (← ensure a))
    let k ← ensure (← inferType a)
    if ← isProp k then
      facts := facts.push (k, a)
    else
      hints := hints.push a
      hintTypes := hintTypes.push k
  if auto then
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        let t ← instantiateMVars d.type
        if !t.hasExprMVar && (← isProp t) then
          facts := facts.push (t, d.toExpr)
  return (facts, hints, hintTypes)

private def finishMeta (check : Bool) (goal : Expr) (runSolve : Expr → MetaM Expr)
    : MetaM Expr := do
  let goal ← ensure goal
  let proof ← withNewMCtxDepth (runSolve goal)
  let mctx ← getMCtx
  if (proof.findLevelMVar? fun u => (mctx.findLevelDecl? u).isNone).isSome then
    throwError "xtrop: unresolved level metavariables"
  if check then
    Meta.check proof
    unless ← isDefEq (← inferType proof) goal do
      throwError "xtrop: invalid proof type"
  return proof

private declare_config_elab elabConfig Config

private def solve
    (hook : Hook) (cfg : Flags) (auto : Bool) (goal : Expr) (type? : Option Expr)
    (args : Array Expr)
    : MetaM Expr := do
  let (facts, hints, hintTypes) ← collectArgs hook.toHook auto goal args
  let f? ←
    if let some k := type? then
      Parse.field? (← ensure k)
    else
      inferField? cfg hintTypes (goal :: facts.toList.map Prod.fst)
  let some f := f?
    | throwError "xtrop: could not infer a linearly ordered field; try `over K`"
  let neg := mkFVar (← mkFreshFVarId)
  let (s, hs) ← Parse.scan f cfg hook goal neg facts hints
  let some pr ← X.refute s hs cfg.tier cfg.pairs cfg.effort
    | throwError "xtrop: failed to find contradiction"
  let pr := Lean.ShareCommon.shareCommon pr
  let proof := lam #[mkNot goal] (pr.abstract #[neg])
  unless ← processPostponed false do
    throwError "xtrop: unresolved universe constraints"
  ensure (mkApp2 (mkConst ``Classical.byContradiction) goal proof)

/--
Meta entry point for `xtrop`. Arguments should be
fully elaborated (local context also preferably metavariable-free).
Custom hooks must respect parser invariants including the chosen field.
-/
public def proveMeta
    (hook : Hook) (config : Config) (auto : Bool) (goal : Expr) (k : Option Expr)
    (args : Array Expr)
    (toUnfold : NameSet := {})
    : MetaM Expr :=
  finishMeta config.check goal (solve hook ⟨config, toUnfold⟩ auto · k args)

private def evalCore (hook : Hook) (config : Config) (auto : Bool)
    (k : Option (TSyntax `term)) (args : Array (TSyntax `term)) (ds : Array Ident) :
    TacticM Unit := do
  let g ← getMainGoal
  let k ← k.mapM (fun t => Term.withSynthesize (Term.elabType t))
  let args ← args.mapM (fun t => elabTerm t none)
  g.checkNotAssigned `xtrop
  let us ← Cash.resolveUnfold ds
  let proof ← proveMeta hook config auto (← g.getType) k args us
  g.assign proof
  replaceMainGoal []

public def evalXTropWith (hook : Hook) : Tactic := fun stx =>
  withMainContext do
    let `(tactic| xtrop $cfg:optConfig $[over $k]? $[only%$onlyTk]?
        $[[$args,*]]? $[unfold [$ds,*]]?) :=
        stx
      | throwUnsupportedSyntax
    evalCore hook (← elabConfig cfg) onlyTk.isNone k
      (args.map (·.getElems) |>.getD #[]) (ds.map (·.getElems) |>.getD #[])

@[tactic xtropTac]
public def evalXTrop : Tactic := evalXTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic.X

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean Elab Tactic

public section

/--
Prove an ordered field or asymptotic claim from the hypotheses and the given facts and
term hints; with `only`, from the given facts alone. Takes the options of `xtrop`.
-/
syntax (name := tropTac)
  "trop" Lean.Parser.Tactic.optConfig (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")?
  (" [" term,* "]")?
  : tactic

end

public meta section

/-- The options of `trop`, for tactics that call the solver directly. -/
structure Config extends X.Config where
  tier := some 0
  effort := 1000000

private declare_config_elab elabTropConfig Config

/-- Run `trop` with a derived tactic’s parser hooks. Explicit options override `Config`. -/
def evalTropWith (hook : Parse.Hook) : Tactic := fun stx => withMainContext do
  let `(tactic| trop $cfg:optConfig $[over $k]? $[only%$onlyTk]? $[[$args,*]]?) := stx
    | throwUnsupportedSyntax
  let config ← elabTropConfig cfg
  X.evalCore { toHook := hook } config.toConfig onlyTk.isNone k
    (args.map (·.getElems) |>.getD #[]) #[]

@[tactic tropTac]
def evalTrop : Tactic := evalTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic
