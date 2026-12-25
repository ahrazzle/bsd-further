/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.InternalLaw

public meta section
namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab
namespace LegalMeta


/-!
# Legality automation

Rules are indexed by the head of the point expression. A rule `Legal f` is brought to the form
`Plot (fun i => f (x i) ..)` with `Plot.app`, unified with the goal, and its premises are solved
recursively. The first rule that unifies is final, there is no backtracking.
-/

initialize registerTraceClass `NSA.legal

def isLegal (t : Expr) : Bool := t.isAppOfArity ``Legal 4
def isPlot (t : Expr) : Bool := t.isAppOfArity ``Plot 5

/-- Head of an expression, as an index: a constant, a variable, or `∀`. -/
def getKey? (e : Expr) : Option Expr :=
  match e.getAppFn.consumeMData with
  | .const n _ => some (mkConst n)
  | .forallE .. => some (.bvar 0)
  | e => if e.isFVar then some e else none

structure Rule where
  proof : Expr
  /-- Number of arguments of the head in the conclusion. -/
  arity : Nat
  /-- Number of `λ` binders in the conclusion, for `Legal`. -/
  binders : Nat := 0
  priority : Nat := 0
  deriving Inhabited

abbrev Rules := PersistentHashMap Expr (List Rule)

def rule? (proof type : Expr) (priority := 0) : Option (Expr × Rule) := do
  let t := type.getForallBody.consumeMData
  guard (isLegal t || isPlot t)
  let f := t.appArg!.consumeMData
  let b := if isPlot t && !f.isLambda then mkApp f (.bvar 0) else f.getLambdaBody.consumeMData
  let binders := if isLegal t then f.getNumHeadLambdas else 0
  return (← getKey? b, { proof, arity := b.getAppNumArgs, binders, priority })

def insertRule (s : Rules) (k : Expr) (r : Rule) : Rules :=
  let (higher, lower) := ((s.find? k).getD []).span (·.priority > r.priority)
  s.insert k (higher ++ r :: lower)

initialize ext : SimpleScopedEnvExtension (Expr × Rule) Rules ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun s (k, r) => insertRule s k r }

initialize registerBuiltinAttribute {
  name := `legal
  descr := "rule for the legal tactic"
  add := fun n stx k => do
    ensureAttrDeclIsPublic `legal n k
    let some r := rule? (mkConst n) (← getConstInfo n).type (← Attribute.Builtin.getPrio stx) |
      throwError "expected legality rule (result Legal or Plot with fixed head)"
    ext.add r k
}

structure Frame where
  rules : Rules := {}
  /-- Proofs by probe and point expression. A `none` entry marks a goal being solved. -/
  cache : Std.HashMap (Expr × Expr) (Option Expr) := {}

abbrev M := StateT Frame MetaM

/-- Use a hypothesis as a rule. A plot is also a legal function on its probe. -/
def addHyp (h : Expr) : M Unit := do
  let add (h : Expr) : M Unit := do
    if let some (k, r) := rule? h (← instantiateMVars (← inferType h)) then
      modify fun s => { s with rules := insertRule s.rules k r }
  if isPlot (← instantiateMVars (← inferType h)) then
    if let some h ← liftM (m := MetaM) <| observing? (mkAppM ``Plot.asLegal #[h]) then add h
  add h

def expect (goal pf : Expr) : MetaM Unit := do
  let ty ← inferType pf
  unless ← isDefEq ty goal do
    throwError "legality type mismatch:{indentExpr ty}\nexpected:{indentExpr goal}"

/-- Point expression as body in a lambda, index has de Bruijn index 0. -/
partial def betaHead (e : Expr) : MetaM Expr := withIncRecDepth do
  let f := e.consumeMData.headBeta
  if f != e then betaHead f
  else
    let hd := f.getAppFn
    if hd.isMData then betaHead (mkAppN hd.consumeMData f.getAppArgs)
    else if let .letE _ _ v b _ := hd then betaHead (mkAppN (b.instantiate1 v) f.getAppArgs)
    else return f

def idxType (i : Expr) : Expr :=
  mkApp (mkConst ``Obj.El [Level.zero.succ.succ.succ]) (mkApp (mkConst ``Probe.obj) i)

def fam (i body : Expr) : Expr := mkLambda `i .default (idxType i) body

/-- Instantiate, requiring all solver-created metavariables resolved. -/
def freeze (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if ← hasAssignableMVar e then
    throwError "unresolved parameters during legality:{indentExpr e}"
  return e

def mapBody (i b : Expr) (f : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `i (idxType i) fun x => return (← f (b.instantiate1 x)).abstract #[x]

/-- Expose the head of a point expression, with projections written as functions. -/
def canon (i b : Expr) : MetaM Expr := do
  let b ← betaHead b
  if b.getAppFn.isProj then mapBody i b (Grind.foldProjs ·) else return b

/-- Unify point expressions, arguments in syntactic order so that types are known first. -/
def unifyArgs (p t : Expr) : MetaM Bool := do
  unless p.getAppNumArgs == t.getAppNumArgs do return false
  for a in p.getAppArgs, b in t.getAppArgs do
    unless ← isDefEq a b do return false
  isDefEq p.getAppFn t.getAppFn

/-- Apply `h` to a plot goal with point expression `body`. The conclusion of `h` has `binders`
`λ` binders to be filled, and `body` has `extra` more arguments than it.
Return the proof and its open premises. -/
def apply? (goal body h : Expr) (binders extra : Nat) : MetaM (Option (Expr × Array Expr)) :=
  commitWhenSome? <| withReducibleAndInstances do
    let i := goal.getArg! 0
    let (ps, _, t) ← forallMetaTelescope (← instantiateMVars (← inferType h))
    let t := t.consumeMData
    if isPlot t then unless ← isDefEq (t.getArg! 0) i do return none
    -- Open the binders with families over the probe.
    let mut pat := if isPlot t then mkApp t.appArg! (.bvar 0) else t.appArg!
    let mut xs := #[]
    for _ in [0:binders] do
      let .lam _ d b _ := pat.consumeMData | return none
      let x ← mkFreshExprMVar (mkForall `i .default (idxType i) d)
      pat := b.instantiate1 (mkApp x (.bvar 0))
      xs := xs.push x
    let concl := pat
    let ok ← withLocalDeclD `i (idxType i) fun x => do
      let p ← betaHead (concl.instantiate1 x)
      if p.getAppFn.isMVar then withDefault <| isDefEq t goal
      else unifyArgs p ((body.getBoundedAppFn extra).instantiate1 x)
    unless ok do return none
    -- A rule such as `Legal (fun (I : Obj) [Testable I] => @op I)` may need an instance.
    for p in ps ++ xs do
      unless ← p.mvarId!.isAssigned do
        let t ← instantiateMVars (← inferType p)
        if (← isClass? t).isSome then
          let .some inst ← trySynthInstance t |
            trace[NSA.legal] "instance not found ({h}):{indentExpr t}"
            return none
          unless ← isDefEq p inst do return none
    -- An unused binder leaves no family to pass to Plot.app. Try the next rule.
    if ← xs.anyM (fun x => return !(← x.mvarId!.isAssigned)) then return none
    -- Apply `h` to the families and to the remaining arguments.
    let mut pf ← instantiateMVars (mkAppN h ps)
    let mut premises := ps
    if isLegal t then pf := mkApp pf i
    for x in xs ++ (body.getAppArgs.extract (body.getAppNumArgs - extra)).map (fam i) do
      let app := mkApp (← mkAppM ``Plot.app #[pf]) (← instantiateMVars x)
      let q ← mkFreshExprMVar (← inferType app).bindingDomain!
      pf := mkApp app q
      premises := premises.push q
    premises ← premises.filterM fun p => return !(← p.mvarId!.isAssigned)
    if ← premises.anyM (fun p => return !(← isProp (← inferType p))) then return none
    return some (pf, premises)

/-- Constants of a type with `AllLegal`. -/
def constant? (goal x : Expr) : MetaM (Option Expr) := observing? do
  let t ← inferType x
  let t := (← TransferMeta.internalDataType? t).elim t (·.type)
  let pf := mkApp (← mkAppOptM ``legal_auto #[t, none, none, none, x]) (goal.getArg! 0)
  expect goal pf
  return pf

/-- Apply a rule and solve its premises by `solve`. -/
def use? (solve : Expr → M Expr) (goal body h : Expr) (binders extra : Nat := 0) :
    M (Option Expr) := do
  let some (pf, ps) ← apply? goal body h binders extra | return none
  trace[NSA.legal] "rule {h}"
  for p in ps do
    unless ← p.mvarId!.isAssigned do p.mvarId!.assign (← solve (← freeze (← inferType p)))
  return some (← freeze pf)

/-- Solve a goal under its binders, with them as further rules. -/
def underBinders (solve : Expr → M Expr) (goal : Expr) : M Expr := do
  let goal ← if isLegal goal then pure ((← delta? goal).getD goal) else pure goal
  forallTelescope goal fun xs b s => do
    let (pf, _) ← (do xs.forM addHyp; solve b : M Expr) s
    return (← mkLambdaFVars xs pf, s)

mutual

/-- Solve a premise: a legality goal under binders, or a hypothesis. -/
partial def run (goal : Expr) : M Expr := fun s => withIncRecDepth <|
    withTraceNode `NSA.legal (fun _ => return m!"{goal}") (go s)
where
  go : M Expr := do
    Core.checkSystem "legal"
    let goal := (← instantiateMVars goal).consumeMData
    if isPlot goal then
      let i := goal.getArg! 0
      let body ← canon i (mkApp goal.appArg! (.bvar 0))
      let key := (i, body)
      if let some cached := (← get).cache[key]? then
        let some pf := cached | throwError "cycle in legality rules:{indentExpr goal}"
        expect goal pf
        return pf
      modify fun s => { s with cache := s.cache.insert key none }
      let pf ← solvePlot (mkApp goal.appFn! (fam i body)) i body
      expect goal pf
      modify fun s => { s with cache := s.cache.insert key (some pf) }
      return pf
    let t := goal.getForallBody.consumeMData
    if isLegal t || isPlot t then return ← underBinders run goal
    let some h ← findLocalDeclWithType? goal | throwError "no hypothesis:{indentExpr goal}"
    return mkFVar h

/-- Solve a plot goal with point expression `body`: trivial cases, rules, then unfolding. -/
partial def solvePlot (goal i body : Expr) : M Expr := do
  if body == .bvar 0 then return mkApp (mkConst ``plot_id) i
  if goal.getAppFn.constLevels!.head!.normalize.isZero then
    return mkApp3 (mkConst ``plot_proof) i (goal.getArg! 1) goal.appArg!
  if !body.hasLooseBVars then
    if let some pf ← constant? goal body then return pf
  let n := body.getAppNumArgs
  let mut eta := body.isLambda
  if let some k := getKey? body then
    let find (s : Rules) := (s.find? k).getD []
    let env ← getEnv
    for r in find (← get).rules ++ find (ext.getState env) do
      if let .const c _ := r.proof then
        unless env.contains c do continue
      if r.arity > n then eta := true
      else
        let h ← if let .const c _ := r.proof then mkConstWithFreshMVarLevels c else pure r.proof
        if let some pf ← use? run goal body h r.binders (n - r.arity) then return pf
  if eta then
    if let some pf ← use? run goal body (← mkConstWithFreshMVarLevels ``plot_fun) then return pf
  let t ← canon i <| ← mapBody i body fun e => do
    if let some d ← TransferMeta.unfolded? e then return d
    TransferMeta.weak e
  if t == body then throwError "no legality rule for:{indentExpr goal}"
  run (mkApp goal.appFn! (fam i t))

end

def prove (goal : Expr) : MetaM Expr := withNewMCtxDepth do
  let goal := goal.consumeMData
  unless isLegal goal || isPlot goal do throwError "expected Legal or Plot:{indentExpr goal}"
  let go : M Expr := do
    for d in ← getLCtx do
      unless d.isImplementationDetail do addHyp d.toExpr
    run goal
  let (pf, _) ← go {}
  let pf ← freeze pf
  TransferMeta.validate pf
  expect goal pf
  return pf

end LegalMeta

/-- Prove legality by registered rules. Use `set_option trace.NSA.legal true`
to see rule applications. -/
scoped elab &"legal" : tactic => Elab.Tactic.liftMetaFinishingTactic fun g => do
  g.assign (← LegalMeta.prove (← instantiateMVars (← g.getType)))

namespace LegalMeta

def mkPlot (i f : Expr) : MetaM Expr :=
  mkAppOptM ``Plot #[some i, none, none, none, some f]

/-- Build flat premise: at a single probe, introduce n plots. -/
def flat (i : Expr) (body : Expr) (n : Nat) : MetaM Expr :=
  match n with
  | 0 => mkPlot i (fam i body)
  | n+1 => withIncRecDepth do
    let dom ← mapBody i body fun e => do
      let .forallE _ d .. ← whnf (← inferType e) | throwError "too many legal_intro variables"
      return d
    withLocalDeclD `x (mkForall `i .default (idxType i) dom) fun x => do
      let hx ← mkPlot i x
      let b ← betaHead (mkApp body (mkApp x (.bvar 0)))
      mkForallFVars #[x] (mkForall `hx .default hx (← flat i b n))

/-- Prove a nested goal from the flat premise `h`, introducing `n` plots. -/
def nest (h : Expr) (n : Nat) (goal : Expr) : M Expr := do
  let body ← betaHead (mkApp goal.appArg! (.bvar 0))
  let pf? ← match n with
    | 0 => use? run goal body h
    | n + 1 => use? (underBinders (nest h n)) goal body (← mkConstWithFreshMVarLevels ``plot_fun)
  pf?.getDM (throwError "cannot introduce plots for{indentExpr goal}")

def legalIntro (g : MVarId) (names : Array Name) : MetaM MVarId := g.withContext do
  unless names.size % 2 == 1 do throwError "give probe name and pairs of names"
  let n := names.size / 2
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  unless isLegal goal do throwError "expected Legal"
  let (rule, premise) ← withNewMCtxDepth do
    let premise ← freeze <| ← withLocalDeclD `I (mkConst ``Probe) fun i => do
      mkForallFVars #[i] (← flat i goal.appArg! n)
    let rule ← withLocalDeclD `h premise fun h => do
      mkLambdaFVars #[h] (← (underBinders (nest h n) goal).run' {})
    let rule ← freeze rule
    TransferMeta.validate rule
    return (rule, premise)
  let x ← mkFreshExprSyntheticOpaqueMVar premise (← g.getTag)
  g.assign (mkApp rule x)
  return (← x.mvarId!.introN names.size names.toList).2

end LegalMeta

/-- To prove legality, introduce plots on a probe. Give the name of the probe,
and names for variables and plot hypotheses (two names per variable). -/
scoped elab &"legal_intro" ns:(ppSpace colGt ident)+ : tactic =>
  Elab.Tactic.liftMetaTactic fun g => return [← LegalMeta.legalIntro g (ns.map (·.getId))]

end OAI.NumberTheory.RankCircuits.NSA
