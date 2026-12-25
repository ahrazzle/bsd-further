/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XTrop.Adapter
public import OAI.NumberTheory.RankCircuits.Cash.Field
public meta import OAI.NumberTheory.RankCircuits.Cash.Frontend
public meta import OAI.NumberTheory.RankCircuits.XTrop.Label
public meta import OAI.NumberTheory.RankCircuits.Trop.Attr
public meta import OAI.NumberTheory.RankCircuits.Trop.Dag
public meta import OAI.NumberTheory.RankCircuits.Trop.Canon
public meta import OAI.NumberTheory.RankCircuits.Trop.NatChain

/-!
Surface language parser. We use canonicalization on atomic field terms and
an operation DAG keyed by variable ids on composite terms, with checks that
operations match the field structure. The parser also tracks the grid labels,
casts and rewrite rules that feed the shared search.
-/

public meta section

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.Parse

open Lean Meta

structure Config where
  zetaDelta : Bool := false
  canon : Bool := true
  canonProp : Bool := false
  canonDepth : Nat := 4
  triggers : Bool := true
  maxRounds : Nat := 4

def stepHead? (zeta : Bool) (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFn with
  | .mdata _ g => return some (mkAppN g e.getAppArgs)
  | .letE _ _ val body _ => return some (mkAppN (body.instantiate1 val) e.getAppArgs)
  | .lam .. => return if e.isApp then some e.headBeta else none
  | .fvar id =>
    if zeta then
      if let some v := (← id.getDecl).value? then
        let v ← instantiateMVars v
        if !v.hasExprMVar then return some (mkAppN v e.getAppArgs)
    return none
  | _ => return none

def step? (cfg : Config) (e : Expr) : MetaM (Option Expr) := do
  if let some r ← stepHead? cfg.zetaDelta e then return some r
  match e.getAppFn with
  | .const n _ =>
    if [``Growth.Much, ``Growth.AlmostEq, ``Growth.AlmostLE, ``Ne].contains n
        || (unfolds.getState (← getEnv)).contains n then
      withTransparency .all <| unfoldDefinition? e
    else
      if [``LE.le, ``GE.ge, ``LT.lt, ``GT.gt].contains n && e.getAppNumArgs == 4 then
        if let some k := (e.getArg! 0).getAppFn.constName? then
          if orderUnfold.hasTag (← getEnv) k then
            let r ← withReducibleAndInstances (whnf e)
            if r != e then return some r
      return none
  | _ => return none

/-- Try to synthesize a field context. -/
def field? (type : Expr) : MetaM (Option FieldCtx) := do
  let some u ← getDecLevel? type
    | return none
  let .some field ← trySynthInstance (mkApp (mkConst ``Field [u]) type)
    | return none
  let .some order ← trySynthInstance (mkApp (mkConst ``LinearOrder [u]) type)
    | return none
  -- Require compatibility with these specific field/order instances.
  let strictTy := mkApp3 (mkConst ``Op.Strict [u]) type field order
  let some expanded ← unfoldDefinition? strictTy
    | return none
  let .some strict ← trySynthInstance expanded
    | return none
  return some (.mkKit u type field order strict)

inductive Form where
  | un (p : Expr)
  | and (p q : Expr)
  | or (p q : Expr)
  | imp (p q : Expr)
  | iff (p q : Expr)
  | tt
  | ff
  | eq (type x y : Expr)
  | order (type : Expr) (strict flip : Bool) (op : Name) (x y : Expr)
  | cmp (type g x y : Expr)
  | atom

def form (e : Expr) : MetaM Form := do
  if let .forallE _ p q _ := e then
    if !q.hasLooseBVars && (← isProp p) then return .imp p q
    return .atom
  return match_expr e with
    | Not p => .un p
    | And p q => .and p q
    | Or p q => .or p q
    | Iff p q => .iff p q
    | True => .tt
    | False => .ff
    | Eq k x y => .eq k x y
    | LE.le k _ x y => .order k false false ``Op.le x y
    | LT.lt k _ x y => .order k true false ``Op.lt x y
    | GE.ge k _ x y => .order k false true ``Op.ge x y
    | GT.gt k _ x y => .order k true true ``Op.gt x y
    | Growth.Grow k _ _ g x y => .cmp k g x y
    | _ => .atom

/--
Guess the carrier from goals/hypotheses in order. `step` exposes the
head of a proposition; `field` synthesizes a field context for a type.
-/
partial def inferField?
    (props : List Expr)
    (step : Expr → MetaM (Option Expr))
    (field : Expr → MetaM (Option FieldCtx))
    : MetaM (Option FieldCtx) :=
  go props {} {}
where
  go (props : List Expr) (seen tried : Std.HashSet Expr) : MetaM (Option FieldCtx) := do
    Lean.Core.checkSystem "xtrop"
    let e :: rest := props
      | return none
    if seen.contains e then return ← go rest seen tried
    let seen := seen.insert e
    if let some e' ← step e then return ← go (e' :: rest) seen tried
    match ← form e with
    | .un p => go (p :: rest) seen tried
    | .and p q | .or p q | .iff p q => go (p :: q :: rest) seen tried
    | .imp p q => go (q :: p :: rest) seen tried
    | .eq k .. | .order k .. | .cmp k .. =>
      if ! tried.contains k then
        if let some f ← field k then return some f
      go rest seen (tried.insert k)
    | _ => go rest seen tried

structure PropStep where
  rhs : Expr
  iffProof : Expr
  facts : List (Expr × Expr) := []

structure ScalarHookResult where
  /-- Optional new defeq input. -/
  step? : Option Expr := none
  /-- Expressions for additional trigger matches. -/
  pend : List Expr := []

/-- Hooks for derived tactics; e.g., residue-field comparisons. -/
structure Hook where
  prop : Config → Expr → MetaM (Option PropStep) := fun _ _ => pure none
  scalar : Config → Expr → MetaM ScalarHookResult := fun _ _ => pure {}
  /-- Adapt argument terms before solving. -/
  arg : Expr → MetaM Expr := pure

end OAI.NumberTheory.RankCircuits.Tropic.Parse

namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean Meta

structure Config extends parsing : Parse.Config where
  cash : Bool := false
  grids : Bool := true
  integers : Bool := false
  tier : Option Nat := none
  effort : Nat := 300000
  pairs : Nat := 600
  powLimit : Nat := 6
  check : Bool := false

structure Hook extends Parse.Hook where
  setup : FieldCtx → Label.Setup := Label.Setup.std
  seed : Expr → MetaM (Label.Seed Expr) := fun _ => pure {}

structure Flags extends Config where
  toUnfold : NameSet := {}

private def explicit? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  if flags.toUnfold.isEmpty then return none
  match e.getAppFn with
  | .const n _ =>
    if flags.toUnfold.contains n then
      withTransparency .all (delta? e)
    else
      return none
  | .fvar id =>
    if flags.toUnfold.contains id.name then
      if let some v := (← id.getDecl).value? then
        let v ← instantiateMVars v
        if !v.hasExprMVar then return some (mkAppN v e.getAppArgs)
    return none
  | _ => return none

private def step? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  let t := e.cleanupAnnotations
  if t != e then return some t
  if let some t ← Parse.step? flags.parsing e then return some t
  explicit? flags e

private def field? (cfg : Flags) (k : Expr) : MetaM (Option FieldCtx) := do
  if cfg.cash then
    if let some l ← Cash.preferred? k then
      if let some f ← Parse.field? l then return some f
  Parse.field? k

/-- Guess the carrier from hint types, then goals/hypotheses in order. -/
def inferField? (cfg : Flags) (hintTypes : Array Expr) (props : List Expr)
    : MetaM (Option FieldCtx) := do
  for k in hintTypes do
    if let some f ← field? cfg k then return some f
  if let some f ← Parse.inferField? props (step? cfg) (field? cfg) then return some f
  if cfg.cash then Parse.field? (mkConst ``Rat) else return none

end OAI.NumberTheory.RankCircuits.Tropic.X

namespace OAI.NumberTheory.RankCircuits.Tropic.Parse

open Lean Meta

structure Context where
  f : FieldCtx
  flags : X.Flags
  hook : X.Hook
  setup : X.Label.Setup
  base : Cash.Base

inductive Pending where
  | trigger (e : Expr) (f : Name) (ns : Array Name)
  | rules (e : Expr) (rs : List Cash.Rule)

structure State where
  dag : Dag.State
  chain : NatChain.Calls := {}
  parsed : Std.HashMap Expr Lit := {}
  known : Std.HashMap Expr Var := {}
  atoms : Std.HashMap Expr Var := {}
  checks : Std.HashMap (Expr × Expr) Bool := {}
  pending : Array Pending := #[]
  labels : X.Label.Data := {}
  lifts : Std.HashMap Expr (Option X.Adapter) := {}
  extra : Std.HashMap Nat Dag.Recipe := {}
  hints : X.Ks := {}

abbrev M := ReaderT Context (StateRefT State Canon.M)

def dag (t : Dag.M α) : M α :=
  modifyGet fun s =>
    let (x, d) := t.run s.dag
    (x, { s with dag := d })

private def input (t : Input.M α) : M α := dag (Dag.input t)

def checkEq (x y : Expr) (mode : TransparencyMode := .instances) : M Bool := do
  if x == y then return true
  -- cache used with one mode per task
  if let some b := (← get).checks[(x, y)]? then return b
  let b ← withTransparency mode (isDefEq x y)
  modify fun s => { s with checks := s.checks.insert (x, y) b }
  return b

def fn (n : Name) : M Expr := return (← read).f.fn n

private def checkK (x : Expr) : M Bool := do checkEq x (← read).f.type

def pushPending (p : Pending) : M Unit := modify fun s => { s with pending := s.pending.push p }

private def pend (e : Expr) : M Unit := do
  if (← read).flags.parsing.triggers then
    if let some f := e.getAppFn.constName? then
      if let some ns := (triggers.getState (← getEnv)).find? f then
        pushPending (.trigger e f ns)

private def canonical (e : Expr) (isProp := false) : M Expr := do
  let c := (← read).flags.parsing
  if (if isProp then c.canonProp else c.canon) then
    liftM <| Canon.canon c.zetaDelta isProp c.canonDepth e
  else
    return e

private def atomic (e : Expr) : M Var := do
  let key ← canonical e
  if let some v := (← get).atoms[key]? then return v
  let v ← dag (Dag.fresh e)
  modify fun s => { s with atoms := s.atoms.insert key v }
  return v

/-- Read a literal natural number without evaluating large closed expressions. -/
def readNatLit?
    {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    (e : Expr)
    (eq : Expr → Expr → m Bool := fun a b => liftM (withTransparency .default (isDefEq a b)))
    : m (Option Nat) := do
  if e.isConstOf ``Nat.zero then return some 0
  let some n ← getNatValue? e
    | return none
  if ← eq e (mkRawNatLit n) then return some n
  return none

/-- Read a literal integer without evaluating large closed expressions. -/
def readIntLit?
    {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    (e : Expr)
    (eq : Expr → Expr → m Bool := fun a b => liftM (withTransparency .default (isDefEq a b)))
    : m (Option Int) := do
  let some n ← getIntValue? e
    | return none
  let ctor :=
    match n with
    | .ofNat m => mkApp (mkConst ``Int.ofNat) (mkRawNatLit m)
    | .negSucc m => mkApp (mkConst ``Int.negSucc) (mkRawNatLit m)
  if ← eq e ctor then return some n
  return none

private def readNat? (e : Expr) : M (Option Nat) := readNatLit? e (checkEq · · .default)

private def readInt? (e : Expr) : M (Option Int) := readIntLit? e (checkEq · · .default)

def unaryOK (e : Expr) (op : Name) : M Bool := do checkEq e.appFn! (← fn op)
def binaryOK (e : Expr) (op : Name) : M Bool := do checkEq e.appFn!.appFn! (← fn op)

private def modLabels (fn : X.Label.Data → X.Label.Data) : M Unit :=
  modify fun s => { s with labels := fn s.labels }

private def adapter (k : Expr) : M (Option X.Adapter) := do
  unless (← read).flags.cash do return none
  if let some r := (← get).lifts[k]? then return r
  let r ← X.adapter? (← read).f k
  modify fun s => { s with lifts := s.lifts.insert k r }
  return r

private def fallback (recK : Expr → M Var) (e : Expr) : M Var := do
  let flags := (← read).flags
  -- Expose syntax under the outermost operation, for example a cast.
  if flags.cash || !flags.toUnfold.isEmpty then
    if let .app g x := e then
      if let some y ← X.step? flags x then return ← recK (mkApp g y)
  if flags.cash then
    let tr ← Cash.triggers e
    for rule in tr.rw do
      if let some a ← rule.apply? (← read).base e then
        let some (_, _, rhs) := a.type.eq?
          | throwError "xtrop: bad cash rule"
        let v ← recK rhs
        let z ← dag (Dag.fresh e)
        let h := mkApp3 (← fn ``Op.aliasEq) z.e v.e a.pf
        modify fun s => { s with extra := s.extra.insert z.idx (.scale v 1 1 h) }
        return z
    if !tr.facts.isEmpty then pushPending (.rules e tr.facts)
  atomic e

private def natural (recK : Expr → M Var) (e nExpr : Expr) : M Var := do
  let some n ← readNat? nExpr
    | fallback recK e
  if n == 0 then
    if ← checkEq e (← fn ``Op.zero) then dag Dag.zero else fallback recK e
  else if n == 1 then
    if ← checkEq e (← fn ``Op.one) then dag Dag.one else fallback recK e
  else
    let ref := mkApp (← fn ``Op.natural) (mkRawNatLit (n - 2))
    if ← checkEq e ref then dag (Dag.natCast e n) else fallback recK e

private def parsePow (recK : Expr → M Var) (e α β x n : Expr) : M Var := do
  unless ← checkK α do
    return ← fallback recK e
  if ← checkEq β (mkConst ``Nat) then
    if ← binaryOK e ``Op.pow then
      if let some i ← readNat? n then return ← dag (Dag.pow e (← recK x) i)
  else if ← checkEq β (mkConst ``Int) then
    if ← binaryOK e ``Op.zpow then
      if let some i ← readInt? n then return ← dag (Dag.zpow e (← recK x) i)
  fallback recK e

private def parseOp (recK : Expr → M Var) (e : Expr) : M Var := do
  let fb := fallback recK
  let unary name (x : Expr) (op : Expr → Var → Dag.M Var) : M Var := do
    if ← unaryOK e name then dag (op e (← recK x)) else fb e
  let binary name (x y : Expr) (op : Expr → Var → Var → Dag.M Var) : M Var := do
    unless ← binaryOK e name do
      return ← fb e
    let x ← recK x
    let y ← recK y
    let z ← dag (op e x y)
    if name == ``Op.sup then modLabels (·.op z (.max x y))
    if name == ``Op.inf then modLabels (·.op z (.min x y))
    return z
  let hetero name (α β x y : Expr) op : M Var := do
    if (← checkK α) && (← checkK β) then binary name x y op else fb e
  match_expr e with
  | OfNat.ofNat _ n _ => natural recK e n
  | HAdd.hAdd α β _ _ x y => hetero ``Op.add α β x y Dag.add
  | HSub.hSub α β _ _ x y => hetero ``Op.sub α β x y Dag.sub
  | HMul.hMul α β _ _ x y => hetero ``Op.mul α β x y Dag.mul
  | HDiv.hDiv α β _ _ x y => hetero ``Op.div α β x y Dag.div
  | Neg.neg _ _ x => unary ``Op.neg x Dag.neg
  | Inv.inv _ _ x => unary ``Op.inv x Dag.inv
  | abs _ _ _ x =>
    unless ← unaryOK e ``Op.absolute do
      return ← fb e
    let x ← recK x
    let z ← dag (Dag.absolute e x)
    modLabels (·.op z (.abs x))
    return z
  | Add.add _ _ x y => binary ``Op.add x y Dag.add
  | Sub.sub _ _ x y => binary ``Op.sub x y Dag.sub
  | Mul.mul _ _ x y => binary ``Op.mul x y Dag.mul
  | Div.div _ _ x y => binary ``Op.div x y Dag.div
  | Pow.pow α β _ x n => parsePow recK e α β x n
  | Max.max _ _ x y =>
    binary ``Op.sup x y Dag.sup
  | Min.min _ _ x y =>
    binary ``Op.inf x y Dag.inf
  | HPow.hPow α β _ _ x n =>
    parsePow recK e α β x n
  | Nat.cast _ _ n =>
    unless ← unaryOK e ``Op.natCast do
      return ← fb e
    let some i ← readNat? n
      | fb e
    dag (Dag.natCast e i)
  | HSMul.hSMul α β _ _ n x =>
    unless (← checkEq α (mkConst ``Nat)) && (← checkK β) && (← binaryOK e ``Op.nsmul) do
      return ← fb e
    let some i ← readNat? n
      | fb e
    dag (Dag.nsmul e i (← recK x))
  | _ => fb e

private def seed (e : Expr) : M (X.Label.Seed Expr) := do
  let c ← read
  if e.isAppOfArity ``Nat.cast 3 then
    if ← unaryOK e ``Op.natCast then return .ofInt c.setup c.f ``X.G.nat e.appArg!
    return {}
  if e.isAppOfArity ``Int.cast 3 then
    if ← unaryOK e ``X.G.integerCast then return .ofInt c.setup c.f ``X.G.int e.appArg!
    return {}
  c.hook.seed e

private partial def parseK (e : Expr) : M Var := do
  if let some v := (← get).known[e]? then return v
  withIncRecDepth do
    Lean.Core.checkSystem "xtrop"
    pend e
    let v ←
      if let some e' ← X.step? (← read).flags e then
        parseK e'
      else do
        let r ← (← read).hook.scalar (← read).flags.parsing e
        for t in r.pend do
          pend t
        if let some t := r.step? then
          parseK t
        else
          parseOp parseK e
    let c ←
      if (← read).flags.parsing.triggers then
        NatChain.record (← get).chain e
      else
        pure (← get).chain
    modify fun s => { s with known := s.known.insert e v, chain := c }
    if (← read).flags.grids then
      let a ← seed e
      if !a.empty then
        let a ← a.elevate parseK
        modLabels (·.seed v a)
    return v

def iffLink (e : Expr) (l : Lit) (proof : Expr) : M Lit :=
  input do
    let a ← Input.atom e
    Input.iffRule a l proof
    return a

private def ask (x : Var) (pos neg : Bool) : M Unit :=
  modLabels (·.ask x ⟨pos, neg, none⟩)

private def eqLit (e : Expr) (x y : Var) : M Lit := do
  let z ← dag Dag.zero
  if y.idx == z.idx then
    ask x true true
    return x.zero
  if x.idx == z.idx then
    ask y true true
    return ← iffLink e y.zero (mkApp (← fn ``Op.eqZero) y.e)
  let d ← dag (Dag.diff x y)
  ask d true true
  iffLink e d.zero (mkApp2 (← fn ``Op.eqSub) x.e y.e)

private def leLit (e : Expr) (x y : Var) : M Lit := do
  let z ← dag Dag.zero
  if y.idx == z.idx then
    ask x true false
    return x.np
  if x.idx == z.idx then
    ask y false true
    return y.nn
  let d ← dag (Dag.diff x y)
  ask d true false
  iffLink e d.np (mkApp2 (← fn ``Op.leSub) x.e y.e)

private def ordLit (e : Expr) (strict : Bool) (x y : Var) : M Lit := do
  if !strict then return ← leLit e x y
  let l ← leLit (mkApp2 (← fn ``Op.le) y.e x.e) y x
  iffLink e l.flip (mkApp2 (← fn ``Op.ltNot) x.e y.e)

private def parseScale (g : Expr) : M Scale := do
  -- Avoid a cost variable for the default scale 2.
  if g.isAppOfArity ``OfNat.ofNat 3 && (g.getArg! 1).rawNatLit? == some 2 then
    if ← checkEq g (mkApp (← fn ``Op.natural) (mkRawNatLit 0)) then
      pend g
      return (← get).dag.p.unitScale
  input (Input.scaleFor (← parseK g))

def propBin (e p q : Expr) (a b : Lit) (kind : Form) (choices := true) : Input.M Lit := do
  let c ← Input.atom e
  let rule n := mkApp2 (mkConst n) p q
  match kind with
  | .and .. =>
    Input.fact #[c] a (rule ``And.left)
    Input.fact #[c] b (rule ``And.right)
    Input.fact #[a, b] c (rule ``And.intro)
    if choices then Input.choice c.flip #[a.flip, b.flip]
  | .or .. =>
    Input.fact #[a] c (rule ``Or.inl)
    Input.fact #[b] c (rule ``Or.inr)
    Input.fact #[c, a.flip] b (rule ``Op.orElim)
    if choices then Input.choice c #[a, b]
  | .imp .. =>
    Input.fact #[a.flip] c (rule ``Op.impLeft)
    Input.fact #[b] c (rule ``Op.impRight)
    Input.fact #[c, a] b (rule ``Op.impApp)
    if choices then Input.choice c #[a.flip, b]
  | _ => -- iff
    Input.fact #[c, a] b (rule ``Iff.mp)
    Input.fact #[c, b] a (rule ``Iff.mpr)
    Input.fact #[a, b] c (rule ``Op.iffPos)
    Input.fact #[a.flip, b.flip] c (rule ``Op.iffNeg)
    if choices then
      Input.choice c #[a, a.flip]
      Input.choice c.flip #[a, a.flip]
  return c

private inductive Via
  | eq
  | weak
  | strict

private def liftComparison (e : Expr) (a : X.Adapter) (x y : Expr) (how : Via) : M Lit := do
  let f := (← read).f
  let xx ← parseK (mkApp a.send x)
  let yy ← parseK (mkApp a.send y)
  let d ← dag (Dag.diff xx yy)
  let mk n := mkApp2 (a.ap f n) x y
  let both := if let .eq := how then true else false
  let gap := if a.discrete then some (mkApp (mk ``X.Map.gap) Cash.rflTrue) else none
  modLabels (·.ask d ⟨true, both, gap⟩)
  match how with
  | .eq => iffLink e d.zero (mk ``X.Map.eq)
  | .weak => iffLink e d.np (mk ``X.Map.weak)
  | .strict => iffLink e d.np.flip (mk ``X.Map.strict)

private def parseForm (recP : Expr → M Lit) (e : Expr) : M Lit := do
  let atomic : M Lit := do
    let key ← canonical e true
    if let some l := (← get).parsed[key]? then return l
    input (Input.atom e)
  let kind ← form e
  match kind with
  | .tt =>
    let l ← atomic
    input <| Input.unit l (mkConst ``True.intro)
    return l
  | .ff =>
    let l ← atomic
    input <| Input.unit l.flip (lam #[mkConst ``False] (mkBVar 0))
    return l
  | .un p =>
    let a ← recP p
    iffLink e a.flip (mkApp (mkConst ``Iff.refl) e)
  | .and p q | .or p q | .imp p q | .iff p q =>
    input <| propBin e p q (← recP p) (← recP q) kind
  | .eq k x y =>
    if ← checkK k then
      eqLit e (← parseK x) (← parseK y)
    else if let some a ← adapter k then
      liftComparison e a x y .eq
    else
      atomic
  | .order k strict flip op x y =>
    if ← checkK k then
      unless ← binaryOK e op do
        return ← atomic
      let x ← parseK x
      let y ← parseK y
      if flip then ordLit e strict y x else ordLit e strict x y
    else if let some a ← adapter k then
      let n :=
        if strict then (if flip then ``X.Map.gt else ``X.Map.lt)
        else if flip then ``X.Map.ge else ``X.Map.le
      unless ← checkEq e.appFn!.appFn! (a.ap (← read).f n) do return ← atomic
      let (x, y) := if flip then (y, x) else (x, y)
      if strict then liftComparison e a y x .strict else liftComparison e a x y .weak
    else
      atomic
  | .cmp k g x y =>
    if (← checkK k) && (← checkEq e.appFn!.appFn!.appFn! (← fn ``Op.cmp)) then
      input <| Input.inputCmp (← parseScale g) (← parseK x) (← parseK y)
    else
      atomic
  | .atom => atomic

private partial def parseP (e : Expr) : M Lit := do
  if let some l := (← get).parsed[e]? then return l
  withIncRecDepth do
    Lean.Core.checkSystem "xtrop"
    pend e
    let l ←
      if let some e' ← X.step? (← read).flags e then
        parseP e'
      else if let some r ← (← read).hook.prop (← read).flags.parsing e then do
        let l ← iffLink e (← parseP r.rhs) r.iffProof
        modify fun s => { s with parsed := s.parsed.insert e l }
        for (p, h) in r.facts do
          input <| Input.unit (← parseP p) h
        pure l
      else
        parseForm parseP e
    modify fun s => { s with parsed := s.parsed.insert e l }
    return l

private def process
    (goal goalNeg : Expr) (facts : Array (Expr × Expr)) (hints : Array Expr)
    : M Unit := do
  let addFact (p h : Expr) : M Unit := do input <| Input.unit (← parseP p) h
  input <| Input.unit (← parseP goal).flip goalNeg
  for (p, h) in facts do
    addFact p h
  for x in hints do
    let k ← instantiateMVars (← inferType x)
    let v ← if ← checkK k then parseK x else do
      let some a ← adapter k
        | throwError "xtrop: unsupported type for hint {x} (field {(← read).f.type})"
      parseK (mkApp a.send x)
    modify fun s => { s with hints := s.hints.insert v.idx }
  for _ in [:(← read).flags.parsing.maxRounds] do
    let todo ← modifyGet fun s => (s.pending, { s with pending := #[] })
    if todo.isEmpty then break
    for task in todo do
      match task with
      | .trigger e f ns =>
        for n in ns do
          if let some (h, pat) ← trigger? e f n then
            let p ← instantiateMVars (← inferType h)
            if !p.hasExprMVar then
              addFact p h
              -- The instantiated pattern is defeq but may parse differently
              -- from the trigger (atom canonicalization isn't complete).
              -- Include equality (or iff) in case the difference matters.
              if e != pat then
                let (q, r) ←
                  if ← isProp e then
                    pure (mkApp2 (mkConst ``Iff) e pat, mkApp (mkConst ``Iff.refl) e)
                  else
                    pure (← mkEq e pat, ← mkEqRefl e)
                addFact q r
      | .rules e rs =>
        -- The trigger may move after substitution. Here we rely on
        -- canonicalization to identify the two occurrences.
        for r in rs do
          if let some a ← r.apply? (← read).base e then addFact a.type a.pf
  for (p, h) in (← NatChain.facts (← get).chain) do
    addFact p h

def scan (f : FieldCtx) (flags : X.Flags) (hook : X.Hook) (goal goalNeg : Expr)
    (facts : Array (Expr × Expr)) (hints : Array Expr) : MetaM (X.Sheet × X.Ks) := do
  let setup := hook.setup f
  let ctx : Context := ⟨f, flags, hook, setup, ⟨f.u, f.type, f.fn ``X.NF.setup⟩⟩
  let init : State := { dag := Dag.init f (min flags.powLimit 1024) }
  let (_, s) ← ((process goal goalNeg facts hints ctx).run init).run' {}
  return (← X.Label.finish s.dag setup s.labels flags.integers s.extra, s.hints)

end OAI.NumberTheory.RankCircuits.Tropic.Parse
