import Lean
open Lean

/-- `simp` and `dsimp` can use a theorem proved by reflexivity without leaving its name in the
proof term.  Lean records such theorems with the `defeq` and `backward_defeq` tags; the test
below is the shape test those tags start from, a little wider, in case a tag is missing. -/
partial def rflHead : Expr → Bool
  | .lam _ _ b _ => rflHead b
  | .letE _ _ _ b _ => rflHead b
  | .mdata _ e => rflHead e
  | e => match e.getAppFn with
    | .const n _ => n == ``rfl || n == ``Eq.refl || n == ``Iff.rfl || n == ``Iff.refl ||
        n == ``HEq.rfl || n == ``HEq.refl ||
        (n == ``id || n == ``Eq.symm) && e.getAppNumArgs ≥ 2 && rflHead e.appArg!
    | _ => false

def isRflLike (c : ConstantInfo) : Bool :=
  match c with
  | .thmInfo v => rflHead v.value
  | _ => false

/-- The part of a statement that a goal must match before a tactic or the instance search
can apply the declaration: the conclusion, or for an equation or equivalence its left side
(with the type of the two sides). -/
partial def trigger : Expr → Expr
  | .forallE _ _ b _ => trigger b
  | .mdata _ e => trigger e
  | e =>
    if e.isAppOfArity ``Eq 3 then mkApp2 (.sort 0) (e.getArg! 0) (e.getArg! 1)
    else if e.isAppOfArity ``Iff 2 then e.getArg! 0
    else e

/-- Read the most private part of a built module, which holds every kernel constant. -/
unsafe def loadModule (m : Name) : IO ModuleData := do
  let base ← findOLean m
  unless (← base.pathExists) do
    throw <| IO.userError s!"{m} has not been built"
  let parts ← readModuleDataParts
    #[base, OLeanLevel.server.adjustFileName base, OLeanLevel.private.adjustFileName base]
  let some part := parts[2]? | throw <| IO.userError s!"no private part for {m}"
  return part.1

/-- `lake env lean --run tools/Reach.lean ROOT OUT` after a complete build of the module ROOT.

Writes, for ROOT and every module of the same package that it imports, all kernel constants
(`C id kind name`) with the project constants each one references (`R`, and `T` for the trigger
of its statement), and the source range of every declaration that has one (`D`).  A `!` after
the kind marks a theorem proved by reflexivity.  Modules appear after their imports. -/
unsafe def main (args : List String) : IO UInt32 := do
  let [rootArg, outFile] := args
    | IO.eprintln "usage: lake env lean --run tools/Reach.lean ROOT OUT"; return 1
  initSearchPath (← findSysroot)
  let root := rootArg.toName
  let mut data : Std.HashMap Name ModuleData := {}
  data := data.insert root (← loadModule root)
  let mut order : Array Name := #[]
  let mut stack : Array (Name × Nat) := #[(root, 0)]
  while h : stack.size > 0 do
    let (m, i) := stack[stack.size - 1]
    stack := stack.pop
    let imports := data[m]!.imports.filter (·.module.getRoot == root.getRoot)
    if h : i < imports.size then
      stack := stack.push (m, i + 1)
      let d := imports[i].module
      unless data.contains d do
        data := data.insert d (← loadModule d)
        stack := stack.push (d, 0)
    else
      order := order.push m
  let out ← IO.FS.Handle.mk outFile .write
  let mut idx : Std.HashMap Name Nat := {}
  let mut next := 0
  for m in order do
    let md := data[m]!
    out.putStrLn s!"M {m}"
    for c in md.constants do
      idx := idx.insert c.name next
      next := next + 1
    let mut tagged : NameSet := {}
    for (ext, ents) in md.entries do
      if ext == `Lean.defeqAttr || ext == `Lean.backwardDefeqAttr then
        for e in ents do
          tagged := tagged.insert (unsafeCast e : Name)
    for c in md.constants do
      let id := idx[c.name]!
      let kind := match c with
        | .axiomInfo _ => "ax" | .defnInfo _ => "def" | .thmInfo _ => "thm"
        | .opaqueInfo _ => "opq" | .quotInfo _ => "quot" | .inductInfo _ => "ind"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let kind := if isRflLike c || tagged.contains c.name then kind ++ "!" else kind
      out.putStrLn s!"C {id} {kind} {c.name}"
      let mut line := "R"
      for n in c.getUsedConstantsAsSet do
        if let some j := idx[n]? then
          if j != id then line := line ++ " " ++ toString j
      out.putStrLn line
      let mut tline := "T"
      for n in (trigger c.type).getUsedConstantsAsSet do
        if let some j := idx[n]? then
          if j != id then tline := tline ++ " " ++ toString j
      out.putStrLn tline
    for (ext, ents) in md.entries do
      if ext == `Lean.declRangeExt then
        for e in ents do
          let (n, r) : Name × DeclarationRanges := unsafeCast e
          if let some j := idx[n]? then
            out.putStrLn s!"D {j} {r.range.pos.line} {r.range.pos.column} {r.range.endPos.line} {r.range.endPos.column}"
  out.flush
  IO.eprintln s!"{order.size} modules, {next} constants"
  return 0
