/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Brief.Star
public meta import Lean.LabelAttribute

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA
open Lean Meta Elab Tactic Transfer.Prog

/-- Rules for the `brief` tactic: theorems concluding `Brief b x`, or `b ≤ c` on budgets. -/
initialize briefRules : LabelExtension ← registerLabelAttr `brief "rule for the brief tactic"

/-- One step into the datum `x` of a goal `Brief b x`. If `x` is an `opack`, transfer turns the
goal into one about the data its function captures. Otherwise reduce `x` at instances
transparency, or else unfold an `@[internal]` definition at its head. -/
def briefOpen (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let t ← withReducible <| whnf (← instantiateMVars (← goal.getType))
  let_expr Brief b a x := t | throwError "expected a goal Brief b x"
  let u := t.getAppFn.constLevels!.head!
  unless x.isAppOf `OAI.NumberTheory.RankCircuits.NSA.opack ||
      x.isAppOf `OAI.NumberTheory.RankCircuits.NSA.opackOn do
    let mut y ← TransferMeta.weak x
    if y == x then
      let some z ← TransferMeta.unfolded? x | throwError "no Brief rule for{indentExpr x}"
      y := z
    return [← goal.replaceTargetDefEq (mkApp t.appFn! y)]
  let parse : TransferMeta.ParseM _ :=
    return (← TransferMeta.parse .data a, ← TransferMeta.parse .data x)
  let ((A, X), st) ← parse #[] {}
  let p ← TransferMeta.packFor st.captures #[X.term, A.term]
  TransferMeta.validate p.e
  let env := TransferMeta.fixedObj (mkApp (mkConst ``Option [p.u]) p.g) p.u
  let h ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Brief [p.u]) b env p.e)
  let pf := mkAppN (TransferMeta.staged ``Brief.rebuild [u, p.u])
    #[b, a, x, p.g, p.e, h, p.abstract A.term, p.abstract X.term, p.s.seq, p.s.pf, X.pf]
  goal.assign (← TransferMeta.close st.captures t pf)
  return [h.mvarId!]

@[inherit_doc briefOpen] scoped elab "brief_open" : tactic => liftMetaTactic briefOpen

/-- Split a goal `Brief b x` where `x` is one of the operations that `★` terms are built from. -/
def briefStar (goal : MVarId) : MetaM (List MVarId) := do
  let t ← withReducible <| whnf (← instantiateMVars (← goal.getType))
  let_expr Brief _ _ x := t | throwError "expected a goal Brief b x"
  let rules := [(``empty, ``brief_empty), (``GermKit.U.standard, ``Brief.standard₀),
    (``Transfer.Prog.read, ``brief_read), (``push, ``brief_push), (``readType, ``brief_readType),
    (``assumeProof, ``brief_assumeProof), (``ite, ``brief_ite)]
  let some (_, rule) := rules.find? (x.isAppOf ·.1) | throwError "no ★ operation{indentExpr x}"
  goal.applyConst rule

@[inherit_doc briefStar] scoped elab "brief_star" : tactic => liftMetaTactic briefStar

/-- Close the goal by hypotheses and `@[brief]` rules, at its own budget or a lower one. -/
scoped syntax "brief_rules" : tactic
macro_rules
  | `(tactic| brief_rules) => do
    let rules := mkIdent `brief
    let search ← `(tactic| solve_by_elim (maxDepth := 9) (transparency := .instances)
      -exfalso -symm -intro -constructor only [*] using $rules)
    `(tactic| first | $search:tactic | (apply Brief.mono; (focus $search:tactic); brief_rules))

/--
Prove `Brief b x`, or `BriefArrow b f` field by field, by repeating these steps:

* use a hypothesis or an `@[brief]` rule, at budget `b` or a lower one;
* split a `★` term into the data it captures;
* open the head of `x`, see `briefOpen`.

`brief [h, ...]` adds the terms `h, ...` as hypotheses. When lowering the budget,
the search follows the first edge it finds. Supply the proof at the desired budget
explicitly if several edges are available.

Transfer of `★` terms and `opack` can expand a term past an available `Brief` hypothesis.
For a captured arrow `A ⟶ᵢ B`, supply proofs for `A` and `B` too, or prove a lemma with
the objects as variables. Tag a definition's `Brief` theorem with `@[brief]` if goals
keep unfolding that definition.
-/
scoped syntax (name := briefTac) &"brief" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| brief [$hs,*]) => do
    let hs ← hs.getElems.mapM fun h => `(tactic| have := $h)
    `(tactic| (($[$hs];*); brief))
  | `(tactic| brief) => `(tactic| next => first
      | with_reducible assumption
      | (try refine BriefArrow.mk ?_ ?_ ?_) <;>
        repeat' first
          | with_reducible assumption
          | brief_star
          | brief_rules
          | brief_open
          | assumption)

end OAI.NumberTheory.RankCircuits.NSA
