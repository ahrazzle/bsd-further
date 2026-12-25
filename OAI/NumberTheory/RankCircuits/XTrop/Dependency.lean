/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XTrop.Normal
public meta import OAI.NumberTheory.RankCircuits.XTrop.Normal

/-!
Valuated linear dependence certificates.

If t = ∑ qᵢxᵢ with qᵢ standard rationals, then t is nonnegative when each
qᵢxᵢ is nonnegative or |xᵢ| ≪ |t|. Similarly for the conclusions "vanishes"
or "nonpositive".
-/

namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section

namespace D

open Growth Cash.Proof

attribute [local instance] NF.setup

variable (k : Kit) (signed : Bool) (t : k.K)

theorem zc : Cone k signed t false 0 :=
  .inl (by cases signed <;> simp [Good])

theorem plus (a b c : k.K)
    (ha : Cone k signed t false a)
    (hb : Cone k signed t false b) (h : AddOK a b c) : Cone k signed t false c := by
  unfold AddOK at h
  subst c
  exact Cone.add k ha hb

theorem good (m : Bool) (x a : k.K) (e : x = a) (h : Good k signed m x) :
    Cone k signed t m a := .inl (e ▸ h)
theorem small (m : Bool) (x a : k.K) (e : x = a) (h : ¬ Cmp k 2 t x) :
    Cone k signed t m a := .inr (e ▸ h)

theorem lack (m : Bool) (x a : k.K) (e : x = a) (h : ¬ Promo k m t x) :
    Cone k true t m a := by
  subst a
  by_cases g : Good k true m x
  · exact .inl g
  · exact .inr (fun l => h ⟨l,g⟩)

/--
Negation flips the prescribed sign of a cone element: if `x` has sign `m` modulo terms
small compared with `t`, then `-x` has the opposite sign modulo the same terms.
(In unsigned mode both signs mean "vanishes".) Smallness is unaffected since `|-x| = |x|`.
-/
private theorem neg_cone (m : Bool) (x : k.K) (hx : Cone k signed t m x) :
    Cone k signed t (!m) (-x) := by
  rcases hx with good | small
  · left
    cases signed with
    | false => exact neg_eq_zero.mpr (show x = 0 from good)
    | true =>
      cases m with
      | false => exact neg_nonpos.mpr (show 0 ≤ x from good)
      | true => exact neg_nonneg.mpr (show x ≤ 0 from good)
  · exact .inr ((Grow.of_abs_le (abs_neg x).le).trans_much small)

theorem negate (x y : k.K) (hx : Cone k signed t true x) (h : AddOK x y z) :
    Cone k signed t false y := by
  have hy : -x = y := neg_eq_of_add_eq_zero_right h
  subst y
  exact neg_cone k signed t true x hx

private theorem coef (i j : Nat) :
    0 ≤ (i:k.K)/((j:k.K)+1) ∧ (i:k.K)/((j:k.K)+1) ≼ 1 := by
  have hj : 1 ≤ (j:k.K)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  exact ⟨div_nonneg (Nat.cast_nonneg i) (zero_le_one.trans hj),
    (Grow.div_of_one_le hj).trans (Grow.natCast i)⟩

theorem scale (m : Bool) (i j : Nat) (x y : k.K)
    (hx : Cone k signed t m x)
    (h : MulOK (leaf (cond m ⟨0,i,j⟩ ⟨i,0,j⟩) eps) x y) :
    Cone k signed t false y := by
  -- Move the sign of the coefficient to `x`; then scale by the bounded coefficient `i/(j+1)`.
  obtain ⟨nonneg, bounded⟩ := coef k i j
  have hy : (i:k.K)/((j:k.K)+1) * cond m (-x) x = y := by
    cases m <;> simpa [MulOK,leaf,val,eps,neg_div] using! h
  have hx' : Cone k signed t false (cond m (-x) x) := by
    cases m with
    | false => exact hx
    | true => exact neg_cone k signed t true x hx
  rw [← hy]
  rcases hx' with good | small
  · left
    cases signed with
    | false => exact mul_eq_zero_of_right _ (show cond m (-x) x = 0 from good)
    | true => exact mul_nonneg nonneg (show 0 ≤ cond m (-x) x from good)
  · right
    have bound := bounded.mul (Grow.refl (g := 2) (cond m (-x) x))
    rw [one_mul] at bound
    exact bound.trans_much small

theorem donePos (x : k.K)
    (hx : Cone k signed t false x)
    (eq : t = x) :
    Good k signed false t := by
  subst x
  exact Or.resolve_right hx fun small => small (Grow.refl t)

theorem doneNeg (x a : k.K)
    (hx : Cone k signed t false x)
    (eq : t = a) (h : AddOK x a z) :
    Good k signed true t := by
  subst a
  have hx' : x = -t := eq_neg_of_add_eq_zero_left h
  subst x
  -- Negating `-t` gives `t` with the opposite sign; as in `donePos`, `t` is not small
  -- compared with itself.
  have ht := neg_cone k signed t false (-t) hx
  rw [neg_neg] at ht
  exact Or.resolve_right ht fun small => small (Grow.refl t)

end D
end

public meta section

open Lean
open Cash (Vec Build vl)

namespace Dep

inductive Via where
  /-- Good of specified sign (in unsigned mode: zero). -/
  | good
  /-- Strictly smaller than target. -/
  | small
  /-- Either good or small; negative promo literal. Signed mode only. -/
  | lack
deriving Inhabited

structure Term where
  x : Form
  c : Rat
  via : Via
deriving Inhabited

/--
Signed: derive weak sign; otherwise derive zero.
Required identity ∑ cᵢ polyᵢ = ±target, coefficients nonzero.
-/
structure Claim where
  signed : Bool
  t : Form
  minus : Bool
  body : Array Term
deriving Inhabited

def Claim.lit (d : Claim) : Lit :=
  d.t.v.good d.signed d.minus

def Claim.prem (d : Claim) : Input.M (Array Lit) :=
  d.body.mapM fun u =>
    let x := u.x.v
    let m : Bool := u.c < 0
    match u.via with
    | .good => pure (x.good d.signed m)
    | .small => do return (← Input.cmp (← get).unitScale d.t.v x).flip
    | .lack => do return (← Input.promo m d.t.v x).flip

private partial def fold (plus : Expr) (terms : Array (Vec × Expr)) (lo hi : Nat) :
    Build (Vec × Expr) := do
  if lo + 1 < hi then
    let mid := (lo+hi)/2
    let (x,a) ← fold plus terms lo mid
    let (y,b) ← fold plus terms mid hi
    let p ← Cash.add x y
    return (p.v,mkApp6 plus (← vl x) (← vl y) (← vl p.v) a b p.pf)
  return terms[lo]!

def Claim.proof (d : Claim) (f : FieldCtx) (hyps : Array Expr) : Build Expr := do
  let fn n := mkApp2 (f.fn n) (atomBool d.signed) d.t.v.e
  let terms ← d.body.mapIdxM fun i u => do
    let x := u.x.poly
    let via := match u.via with
    | .good => fn ``D.good
    | .small => fn ``D.small
    | .lack => mkApp (f.fn ``D.lack) d.t.v.e
    let m := atomBool (u.c < 0)
    let h := mkApp5 via m u.x.v.e (← vl x) (← u.x.eq) hyps[i]!
    if u.c == 1 then return (x,h)
    if u.c == -1 then
      let y := -x
      return (y,mkApp4 (fn ``D.negate) (← vl x) (← vl y) h (← Cash.addOk x y))
    let p ← Cash.mul (.const u.c) x
    return (p.v,mkAppN (fn ``D.scale) #[m,mkRawNatLit u.c.num.natAbs,mkRawNatLit (u.c.den-1),
      ← vl x, ← vl p.v, h,p.pf])

  let (p,h) ← if terms.isEmpty then pure (0,fn ``D.zc)
              else fold (fn ``D.plus) terms 0 terms.size
  if d.minus then
    return mkApp5 (fn ``D.doneNeg) (← vl p) (← vl d.t.poly) h (← d.t.eq)
      (← Cash.addOk p d.t.poly)
  return mkApp3 (fn ``D.donePos) (← vl p) h (← d.t.eq)

/-- Construct certified clause, possibly introducing literals. -/
def Claim.clause (d : Claim) (pc : ProofCache) : Input.M Cdcl.Clause := do
  let prem ← d.prem
  let types := prem.map (← get).sat.prop
  let f := (← get).f
  return ⟨prem.push d.lit.flip, true, .theory do
    let hyps := Array.ofFn fun i : Fin prem.size => mkBVar (prem.size-1-i)
    return lam types (← pc.eval (d.proof f hyps))⟩

end Dep
end
end OAI.NumberTheory.RankCircuits.Tropic.X
