/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Leaf.Tree
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA

variable {g : Scale}

/-- Maximum principle (cf. Dynamo.absorb). Only need strict descent
of rank; no quantitative gap, no internal selection of child. -/
theorem NSA.rankDescent {I : Obj} [Testable I]
    {p : I → Prop} (lp : Legal p)
    {r : I → ℝˢ} (lr : Legal r) (rm : ∀ i, p i → g.Mod (r i))
    {f : I → g.R} (lf : Legal f)
    {b : g.R}
    (step : ∀ i, p i → b < f i → ∃ j, p j ∧ g.res (r j) < g.res (r i) ∧ f i ≤ f j) :
    ∀ i, p i → f i ≤ b := by
  classical
  intro k pk
  by_contra! hi
  let : Nonempty I := ⟨k⟩
  let m i := if p i then i else k
  have lm : Legal m := by unfold m; legal
  have pm i : p (m i) := by unfold m; split <;> assumption
  let d i := g.res (r (m i))
  have ld : Legal d := by
    unfold d; exact Scale.legal_res_of_mod (by legal) (fun i => rm _ (pm i))
  obtain ⟨z,hz⟩ := ld.exists_min
  let a := (f k - b) / (d k - d z + 1)
  have ap : 0 < a := by cash [hz k]

  have ls : Legal (fun i => f (m i) - a * d i) := by legal
  obtain ⟨i,h⟩ := ls.exists_max
  have vk := h k
  rw [show m k = k from ite_eq_left pk] at vk
  have bad : b < f (m i) := by cash [hz i, hz k]
  obtain ⟨j,pj,jd,jf⟩ := step _ (pm i) bad
  have e : m j = j := ite_eq_left pj
  have dj : d j < d i := by unfold d; rwa [e]
  have vj := h j
  rw [e] at vj
  cash -zeta

namespace Leaf

abbrev HTree := Hy Tree
abbrev HWeight := Hy (Set.Icc (0:ℝ) 1)

@[internal] def HWeight.val (w : HWeight) : ℝˢ := ★(w.val)
def HWeight.res (w : HWeight) (g : Scale) : g.R := g.res w.val
theorem HWeight.bounds (w : HWeight) : 0 ≤ w.val ∧ w.val ≤ 1 := by
  standardize; exact w.property

@[legal] theorem HWeight.legal_res : Legal (fun w : HWeight => w.res g) := by
  exact Scale.legal_res_of_mod (by legal) (fun w => by trop [HWeight.bounds w])

namespace HTree

@[internal] def nil : HTree := std .nil
@[internal] def cons (w : HWeight) (t : HTree) : HTree := ★(t.cons w)
@[internal] def ht (t : HTree) : ℕˢ := ★(t.depth)
@[internal] def size (t : HTree) : ℕˢ := ★(t.size)

@[internal] def append (s t : HTree) : HTree := ★(s.append t)
@[internal] def uniform (n : ℕˢ) : HTree := ★(Tree.uniform n)

/-- Address reindex for leaves. -/
abbrev Map := ℕˢ ⟶ᵢ ℕˢ

@[internal] def left (k : Map) : Map := ★(fun i => k (2*i))
@[internal] def right (k : Map) : Map := ★(fun i => k (2*i+1))

end HTree
end Leaf
end OAI.NumberTheory.RankCircuits
