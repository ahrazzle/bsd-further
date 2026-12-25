/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Pi

/-!
# Codiagonal and wire sums
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

variable {I : NSA.Obj.{0}}

/-- Restrict an internal predicate to `q`. -/
@[internal] def restrictPredicate (q p : IPred I) : IPred I :=
  ★(fun i => q i ∧ p i)

open IPred in
/-- Telescoping along the indices of `q` only. -/
theorem telescope_to [G.Small I] (q : IPred I) (μ : IPred I → G.R)
    (h : ∀ p i, i ∉ p → μ (plus i p) ≤ μ p)
    (hm : Legal μ := by legal) :
    μ q ≤ μ emptyP := by
  have := G.small_hFinite I
  have left : restrictPredicate q fullP = q := by standardize; simp
  have right : restrictPredicate q emptyP = emptyP := by standardize; simp
  conv_lhs => rw [← left]
  rw [← right]
  refine ipred_telescope (fun p => μ (restrictPredicate q p)) ?_
  intro p i hi
  have : restrictPredicate q (plus i p) = restrictPredicate q p ∨
      restrictPredicate q (plus i p) = plus i (restrictPredicate q p) := by
    standardize
    by_cases s : q i
    · right; ext; grind
    · left; ext; grind
  rcases this with e|e
  · exact le_of_eq (congrArg μ e)
  · rw [e]
    exact h _ _ (by standardize with hi; simp [hi])

namespace Zone

/-- A partial sum over copies of a zone stays in the zone.
Indeed, for a partial sum wire map, its image together with
the zone does not grow when adding an index. Use the dimension
as a potential for telescoping. -/
theorem image_subtotal_le [G.Small I] (U : C.Zone A) (q : IPred I) :
    (pi (fun _ : I => U)).image (Knobs.subtotal A q) ≤ U := by
  have := G.small_hFinite I
  let P := pi (fun _ : I => U)
  let Z (p : IPred I) := U ⊔ P.image (Knobs.subtotal A p)
  have step (p : IPred I) (i : I) (hi : i ∉ p) : Z (IPred.plus i p) ≤ Z p := by
    apply sup_le le_sup_left
    rw [image_le_iff]
    intro x hx
    rw [Knobs.Coherent.subtotal_plus A hi, act_add_map, Pin.act_eval]
    exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
  have bot : Z IPred.emptyP ≤ U := by
    apply sup_le le_rfl
    rw [image_le_iff]
    simp
  have eq : U = Z q := by
    apply eq_of_le_of_dim_ge le_sup_left
    exact (telescope_to q (fun p => (Z p).dim)
      (fun p i hi => dim_mono (step p i hi))).trans (dim_mono bot)
  exact le_trans (b := Z q) le_sup_right eq.ge

/-- Product of copies of a zone folds down into the zone. -/
theorem image_codiag_le (I : NSA.Obj.{0}) [G.Small I] (U : C.Zone A) :
    (pi (fun _ : I => U)).image (Knobs.codiag I A) ≤ U :=
  image_subtotal_le U IPred.fullP

end Zone

def Pin.sum [s.q.Small I] (x : I → C.Pin s A) : C.Pin s A :=
  C.act (Knobs.codiag I A) (Pin.pi x)

scoped notation3 "∑ₚ " (...) ", " r:67:(scoped f => Pin.sum f) => r

theorem Zone.sum_mem [s.q.Small I] {U : C.Zone A} {x : I → C.Pin s A}
    (h : ∀ i, x i ∈ₕ U) (hx : Legal x := by legal) :
    (∑ₚ i, x i) ∈ₕ U := by
  have := s.small I
  apply image_codiag_le I U
  apply act_mem_image
  simpa (disch := licit)

end OAI.NumberTheory.RankCircuits.HX
