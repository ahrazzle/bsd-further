/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic

public section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

variable {I : Obj}

theorem heq_family {α β : I → Sort u} {x : ∀ i, α i} {y : ∀ i, β i}
    (h : ∀ i, x i ≍ y i) : x ≍ y :=
  Function.hfunext rfl (by rintro i _ e; obtain rfl := eq_of_heq e; exact h i)

/-- Two petit families, the second possibly over the first, factor through a common probe.
The factors take no new values, so a property of all given members passes to them. -/
theorem Petit.factor₂ {α : Type u} {β : α → Type v} {S T : Space} [Law α S] [∀ a, Law (β a) T]
    {x : I → α} {y : ∀ i, β (x i)} (hx : Petit x) (hy : Petit y) :
    ∃ P : Probe, ∃ r : I ⟶ᵢ P, ∃ x' : P → α, ∃ y' : ∀ p, β (x' p),
      Legal x' ∧ Legal y' ∧ (∀ p, ∃ i, x' p = x i ∧ y' p ≍ y i) ∧
      x = (fun i => x' (r i)) ∧ y ≍ fun i => y' (r i) := by
  obtain ⟨P,u,r,e⟩ := (hx.small.and hy.small).factor
  exact ⟨P,r,fun p => x (u p),fun p => y (u p),(hx.pull u).legal,(hy.pull u).legal,
    fun p => ⟨u p,rfl,HEq.rfl⟩,
    funext fun i => (eq_of_heq (e i).1).symm,
    heq_family fun i => (e i).2.symm⟩

/-- Three petit families, the last possibly over the others, factor through a common probe. -/
theorem Petit.factor₃ {α : Type u} {β : Type v} {γ : α → β → Type w} {S T U : Space}
    [Law α S] [Law β T] [∀ a b, Law (γ a b) U]
    {x : I → α} {y : I → β} {z : ∀ i, γ (x i) (y i)}
    (hx : Petit x) (hy : Petit y) (hz : Petit z) :
    ∃ P : Probe, ∃ r : I ⟶ᵢ P, ∃ x' : P → α, ∃ y' : P → β, ∃ z' : ∀ p, γ (x' p) (y' p),
      Legal x' ∧ Legal y' ∧ Legal z' ∧
      x = (fun i => x' (r i)) ∧ y = (fun i => y' (r i)) ∧ z ≍ fun i => z' (r i) := by
  obtain ⟨P,u,r,e⟩ := (hx.small.and (hy.small.and hz.small)).factor
  exact ⟨P,r,fun p => x (u p),fun p => y (u p),fun p => z (u p),
    (hx.pull u).legal,(hy.pull u).legal,(hz.pull u).legal,
    funext fun i => (eq_of_heq (e i).1).symm,
    funext fun i => (eq_of_heq (e i).2.1).symm,
    heq_family fun i => (e i).2.2.symm⟩

end OAI.NumberTheory.RankCircuits.NSA
