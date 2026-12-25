/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Ops
public import OAI.NumberTheory.HeckeWeil.G.Recode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Routing tensor expressions

An equality between expressions built from tensoring and gates
can be routinely simplified to `g ▷ᵍ x = y` with x, y free of gates.
We can then try an alternative path for g: invoking label-level
verification of equivalence.

* `Route.start`: first task
* `Route.changeGate g`: second task
* `route_via g`: both tasks (omit g for identity)
-/

namespace Route

variable {F : Frame} {A B C D : F} {W : Web F}

/-- x takes the indicated route from y. Instance search finds the route of an expression in
`Web.ten` and `Web.act`: it collects the gates in `g` and leaves `y` free of them. -/
class Via (x : W A) {B : outParam F} (g : outParam (B ⟶ᵍ A)) (y : outParam (W B)) : Prop where
  eq : x = g ▷ᵍ y

instance (priority := low) raw (x : W A) : Via x (F.id A) x := ⟨(W.act_id x).symm⟩

instance act {x : W A} {y : W B} {g : B ⟶ᵍ A} (k : A ⟶ᵍ C) [h : Via x g y] :
    Via (k ▷ᵍ x) (g ≫ᵍ k) y :=
  ⟨by rw [h.eq, Web.act_seq]⟩

instance ten {x : W A} {y : W B} {z : W C} {w : W D} {g : B ⟶ᵍ A} {k : D ⟶ᵍ C}
    [h : Via x g y] [h' : Via z k w] : Via (x ⊗ᵍ z) (g ⊠ᵍ k) (y ⊗ᵍ w) :=
  ⟨by rw [h.eq, h'.eq, Web.act_par]⟩

/-- Bring all the gates of an equation out and combine them. -/
lemma start {x y : W A} {u : W B} {v : W C} {g : B ⟶ᵍ A} {k : C ⟶ᵍ A}
    [h : Via x g u] [h' : Via y k v] (p : (g ≫ᵍ k⁻¹ᵍ) ▷ᵍ u = v) : x = y := by
  rw [h.eq, h'.eq, ← p, Web.act_seq, Web.act_inv]

lemma changeGate {x : W A} {y : W B} {g : A ⟶ᵍ B} (k : A ⟶ᵍ B)
    (e : g = k) (h : k ▷ᵍ x = y) : g ▷ᵍ x = y :=
  e ▸ h

end Route

/-- Collect the gates of an equation, then replace the resulting gate by the supplied one
(default: the identity gate), checking the gate equality by `chase_gate`.
Then try to simplify the resulting action, often closing the goal. -/
scoped syntax &"route_via" (ppSpace colGt term)? : tactic

macro_rules
  | `(tactic| route_via) => `(tactic| route_via Frame.id _ _)
  | `(tactic| route_via $g:term) =>
    `(tactic|
      (refine Route.start ?_
       refine Route.changeGate $g (by chase_gate) ?_
       try simp))

end OAI.NumberTheory.HeckeWeil.G
