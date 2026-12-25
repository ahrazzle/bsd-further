/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oracle.Base
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v

/-- Family predicate on a type over large domains. -/
structure Club (α : Type u) where
  member {I : Obj.{3}} (x : I → α) : Prop
  empty {I : Obj.{3}} (x : I → α) : (¬ Nonempty I) → member x
  pull {I J : Obj.{3}} {x : I → α} (f : J → I) :
    member x → IsInternal f → member (fun j => x (f j))
  split {I : Obj.{3}} {x : I → α} (p : IPred I) :
    member (fun i : ISub p => x (ival i)) →
    member (fun i : ISub (otherSide p) => x (ival i)) →
    member x

namespace Club
variable {I J : Obj.{3}} {α : Type u} {β : Type v}

def map (t : Club β) (f : α → β) : Club α where
  member x := t.member (fun i => f (x i))
  empty _ := t.empty _
  pull p h := t.pull p h
  split {_ x} p := t.split (x:=fun i => f (x i)) p

def space (s : Club α) : Space where
  Carrier := α
  plot x := s.member x
  empty h x := s.empty x h
  reindex h r := s.pull r h (isInternal_arr _)
  patch := by
    intro I p x y z hx hy l r
    apply s.split p
    · rw [show (fun i : ISub p => z (ival i)) = fun i => x (ival i)
          from funext fun i => l _ (by standardize; exact i.property)]
      exact s.pull _ hx (by is_internal)

    · rw [show (fun i : ISub (otherSide p) => z (ival i)) = fun i => y (ival i)
          from funext fun i => r _ (by standardize; exact i.property)]
      exact s.pull _ hy (by is_internal)

variable {X : α → Type v}

/-- Family preserves a condition from one club to another. -/
def Preserves (s t : Club (Σ a, X a)) (x : I → α) :=
  ∀ (J : Obj.{3}) (u : J → I), IsInternal u →
    ∀ y : (j : J) → X (x (u j)),
      s.member (fun j => ⟨_,y j⟩) → t.member (fun j => ⟨_,y j⟩)

def guard (s t : Club (Σ a, X a)) : Club α where
  member x := Preserves s t x
  empty _ e _ u _ _ _ := t.empty _ (fun ⟨j⟩ => e ⟨u j⟩)
  pull _ h f _ _ g := h _ _ (IsInternal.comp f g)
  split := by
    intro I x p l r J u hu y hy
    -- Split `J` along the pullback of `p`; on each half, `u` factors
    -- through the matching half of `p`, where preservation is known.
    obtain ⟨q,a,b⟩ := split_after (M := fun g =>
      ∀ y : (k : _) → X (x (g k)),
        s.member (fun k => ⟨_,y k⟩) → t.member (fun k => ⟨_,y k⟩)) p
      (fun v hv => l _ v hv) (fun v hv => r _ v hv) hu
    exact t.split q (a _ (s.pull (fun j => ival j) hy (by is_internal)))
      (b _ (s.pull (fun j => ival j) hy (by is_internal)))

end Club

def penaltyClub (G : Scale) : Club G.R where
  member := Penalty
  empty _ e := (Reward.const 0).congr (fun i => (e ⟨i⟩).elim)
  pull u h e := Reward.pull h u e
  split {_ x} p := Reward.split (x:=fun i => - x i) p

end OAI.NumberTheory.RankCircuits.NSA
