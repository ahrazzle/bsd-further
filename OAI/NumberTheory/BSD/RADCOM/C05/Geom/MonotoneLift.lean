/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.SplitIfs

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Monotonize finitely many lifts by joining with all lower ones. -/
theorem exists_monotone_lift
    {X Y : Type*} [PartialOrder X] [SemilatticeSup Y] [OrderBot Y]
    (R : Y → X → Prop)
    {s : Set X} (hfin : s.Finite) (hex : ∀ x ∈ s, ∃ y, R y x)
    (hsup : ∀ ⦃a b x z⦄, R a x → R b z → x ≤ z → R (a ⊔ b) z)
    : ∃ f : X → Y, Monotone f ∧ ∀ x ∈ s, R (f x) x := by
  classical
  choose! g hg using hex
  let T (x) := hfin.toFinset.filter (· ≤ x)
  refine ⟨fun x => (T x).sup g, fun x z h => Finset.sup_mono ?_, fun x hx => ?_⟩
  · simp only [T, Finset.subset_iff, Finset.mem_filter]
    exact fun y hy => ⟨hy.1, hy.2.trans h⟩
  · have h (t : Finset X) (ht : t ⊆ T x) : R (t.sup g ⊔ g x) x := by
      induction t using Finset.induction_on with
      | empty => simpa using hg x hx
      | @insert a t _ ih =>
        rw [Finset.sup_insert, sup_assoc]
        rw [Finset.insert_subset_iff] at ht
        obtain ⟨ha, hax⟩ := Finset.mem_filter.mp ht.1
        exact hsup (hg a (by simpa using ha)) (ih ht.2) hax
    have le : g x ≤ (T x).sup g := Finset.le_sup (by simp [T, hx])
    have done := h (T x) (by rfl)
    rw [sup_eq_left.mpr le] at done
    exact done

theorem exists_monotone_lift_bounded
    {X Y : Type*}
    [PartialOrder X] [BoundedOrder X] [Nontrivial X] [SemilatticeSup Y] [BoundedOrder Y]
    (R : Y → X → Prop)
    {s : Set X} (hfin : s.Finite) (hex : ∀ x ∈ s, ∃ y, R y x)
    (hsup : ∀ ⦃a b x z⦄, R a x → R b z → x ≤ z → R (a ⊔ b) z) (hb : R ⊥ ⊥) (ht : R ⊤ ⊤)
    : ∃ f : X → Y, Monotone f ∧ f ⊥ = ⊥ ∧ f ⊤ = ⊤ ∧ ∀ x ∈ s, R (f x) x := by
  classical
  obtain ⟨f, m, r⟩ := exists_monotone_lift R hfin hex hsup
  refine ⟨
    fun x =>
      if x = ⊥ then
        ⊥
      else if x = ⊤ then
        ⊤
      else
        f x,
    ?_,
    by simp,
    by simp,
    ?_
  ⟩
  · intro x y h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    beta_reduce
    rw [ite_eq_right (h.trans_le le_top).ne, ite_eq_right (bot_le.trans_lt h).ne']
    split_ifs <;> first | exact bot_le | exact le_top | exact m h.le
  · intro x hx
    beta_reduce
    split_ifs <;> subst_vars <;> first | exact hb | exact ht | exact r x hx

end OAI.NumberTheory.BSD.RADCOM
