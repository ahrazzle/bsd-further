/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Sorter
open Equiv
open scoped Classical

variable {A X R T : Type} [Finite A]

theorem belts (tag : A → T)
    : ∃ (σ : Perm A) (p : A → ℕ),
      (∀ a, p a ≤ Nat.card A) ∧ (∀ a, tag (σ a) = tag a)
        ∧ ∀ s ≥ Nat.card A, ∀ a b, tag a = tag b → (σ ^ (s - p a)) a = (σ ^ (s - p b)) b := by
  let := Fintype.ofFinite A
  let D (t) := {a // tag a = t}
  let n t := Fintype.card (D t)
  let e t : D t ≃ Fin (n t) := Fintype.equivFin _
  let σ : Perm A := ofFiberEquiv (f := tag) (g := tag) fun t => (e t).symm.permCongr (finRotate _)
  let p a := (e (tag a) ⟨a, rfl⟩).val
  have hp (a) : p a ≤ Nat.card A := by
    rw [Nat.card_eq_fintype_card]; exact (e _ ⟨a, rfl⟩).isLt.le.trans (Fintype.card_subtype_le _)
  have act (t a) (h : tag a = t) : σ a = ((e t).symm (finRotate _ (e t ⟨a, h⟩))).val := by
    subst t; rfl
  have path (t) (z : 0 < n t) (i : ℕ) (h : i < n t)
      : (σ ^ i) ((e t).symm ⟨0, z⟩).val = ((e t).symm ⟨i, h⟩).val := by
    have sem : Function.Semiconj (fun j => ((e t).symm j).val) (finRotate _) σ := fun j => by
      rw [act t _ ((e t).symm j).property, Subtype.coe_eta, apply_symm_apply]
    have := NeZero.of_pos z
    rw [Perm.coe_pow, ← sem.iterate_right i, ← finCycle_eq_finRotate_iterate (k := ⟨i, h⟩)]
    simp
  refine ⟨σ, p, hp, fun a => ofFiberEquiv_map _ a, fun s hs a b h => ?_⟩
  have tag_pos : 0 < n (tag b) := Fin.pos (e _ ⟨b, rfl⟩)
  have run (t) (z : 0 < n t) (x) (g : tag x = t)
      : (σ ^ s) ((e t).symm ⟨0, z⟩).val = (σ ^ (s - p x)) x := by
    subst t
    conv_lhs => rw [← Nat.sub_add_cancel (show p x ≤ s from (hp x).trans hs)]
    rw [pow_add, Perm.mul_apply, path _ _ _ (e _ ⟨x, rfl⟩).isLt]
    simp [p]
  rw [← run _ tag_pos a h, ← run _ tag_pos b rfl]

variable {m : ℕ}

/-- Rotating back by at most the scratch value avoids wraparound. -/
private theorem sub (p : ℕ) (i : Fin m) (hi : p ≤ i.val)
    : ((finRotate m ^ p).symm i).val = i.val - p := by
  let k : Fin m := ⟨p, hi.trans_lt i.isLt⟩
  have shift : finRotate m ^ p = finCycle k := by
    apply Equiv.coe_fn_injective
    exact (Perm.coe_pow (finRotate m) p).trans (finCycle_eq_finRotate_iterate (k := k)).symm
  rw [shift]
  exact Fin.sub_val_of_le (a := i) (b := k) hi

/-- Sort together at each sufficiently high scratch value. -/
theorem path (e : X ≃ A × Fin m × R) (tag : A → T) (d : ℕ) (h : m ≤ 2 ^ d)
    : ∃ (π : Perm X) (q : ℕ → Perm X),
      (∀ x, (e (π x)).1 = (e x).1) ∧ q 0 = 1
        ∧ (∀ k, ∃ α : Perm A,
          (∀ a, tag (α a) = tag a)
            ∧ ∀ x,
              q (k + 1) x = q k x
                ∨ q (k + 1) x = e.symm.permCongr (α.prodCongr (Equiv.refl _)) (q k x))
        ∧ ∀ x y,
          Nat.card A ≤ (e x).2.1.val → tag (e x).1 = tag (e y).1 → (e x).2.1 = (e y).2.1
            → (e (q d (π x))).1 = (e (q d (π y))).1 := by
  obtain ⟨σ, p, b, t, w⟩ := belts tag
  let u a := (finRotate m ^ p a).symm
  let π := e.symm.permCongr (prodCongrRight fun a => (u a).prodCongr (Equiv.refl R))
  let q (k : ℕ) := e.symm.permCongr (prodCongrLeft fun x => σ ^ (x.1.val % 2 ^ k))
  have P x : e (π x) = ((e x).1, u (e x).1 (e x).2.1, (e x).2.2) := e.apply_symm_apply _
  have Q k x : e (q k x) = ((σ ^ ((e x).2.1.val % 2 ^ k)) (e x).1, (e x).2) := e.apply_symm_apply _
  refine ⟨
    π,
    q,
    fun x => by rw [P],
    Equiv.ext (fun x => e.injective (by simp [Q, Nat.mod_one])),
    fun k => ?_,
    ?_
  ⟩
  · refine ⟨
      σ ^ (2 ^ k : ℕ),
      fun a => by
        simpa [Perm.coe_pow] using (show Function.Semiconj tag σ id from t).iterate_right (2 ^ k) a,
      fun x => ?_
    ⟩
    rcases Nat.mod_two_eq_zero_or_one ((e x).2.1.val / 2 ^ k) with b | b
    · exact Or.inl <|
        e.injective (by rw [Q, Q, pow_succ, Nat.mod_mul, b, Nat.mul_zero, Nat.add_zero])
    · right
      change _ = e.symm ((σ ^ (2 ^ k : ℕ)) (e (q k x)).1, (e (q k x)).2)
      apply e.injective
      rw [apply_symm_apply, Q, Q, pow_succ, Nat.mod_mul, b, Nat.mul_one, Nat.add_comm _ (2 ^ k),
        pow_add, Perm.mul_apply]
  · have endpt x (g : Nat.card A ≤ (e x).2.1.val)
        : (e (q d (π x))).1 = (σ ^ ((e x).2.1.val - p (e x).1)) (e x).1 := by
      rw [Q, Nat.mod_eq_of_lt ((e (π x)).2.1.isLt.trans_le h), P]
      dsimp only [u]
      rw [sub _ _ ((b (e x).1).trans g)]
    intro x y g a z
    rw [endpt x g, endpt y (by rwa [← z]), ← z]
    exact w _ g _ _ a

end OAI.NumberTheory.RankCircuits.Butterfly.Sorter
