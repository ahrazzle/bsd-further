/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs

/-!
# Second and fourth moments of permutation sign charges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PermCharge
open scoped BigOperators

open Finset

theorem expect_pair {J : Type*} [Fintype J] (e : J ≃ J) (f : J → ℝ)
    : (𝔼 z, f z) = 𝔼 z, (f z + f (e z)) / 2 := by
  rw [← expect_div, expect_add_distrib, Fintype.expect_equiv e (fun z => f (e z)) f (fun _ => rfl)]
  ring

/-- Flipping any one coordinate while fixing the others gives the Rademacher moments. -/
theorem flip_moments {J K : Type*} [Fintype K] [Nonempty K] (v : J → K → ℝ)
    (sqv : ∀ i x, v i x ^ 2 = 1)
    (flip : ∀ i, ∃ e : K ≃ K, (∀ x, v i (e x) = -v i x) ∧
      ∀ j, j ≠ i → ∀ x, v j (e x) = v j x) (s : Finset J)
    : let u := fun x => ∑ t ∈ s, v t x
      (𝔼 x, u x ^ 2) = s.card ∧ (𝔼 x, u x ^ 4) ≤ 3 * s.card ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    obtain ⟨e, neg, fix⟩ := flip t
    let u x := ∑ a ∈ s, v a x
    let w x := ∑ a ∈ insert t s, v a x
    have base (x) : w x = v t x + u x := sum_insert ht
    have toggled (x) : w (e x) = -v t x + u x := by
      rw [base, neg, show u (e x) = u x from sum_congr rfl
        (fun a ha => fix a (ne_of_mem_of_not_mem ha ht) x)]
    have i2 : (𝔼 x, u x ^ 2) = s.card := ih.1
    have i4 : (𝔼 x, u x ^ 4) ≤ 3 * s.card ^ 2 := ih.2
    dsimp only
    rw [card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
    constructor
    · have k (x) : (w x ^ 2 + w (e x) ^ 2) / 2 = u x ^ 2 + 1 := by
        rw [toggled, base]
        linarith [sqv t x]
      change (𝔼 x, w x ^ 2) = _
      rw [expect_pair e]
      simp_rw [k, expect_add_distrib, i2, expect_const univ_nonempty]
    · have k (x) : (w x ^ 4 + w (e x) ^ 4) / 2 = u x ^ 4 + 6 * u x ^ 2 + 1 := by
        rw [toggled, base]
        linear_combination (v t x ^ 2 + 1 + 6 * u x ^ 2) * sqv t x
      change (𝔼 x, w x ^ 4) ≤ _
      rw [expect_pair e]
      simp_rw [k, expect_add_distrib, ← mul_expect, i2, expect_const univ_nonempty]
      linarith

variable {I : Type*} {n : ℕ} (π : Equiv.Perm I)

def atom (x : Fin n × I) (z : Fin n → Signs I) : ℝ :=
  signVal ((z x.1).1 x.2) * signVal ((z x.1).2 (π x.2))

variable [Fintype I]

/-- Pooled charge restricted to some positions, retaining original normalization. -/
def partialPooled (s : Finset I) (z : Fin n → Signs I) : ℝ :=
  (∑ x ∈ Finset.univ ×ˢ s, atom π x z) / Real.sqrt (Fintype.card I)

theorem partialPooled_univ (z : Fin n → Signs I) : partialPooled π Finset.univ z = pooled π z := by
  rw [partialPooled, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul]
  rfl

variable [DecidableEq I]

theorem expect_partialPooled_sq (s : Finset I)
    : 𝔼 z : Fin n → Signs I, partialPooled π s z ^ 2 = (n : ℝ) * s.card / Fintype.card I := by
  simp_rw [partialPooled, div_pow]
  have m := flip_moments (atom (n := n) π) (by simp [atom, mul_pow]) (by
    intro i
    let e : Fin n → Signs I := fun t => (fun j => if (t, j) = i then 1 else 0, 0)
    refine ⟨Equiv.addRight e, ?_, ?_⟩
    · simp [atom, e, signVal_add]
    · intro j ne; simp [atom, e, ne]) (univ ×ˢ s)
  rw [← Finset.expect_div, Real.sq_sqrt (by positivity), m.1]
  simp

theorem expect_pooled_sq [Nonempty I] : 𝔼 z : Fin n → Signs I, pooled π z ^ 2 = (n : ℝ) := by
  have h : 0 < Fintype.card I := Fintype.card_pos
  simp_rw [← partialPooled_univ]
  rw [expect_partialPooled_sq, Finset.card_univ, mul_div_cancel_right₀ _ (by positivity)]

theorem expect_single_sq [Nonempty I] : 𝔼 z, single π z ^ 2 = (1 : ℝ) := by
  calc
    _ = 𝔼 z : Fin 1 → Signs I, pooled π z ^ 2 := by
      symm
      refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) _) _ _ fun z => ?_
      simp [pooled]
    _ = 1 := by rw [expect_pooled_sq, Nat.cast_one]

theorem expect_pooled_sq_le : 𝔼 z : Fin n → Signs I, pooled π z ^ 2 ≤ (n : ℝ) := by
  cases isEmpty_or_nonempty I
  · simp_rw [← partialPooled_univ]
    rw [expect_partialPooled_sq]
    simp
  · exact (expect_pooled_sq π).le

end OAI.NumberTheory.BSD.RADCOM.PermCharge
