/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096


namespace IntervalBudget

private theorem ordinary {I : Type*} (s : Finset I) (y w t : I → ℝ)
    (e a b : ℝ) (hab : a ≤ b + e)
    (first : ∀ i ∈ s, w i ≤ t i - a + e)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y j ≤ y i → w i ≤ t i - t j + e)
    (cap : ∀ i ∈ s, t i ≤ b + e) :
    ∑ i ∈ s, w i ≤ b - a + (s.card+1 : ℝ) * e := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; simp; linarith
    obtain ⟨j,jm,m⟩ := s.exists_min_image y h
    have sub := Finset.erase_ssubset jm
    have recu := ih _ sub (t j) (cap j jm)
      (by
        intro i l
        obtain ⟨ne,im⟩ := Finset.mem_erase.mp l
        exact pair i im j jm ne (m i im))
      (fun i l k n => pair i (sub.1 l) k (sub.1 n))
      (fun i l => cap i (sub.1 l))
    rw [←s.add_sum_erase w jm, ←Finset.card_erase_add_one jm, Nat.cast_add, Nat.cast_one]
    linarith only [recu,first j jm]

variable {I : Obj} [Testable I] {g G : Scale} {a b : ℝˢ}

end IntervalBudget
end OAI.NumberTheory.RankCircuits.Square
