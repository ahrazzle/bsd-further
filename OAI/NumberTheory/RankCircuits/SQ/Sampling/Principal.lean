/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.GroupTheory.Coset.Card

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Reduced
public import OAI.NumberTheory.RankCircuits.SQ.Units

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

/-- Induct on `m`: the ideal `(r ^ (m + 1))`, if nonzero, uses up a factor of at least two. -/
private theorem nildepth {A : Type*} [CommRing A]
    [Finite A] (r : A) (nil : r ∈ nilradical A) (m : ℕ) (bound : Nat.card A ≤ 2 ^ m)
    : r ^ m = 0 := by
  induction m generalizing A with
  | zero => exact (Finite.card_le_one_iff_subsingleton.mp bound).elim _ _
  | succ m ih =>
    by_contra ne
    let J := Ideal.span {r ^ (m + 1)}
    have : Finite (A ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Nontrivial J := Submodule.nontrivial_iff_ne_bot.mpr (by simpa [J] using ne)
    have two : 2 ≤ Nat.card J := Finite.one_lt_card
    have card : Nat.card A = Nat.card (A ⧸ J) * Nat.card J :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup J.toAddSubgroup
    have zero := ih (Ideal.Quotient.mk J r) (IsNilpotent.map nil _)
      (by rw [pow_succ] at bound; nlinarith)
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at zero
    obtain ⟨b, e⟩ := zero
    have unit := (mem_nilradical.mp (Ideal.mul_mem_right b _ nil)).isUnit_one_sub
    have low : r ^ m = 0 := unit.mul_left_cancel (by linear_combination e)
    exact ne (by rw [pow_succ, low, zero_mul])

variable {A : Type*} [CommRing A]

theorem principal_full
    [Finite A] [IsPrincipalIdealRing A] (k : ℕ) (bound : Nat.card A ≤ 2 ^ (2 ^ k))
    : ∃ l : List A, l.length = 4 * k ∧ Full l := by
  let N := nilradical A
  let r := Submodule.IsPrincipal.generator N
  have span : Ideal.span {r} = N := Submodule.IsPrincipal.span_singleton_generator N
  have nil : r ∈ N := span ▸ Ideal.mem_span_singleton.mpr dvd_rfl
  let f := Ideal.Quotient.mk N
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsReduced (A ⧸ nilradical A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have := Finite.of_surjective f sur
  obtain ⟨l, len, h⟩ :=
    reduced_full (A ⧸ nilradical A) k ((Nat.card_le_card_of_surjective f sur).trans bound)
  have stage (j : ℕ)
      : ∃ d : List A, d.length = 3 * k + j ∧ ∀ x, ∃ y ∈ bits 1 d, r ^ (2 ^ j) ∣ x - y := by
    induction j with
    | zero =>
      obtain ⟨d, e, a⟩ := lift_cover f sur h
      refine ⟨d, by omega, fun x => ?_⟩
      obtain ⟨y, p, t⟩ := a (f x)
      exact ⟨
        _,
        p,
        by
          rw [pow_zero, pow_one, ← Ideal.mem_span_singleton, span]
          exact Ideal.Quotient.eq.mp t.symm
      ⟩
    | succ j ih =>
      obtain ⟨d, e, a⟩ := ih
      refine ⟨r ^ (2 ^ j) :: d, by simp [e, Nat.add_assoc], fun x => ?_⟩
      obtain ⟨_, p, u, g⟩ := a x
      obtain ⟨_, q, v, t⟩ := a u
      rw [bits, pow_succ, pow_mul]
      exact ⟨_, ⟨_, p, _, q, rfl⟩, v, by linear_combination g + r^(2^j) * t⟩
  obtain ⟨d, e, a⟩ := stage k
  refine ⟨d, by omega, fun x => ?_⟩
  obtain ⟨y, p, t⟩ := a x
  rw [nildepth r nil _ bound, zero_dvd_iff, sub_eq_zero] at t
  exact t.symm ▸ p

private theorem to_units [Finite A] (two : IsUnit (2 : A)) (l : List A)
    : ∃ d : List Aˣ, d.length = 2 * l.length ∧ bits 1 l ⊆ bits 1 (d.map Units.val) := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨d, len, h⟩ := ih
    obtain ⟨u, v, e⟩ := two_units two a
    refine ⟨u :: v :: d, by simp [len]; omega, ?_⟩
    rw [bits, List.map_cons, List.map_cons, bits, bits]
    rintro _ ⟨y, p, z, q, rfl⟩
    exact ⟨_, ⟨_, h p, _, h q, rfl⟩, z, ⟨_, h q, _, bits_zero _ _, by simp⟩, by rw [← e]; ring⟩

theorem unit_full
    [Finite A] [IsPrincipalIdealRing A]
    (two : IsUnit (2 : A))
    (k : ℕ) (bound : Nat.card A ≤ 2 ^ (2 ^ k))
    : ∃ l : List Aˣ, l.length = 8 * k ∧ Full (l.map Units.val) := by
  obtain ⟨b, e, p⟩ := principal_full k bound
  obtain ⟨l, g, h⟩ := to_units two b
  exact ⟨_, by omega, fun x => h (p x)⟩

end OAI.NumberTheory.RankCircuits.SQ.Sampling
