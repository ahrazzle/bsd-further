/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Folner

open Filter Finset Classical

/-- A sequence of polynomial growth exhibits arbitrarily small
multiplicative growth across any fixed step. -/
lemma slow_growth (d H : ℕ) {r : ℝ} (hr : 1 < r) (f : ℕ → ℕ) (hf : 0 < f 0)
    (hp : ∀ n, f n ≤ (n + 1) ^ d) : ∃ n, (f (n + H) : ℝ) < r * f n := by
  have hr' : 0 < r := one_pos.trans hr
  by_contra! hg
  have hge (k : ℕ) : r ^ k ≤ (f (H * k) : ℝ) := by
    induction k with
    | zero => simpa using (Nat.one_le_cast.mpr hf : 1 ≤ (f 0 : ℝ))
    | succ k ih =>
      rw [pow_succ', Nat.mul_succ]
      exact (mul_le_mul_of_nonneg_left ih hr'.le).trans (hg _)
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul
    (((H : ℝ) + 1) ^ d)
  rw [mul_zero] at hlim
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds one_pos))).exists
  rw [← mul_div_assoc, div_lt_one (pow_pos hr' _), ← mul_pow] at h
  refine h.not_ge ((hge k).trans ?_)
  exact_mod_cast (hp (H * k)).trans (Nat.pow_le_pow_left
    (by rw [add_mul, one_mul]; omega : H * k + 1 ≤ (H + 1) * k) d)

variable {G ι : Type} [AddCommMonoid G] [DecidableEq G] [Fintype ι]

/-- Box sums in directions δ. -/
def cube (δ : ι → G) (n : ℕ) : Finset G :=
  univ.image fun k : ι → Fin (n + 1) => ∑ i, (k i).val • δ i

lemma cube_nonempty (δ : ι → G) (n) : (cube δ n).Nonempty :=
  univ_nonempty.image _

lemma slow_cube (δ : ι → G) (H : ℕ) {r} (hr : 1 < r) :
    ∃ n, (#(cube δ (n + H)) : ℝ) < r * #(cube δ n) := by
  refine slow_growth (Fintype.card ι) H hr (fun n => #(cube δ n))
    (card_pos.mpr (cube_nonempty ..)) ?_
  intro n
  refine card_image_le.trans ?_
  simp [Fintype.card_pi]

variable {δ : ι → G} {n m : ℕ} {x : G}

lemma cube_mono (h : n ≤ m) : cube δ n ⊆ cube δ m := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨fun i => ⟨(k i).val, by omega⟩, mem_univ _, rfl⟩

lemma cube_add (hx : x ∈ cube δ n) (i) (h : n < m) : x + δ i ∈ cube δ m := by
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨fun j => ⟨(k j).val + if i = j then 1 else 0, by split <;> omega⟩,
    mem_univ _, ?_⟩
  simp [add_smul, ite_smul, sum_add_distrib]

end OAI.NumberTheory.BSD.RADCOM.Folner
