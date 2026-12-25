/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset
open scoped Classical BigOperators

variable {I J : Type*}

def mark (p : Prop) : ℝ := if p then 1 else 0

lemma mark.one {p} (hp : p) : mark p = 1 := ite_eq_left hp
lemma mark.zero {p} (hp : ¬p) : mark p = 0 := ite_eq_right hp
lemma mark.nn {p} : 0 ≤ mark p := by unfold mark; split <;> simp
lemma mark.le_one {p} : mark p ≤ 1 := by unfold mark; split <;> simp

lemma mark.or {p q r : Prop} (h : p → q ∨ r) : mark p ≤ mark q + mark r := by
  unfold mark
  split_ifs <;> first | tauto | norm_num

lemma mark.sum {p : Prop} {s : Finset I} {q : I → Prop}
    (h : p → ∃ i ∈ s, q i) :
    mark p ≤ ∑ i ∈ s, mark (q i) := by
  by_cases hp : p
  · obtain ⟨i, hi, hq⟩ := h hp
    rw [mark.one hp, ← mark.one hq]
    exact single_le_sum (f := fun i ↦ mark (q i)) (fun _ _ ↦ mark.nn) hi
  rw [mark.zero hp]
  exact sum_nonneg fun _ _ ↦ mark.nn

lemma sum_mark (s : Finset I) (p : I → Prop) [DecidablePred p] :
    ∑ i ∈ s, mark (p i) = #({i ∈ s | p i}) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [mark,h]

lemma mark.not (p : Prop) : mark (¬p) = 1 - mark p := by
  by_cases h : p <;> simp [mark,h]

lemma mark.mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  unfold mark
  split_ifs <;> first | tauto | norm_num

/-- A bounded-degree (reflexive symmetric) graph. -/
structure Web (I : Type*) (d : ℕ) where
  nb : I → Finset I
  refl : ∀ i, i ∈ nb i
  symm : ∀ {i j}, j ∈ nb i → i ∈ nb j
  degree : ∀ i, #(nb i) ≤ d

variable {d : ℕ} {τ : ℝ} [Fintype I]

/-- Weak expansion: no large rectangle avoiding edges. -/
def Web.Hits (G : Web I d) (τ : ℝ) : Prop :=
  ∀ (A B : I → Prop), (∀ i j, j ∈ G.nb i → ¬(A i ∧ B j)) → 𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ

variable [Nonempty I]

lemma Web.Hits.bound {G : Web I d} (g : G.Hits τ) (A B : I → Prop) :
    𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ + 𝔼 i, ∑ j ∈ G.nb i, mark (A i ∧ B j) := by
  let bad i := ∃ j ∈ G.nb i, A i ∧ B j
  let ok i := A i ∧ ¬ bad i
  have h := g ok B fun i j hj ⟨⟨hi, h⟩, hb⟩ ↦ h ⟨j, hj, hi, hb⟩
  refine le_trans ?_ (add_le_add h (expect_le_expect fun i _ ↦
    mark.sum (p := bad i) (fun x ↦ x)))
  rw [← expect_add_distrib]
  refine expect_le_expect fun i _ ↦ ?_
  rw [← Fintype.expect_const (ι := I) (mark (bad i)), ← expect_add_distrib]
  refine expect_le_expect fun j _ ↦ mark.or fun ⟨hi, hj⟩ ↦ ?_
  exact or_iff_not_imp_right.mpr fun h ↦ ⟨⟨hi, h⟩, hj⟩

/-- Hitting set for events of density ≥ τ, by counting length-`k` tuples. -/
private lemma greedy (ok : I → J → Prop)
    (k : ℕ) (s : Finset J) (hs : ∀ j ∈ s, τ ≤ 𝔼 i, mark (ok i j))
    (hk : (1 - τ)^k * #s < 1) :
    ∃ t : Finset I, #t ≤ k ∧ ∀ j ∈ s, ∃ i ∈ t, ok i j := by
  let bad j := Fintype.piFinset fun _ : Fin k ↦ ({i | ¬ok i j} : Finset I)
  have hlt : (#(s.biUnion bad) : ℝ) < #(univ : Finset (Fin k → I)) := by
    refine ((Nat.cast_le (α := ℝ)).mpr card_biUnion_le).trans_lt ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul s _ (((1 - τ) * Fintype.card I) ^ k) fun j hj ↦ ?_).trans_lt ?_
    · rw [Fintype.card_piFinset_const, Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((div_le_iff₀ (by positivity)).mp ?_) _
      simpa only [← sum_mark, ← Fintype.expect_eq_sum_div_card, mark.not, expect_sub_distrib,
        Fintype.expect_const] using sub_le_sub_left (hs j hj) 1
    · rw [nsmul_eq_mul, mul_pow, mul_left_comm (#s : ℝ), ← mul_assoc, card_univ,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hlt)
  refine ⟨univ.image f, card_image_le.trans (by simp), fun j hj ↦ ?_⟩
  by_contra! h
  exact hf (by simpa [bad] using ⟨j, hj, fun a ↦ h _ (mem_image_of_mem f (mem_univ a))⟩)

omit [Nonempty I] in
lemma pair_avg [Fintype J] (f : I × J → ℝ) :
    𝔼 x, f x = 𝔼 i, 𝔼 j, f (i,j) := by rw [← univ_product_univ, expect_product]

variable {b : ℕ}
private lemma sparse (hτ : τ ≤ 1) (hb : (1-τ)^b < (1/4 : ℝ)) :
    ∃ t : Finset (I × I), #t ≤ b * Fintype.card I ∧
      ∀ A B : I → Prop, (∀ i j, (i,j) ∈ t → ¬(A i ∧ B j)) →
        𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ := by
  let ok (x : I × I) (y : Set I × Set I) := x.1 ∈ y.1 ∧ x.2 ∈ y.2
  let s := {y | τ ≤ 𝔼 x, mark (ok x y)}.toFinset
  have miss : (1-τ)^(b * Fintype.card I) * #s < 1 := by
    have hn := s.card_le_univ
    rw [Fintype.card_prod, Fintype.card_set, ← mul_pow] at hn
    have hn' : (#s : ℝ) ≤ 4 ^ Fintype.card I := by exact_mod_cast hn
    have hp := sub_nonneg.mpr hτ
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn' (pow_nonneg hp _)) ?_
    rw [pow_mul, ← mul_pow]
    exact pow_lt_one₀ (by positivity) (by linarith) Fintype.card_ne_zero
  obtain ⟨t, ht, hs⟩ := greedy ok _ s (fun y h ↦ by simpa [s] using h) miss
  refine ⟨t, ht, fun A B h ↦ ?_⟩
  by_contra! hτ'
  let y : Set I × Set I := (A,B)
  have hy : τ ≤ 𝔼 x, mark (ok x y) := by rw [pair_avg]; exact hτ'.le
  obtain ⟨⟨i,j⟩, hij, hh⟩ := hs y (Set.mem_toFinset.mpr hy)
  exact h i j hij hh

omit [Nonempty I] in
lemma markov {p : I → Prop} {f : I → ℝ} {x y : ℝ}
    (hx : 0 < x) (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, p i → x ≤ f i)
    (hy : 𝔼 i, f i ≤ x * y) :
    𝔼 i, mark (p i) ≤ y := by
  refine le_of_mul_le_mul_left ?_ hx
  rw [mul_expect]
  refine le_trans (expect_le_expect fun i _ ↦ ?_) hy
  by_cases h : p i
  · simpa [mark.one h] using hp i h
  · simpa [mark.zero h] using hf i

private lemma web_aux (hτ : τ ≤ 1) (hb : (1-τ)^b < (1/4 : ℝ))
    (hd : 0 < d) (hd' : 2 * (b : ℝ) ≤ d * τ) :
    ∃ G : Web I (d+1), G.Hits (3*τ) := by
  obtain ⟨t, ht, hh⟩ := sparse (I := I) hτ hb
  let adj i j := (i,j) ∈ t ∨ (j,i) ∈ t
  let deg i := ∑ j, mark (adj i j)
  let bad i := (d : ℝ) < deg i
  have hb : 𝔼 i, mark (bad i) ≤ τ := by
    refine markov (x := d) (f := deg) (by positivity) (fun _ ↦ sum_nonneg fun _ _ ↦ mark.nn)
      (fun _ h ↦ le_of_lt h) (le_trans ?_ hd')
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
    have : ∑ i, ∑ j, mark ((i,j) ∈ t) = #t := by
      rw [← sum_product', univ_product_univ, sum_mark]
      simp
    refine le_trans (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
      mark.or (q := (i,j) ∈ t) (r := (j,i) ∈ t) id) ?_
    simp only [sum_add_distrib]
    rw [this, sum_comm, this, mul_assoc, two_mul]
    exact add_le_add (by exact_mod_cast ht) (by exact_mod_cast ht)
  let G : Web I (d+1) := {
    nb := fun i ↦ insert i ({j | ¬bad i ∧ ¬bad j ∧ adj i j} : Finset I)
    refl := fun _ ↦ mem_insert_self ..
    symm := by
      intro i j
      simp only [mem_insert, mem_filter_univ]
      rintro (h|⟨hi,hj,h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨hj,hi,or_comm.mp h⟩
    degree := by
      intro i
      refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
      by_cases h : bad i
      · simp [h]
      have hh : deg i ≤ d := le_of_not_gt h
      unfold deg at hh
      rw [sum_mark] at hh
      refine le_trans (card_le_card ?_) (Nat.cast_le.mp hh)
      intro j
      simp only [mem_filter_univ]
      exact fun hj ↦ hj.2.2
  }
  refine ⟨G, fun A B h ↦ ?_⟩
  let A' i := ¬bad i ∧ A i
  let B' i := ¬bad i ∧ B i
  have T := hh A' B' fun i j ht ⟨⟨hi,ha⟩,hj,hb⟩ ↦
    h i j (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hi,hj,Or.inl ht⟩)) ⟨ha,hb⟩
  have point i j : mark (A i ∧ B j) ≤ mark (A' i ∧ B' j) + (mark (bad i) + mark (bad j)) := by
    refine le_trans ?_ (add_le_add le_rfl (mark.or id))
    exact mark.or fun ⟨ha,hb⟩ ↦ or_iff_not_imp_right.mpr fun h ↦
      ⟨⟨(not_or.mp h).1,ha⟩,(not_or.mp h).2,hb⟩
  refine le_trans (expect_le_expect fun i _ ↦ expect_le_expect fun j _ ↦ point i j) ?_
  simp only [expect_add_distrib, Fintype.expect_const]
  linarith only [T,hb]

/-- Arbitrarily large weak expanders of uniformly bounded degree. -/
theorem Web.exists_hits (hτ : 0 < τ)
    : ∃ d, ∀ (I : Type*) [Fintype I] [Nonempty I], ∃ G : Web I d, G.Hits τ := by
  let x := min (τ / 3) 1
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨b, hb⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) (show 1 - x < 1 by linarith)
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * b / x)
  have hd' : (0 : ℝ) < d := lt_of_le_of_lt (by positivity) hd
  refine ⟨d + 1, fun I _ _ ↦ ?_⟩
  obtain ⟨G, h⟩ :=
    web_aux (I := I) (show x ≤ 1 from min_le_right ..) hb (Nat.cast_pos.mp hd')
      ((div_lt_iff₀ hx).mp hd).le
  exact ⟨G, fun A B he ↦ (h A B he).trans (by linarith only [show x ≤ τ/3 from min_le_left ..])⟩

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
