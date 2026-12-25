/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Near

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

/-- Integer multiple of a (possibly negative) power of two. -/
def Ent (e : ℤ) (x : ℚ) : Prop := ∃ d : ℤ, x = 2 ^ e * d

/--
Bounds for both tails of an exact sum, where test functions may also depend
on side information `s i : α`. lo and hi are counters; terms with low lo and low
hi are good (e.g., cheap). L and H are accuracy rates on their respective tails.
Bounds use the mass m; masses add when multiplying, as do the counters.
-/
structure BalanceWith
    (α : Type) (L H m : ℕ) {ι : Type} [Fintype ι] (s : ι → α) (lo hi : ι → ℕ) (f : ι → ℚ)
    : Prop where
  low (t : α → ℕ → ℚ) (c : ℤ)
    : (∀ k l, |t k l| ≤ 2 ^ (c + ↑(L * l))) → |∑ i, f i * t (s i) (lo i)| ≤ 2 ^ (c + m)
  high (t : α → ℕ → ℕ → ℚ) (c : ℤ)
    : (∀ k l h, Ent (c - ↑(H * h)) (t k l h))
      → Ent (c - ↑(L * m)) (∑ i, f i * t (s i) (lo i) (hi i))

/-- Bounds for both tails of an exact sum (no side information). -/
abbrev Balance (L H m : ℕ) {ι : Type} [Fintype ι] (lo hi : ι → ℕ) (f : ι → ℚ) : Prop :=
  BalanceWith Unit L H m (fun _ => ()) lo hi f

namespace Ent

variable {e d : ℤ} {x y : ℚ}

theorem zero : Ent e 0 := ⟨0, by simp⟩
theorem one : Ent 0 1 := ⟨1, by simp⟩
theorem whole {x : ℚ} (h : ∃ d : ℤ, x = d) : Ent 0 x := by simpa [Ent]
theorem int (d : ℤ) : Ent 0 d := whole ⟨_, rfl⟩
theorem power : Ent e (2 ^ e) := ⟨1, by simp⟩

theorem mul (h : Ent e x) (j : Ent d y) : Ent (e + d) (x * y) := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := j
  exact ⟨i * j, by push_cast; rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring⟩

theorem mono (h : Ent e x) (le : d ≤ e) : Ent d x := by
  obtain ⟨i, rfl⟩ := h
  use 2 ^ (e - d).toNat * i
  push_cast
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    show d + (e - d).toNat = e by omega]

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℚ} (h : ∀ i, Ent e (f i)) : Ent e (∑ i, f i) := by
  choose d hd using h
  exact ⟨∑ i, d i, by simp [hd, Finset.mul_sum]⟩

end Ent

namespace BalanceWith

open scoped Classical
variable
  {α : Type} {L H m n z : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {s : ι → α} {s' : κ → α} {lo hi : ι → ℕ} {lo' hi' : κ → ℕ} {f : ι → ℚ} {g : κ → ℚ}

theorem mono (h : BalanceWith α L H m s lo hi f) (le : m ≤ n) : BalanceWith α L H n s lo hi f where
  low t c r := (h.low t c r).trans (pow2_zmono (by omega))
  high t c r := (h.high t c r).mono (by gcongr)

/-- Invariance under regrouping terms by counters and side information. -/
theorem regroup
    (h : BalanceWith α L H m s lo hi f)
    (eq
      : ∀ t : α → ℕ → ℕ → ℚ, ∑ j, g j * t (s' j) (lo' j) (hi' j) = ∑ i, f i * t (s i) (lo i) (hi i))
    : BalanceWith α L H m s' lo' hi' g where
  low t c r := by rw [eq (fun k l _ => t k l)]; exact h.low t c r
  high t c r := by rw [eq]; exact h.high t c r

theorem zero : BalanceWith α L H m s lo hi (fun _ => 0) where
  low _ _ _ := by simp only [zero_mul, Finset.sum_const_zero, abs_zero]; positivity
  high _ _ _ := by simp [Ent.zero]

theorem fixed (h : Balance L H m lo hi f) (k : α) (cst : ∀ i, s i = k)
    : BalanceWith α L H m s lo hi f where
  low t c r := by simp only [cst]; exact h.low (fun _ => t k) c fun _ => r k
  high t c r := by simp only [cst]; exact h.high (fun _ => t k) c fun _ => r k

/-- Filter by side information to recover a plain `Balance` bound. -/
theorem filter (h : BalanceWith α L H m s lo hi f) (P : α → Prop) [DecidablePred P]
    : Balance L H m lo hi (fun i => if P (s i) then f i else 0) where
  low t c r := by
    simpa [mul_ite, ite_mul] using
      h.low
        (fun k l => if P k then t () l else 0)
        c
        fun k l => by split; exact r () _; rw [abs_zero]; positivity
  high t c r := by
    simpa [mul_ite, ite_mul] using
      h.high
        (fun k l u => if P k then t () l u else 0)
        c
        fun k l u => by split; exact r () _ _; exact Ent.zero

/--
For high lo, appeal to absolute value bound. Then among the rest
consider high hi, using the divisibility bound.
-/
theorem cut
    (h : BalanceWith α L H m s lo hi f)
    (b : ℕ) (le : z + m ≤ L * (b + 1)) (div : z + L * m ≤ H * (b + 1))
    : Near z (∑ i, f i) (∑ i, if lo i ≤ b ∧ hi i ≤ b then f i else 0) := by
  let sl (_ : α) (l : ℕ) : ℚ := if l ≤ b then 0 else 1
  let d (_ : α) (l u : ℕ) : ℚ := if l ≤ b ∧ b < u then 1 else 0
  have low :=
    h.low sl (- ↑(z + m)) fun _ l => by
      unfold sl
      split
      · rw [abs_zero]; positivity
      · have : z + m ≤ L * l := le.trans (Nat.mul_le_mul_left _ (by omega))
        rw [abs_one, ← zpow_zero (2 : ℚ)]
        exact pow2_zmono (by omega)
  have high :=
    h.high d (↑(z + L * m)) fun _ l u => by
      unfold d
      split
      · have : z + L * m ≤ H * u := div.trans (Nat.mul_le_mul_left _ (by omega))
        exact Ent.one.mono (by omega)
      · exact Ent.zero
  rw [show - ↑(z + m) + (m : ℤ) = -z by omega] at low
  rw [show (↑(z + L * m) : ℤ) - ↑(L * m) = z by omega] at high
  obtain ⟨i, hi'⟩ := high
  rw [zpow_natCast] at hi'
  refine ⟨i, ?_⟩
  rw [← hi', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  convert low using 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hl : lo j ≤ b <;> by_cases hu : hi j ≤ b
    <;> simp [sl, d, hl, hu, ← not_le (a := hi j), -not_le]

/--
Independent product: tests on total counters can be applied
first in one argument and then in the other.
-/
theorem pair [Add α] (hf : BalanceWith α L H m s lo hi f) (hg : BalanceWith α L H n s' lo' hi' g)
    : BalanceWith α L H (m + n)
      (fun p : ι × κ => s p.1 + s' p.2)
      (fun p => lo p.1 + lo' p.2)
      (fun p => hi p.1 + hi' p.2)
      (fun p => f p.1 * g p.2) := by
  constructor
  · intro t c ht
    let t' k l := ∑ j, g j * t (k + s' j) (l + lo' j)
    have hu k l : |t' k l| ≤ 2 ^ (c + n + ↑(L * l)) := by
      rw [add_right_comm]
      apply hg.low (fun z b => t (k + z) (l + b))
      intro z b
      simpa only [Nat.mul_add, Nat.cast_add, add_assoc] using ht (k + z) (l + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c + ↑(m + n) = c + n + m by omega]
    exact hf.low t' _ hu
  · intro t c ht
    let t' k l u := ∑ j, g j * t (k + s' j) (l + lo' j) (u + hi' j)
    have hu k l u : Ent (c - ↑(L * n) - ↑(H * u)) (t' k l u) := by
      rw [sub_right_comm]
      apply hg.high (fun z a b => t (k + z) (l + a) (u + b))
      intro z a b
      simpa only [Nat.mul_add, Nat.cast_add, sub_add_eq_sub_sub] using ht (k + z) (l + a) (u + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c - ↑(L * (m + n)) = c - ↑(L * n) - ↑(L * m) by rw [Nat.mul_add]; omega]
    exact hf.high t' _ hu

theorem unit [Zero α] [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : Ent (- ↑(L * m)) x)
    : BalanceWith α L H m (fun _ : ι => 0) (fun _ => 0) (fun _ => 0) (fun _ => x) where
  low t c ht := by
    rw [Fintype.sum_unique, abs_mul]
    have t0 : |t 0 0| ≤ 2 ^ c := by simpa using ht 0 0
    rw [add_comm, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    exact mul_le_mul b t0 (by positivity) (by positivity)
  high t c ht := by
    rw [Fintype.sum_unique]
    exact (e.mul (by simpa using ht 0 0 0)).mono (by omega)

theorem scalar
    [AddZeroClass α]
    (h : BalanceWith α L H m s lo hi f)
    {x : ℚ} (b : |x| ≤ 2 ^ n) (e : Ent (- ↑(L * n)) x)
    : BalanceWith α L H (n + m) s lo hi (fun i => x * f i) :=
  ((unit (ι := Unit) b e).pair h).regroup fun _ => by simp [Fintype.sum_prod_type]

/-- Independent products preserve both bounds. -/
theorem pi
    [AddCommMonoid α]
    {ι : Type} [Fintype ι]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {s : ∀ i, J i → α} {lo hi : ∀ i, J i → ℕ}
    (h : ∀ i, BalanceWith α L H (mass i) (s i) (lo i) (hi i) (f i))
    [Fintype (∀ i, J i)]
    : BalanceWith α L H (∑ i, mass i)
      (fun x : ∀ i, J i => ∑ i, s i (x i))
      (fun x => ∑ i, lo i (x i))
      (fun x => ∑ i, hi i (x i))
      (fun x => ∏ i, f i (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact unit (by norm_num) (by simpa using Ent.one)
  · let i : ι := Classical.ofNonempty
    have tail := pi (fun j : {j // j ≠ i} => h j.val)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    refine ((h i).pair tail).regroup fun t => ?_
    refine Fintype.sum_equiv (Equiv.piSplitAt i J) _ _ fun x => ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => s j (x j)) i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => lo j (x j)) i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => hi j (x j)) i]
    rfl
termination_by Fintype.card ι
decreasing_by exact Fintype.card_subtype_lt (x := i) (by simp)

/--
Combining certificates in parallel sums (rather than products)
costs only the number of bits indexing the sum.
-/
theorem sigma
    {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {s : ∀ i, J i → α} {lo hi : ∀ i, J i → ℕ}
    (h : ∀ i, BalanceWith α L H m (s i) (lo i) (hi i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n)
    : BalanceWith α L H n
      (fun p : Σ i, J i => s p.1 p.2)
      (fun p => lo p.1 p.2)
      (fun p => hi p.1 p.2)
      (fun p => f p.1 p.2) := by
  constructor
  · intro t c ht
    rw [Fintype.sum_sigma]
    exact abs_sum_bits_int (fun i => (h i).low t c ht) (by omega)
  · intro t c ht
    rw [Fintype.sum_sigma]
    exact Ent.sum fun i => ((h i).mono (show m ≤ n by omega)).high t c ht

theorem sum
    {f : κ → ι → ℚ} (h : ∀ j, BalanceWith α L H m s lo hi (f j))
    (le : Nat.clog 2 (Nat.card κ) + m ≤ n)
    : BalanceWith α L H n s lo hi (fun i => ∑ j, f j i) :=
  (sigma h le).regroup fun t => by
    rw [Fintype.sum_sigma, Finset.sum_comm (f := fun j i => f j i * t (s i) (lo i) (hi i))]
    simp [Finset.sum_mul]

/-- Termwise bound implies the high part of a certificate. -/
theorem high_of_ent
    (h : ∀ i, Ent (↑(H * hi i) - ↑(L * m)) (f i))
    (t : α → ℕ → ℕ → ℚ) (c : ℤ) (ht : ∀ k l j, Ent (c - ↑(H * j)) (t k l j))
    : Ent (c - ↑(L * m)) (∑ i, f i * t (s i) (lo i) (hi i)) :=
  Ent.sum fun i => ((h i).mul (ht _ _ _)).mono (by omega)

end BalanceWith

namespace Balance

variable
  {L H m n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {lo hi : ι → ℕ} {lo' hi' : κ → ℕ} {f : ι → ℚ} {g : κ → ℚ}

theorem mono (h : Balance L H m lo hi f) (le : m ≤ n) : Balance L H n lo hi f :=
  BalanceWith.mono h le

/-- Invariance under regrouping terms by counters. -/
theorem transfer
    (h : Balance L H m lo hi f)
    (eq : ∀ t : ℕ → ℕ → ℚ, ∑ j, g j * t (lo' j) (hi' j) = ∑ i, f i * t (lo i) (hi i))
    : Balance L H m lo' hi' g :=
  BalanceWith.regroup h fun t => eq (t ())

theorem unit [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : Ent (- ↑(L * m)) x)
    : Balance L H m (fun _ : ι => 0) (fun _ => 0) (fun _ => x) :=
  BalanceWith.unit b e

theorem pi
    {ι : Type} [Fintype ι]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {lo hi : ∀ i, J i → ℕ}
    (h : ∀ i, Balance L H (mass i) (lo i) (hi i) (f i))
    [Fintype (∀ i, J i)]
    : Balance L H (∑ i, mass i)
      (fun x : ∀ i, J i => ∑ i, lo i (x i))
      (fun x => ∑ i, hi i (x i))
      (fun x => ∏ i, f i (x i)) := by
  convert BalanceWith.pi h

theorem sum
    {f : κ → ι → ℚ} (h : ∀ j, Balance L H m lo hi (f j)) (le : Nat.clog 2 (Nat.card κ) + m ≤ n)
    : Balance L H n lo hi (fun i => ∑ j, f j i) :=
  BalanceWith.sum h le

theorem high_of_ent
    (h : ∀ i, Ent (↑(H * hi i) - ↑(L * m)) (f i))
    (t : Unit → ℕ → ℕ → ℚ) (c : ℤ) (ht : ∀ k l j, Ent (c - ↑(H * j)) (t k l j))
    : Ent (c - ↑(L * m)) (∑ i, f i * t () (lo i) (hi i)) :=
  BalanceWith.high_of_ent h t c ht

end Balance
end OAI.NumberTheory.HeckeWeil.Flats
