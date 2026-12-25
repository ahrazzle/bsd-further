/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Layout
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.RestrictSigns
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.DiscreteCompare

/-!
# Lower bound on width in the slot experiment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

open Finset
variable {n g h D : ℕ}
local notation "P" => Slots g h
local notation "R" => (Fintype.card P : ℝ)
local notation "F" => (count g h : ℝ)
local notation "I" => Positions g h

/-- Bit board. -/
abbrev Board (n g h : ℕ) := Slots g h × Fin n → ZMod 2

variable (L : Layout n g h D) (x y : Board n g h)

/-- Raw dot product. -/
def rawSlot (p : P) (i : Fin D) : ℝ := ∑ t, signVal (x (p,t)) * signVal (y (L.π i p,t))

/-- Normalized charge for each slot. -/
def slot (p : P) (i : Fin D) : ℝ := rawSlot L x y p i / (√F * √n)

def diffCount (p q : P) := (univ.filter fun t => y (p, t) ≠ y (q, t)).card

theorem expect_power_diff {p q : P} (ne : p ≠ q)
    : (𝔼 y : Board n g h, (1/2 : ℝ) ^ diffCount y p q) = (3 / 4) ^ n := by
  let d (z : Board n g h) (t) := z (p,t) - z (q,t)
  let u (a : ZMod 2) : ℝ := if a ≠ 0 then 1/2 else 1
  have surj : Function.Surjective d := fun w =>
    ⟨fun k => if k.1 = p then w k.2 else 0, funext fun t => by simp [d, ne.symm]⟩
  have add : ∀ x z, d (x+z) = d x + d z := by
    intro x z; funext t; simp only [d, Pi.add_apply]; abel
  have eq (z) : (1/2 : ℝ) ^ diffCount z p q = ∏ t, u (d z t) := by
    simp only [u,d,Ne,sub_eq_zero,← prod_filter,prod_const,diffCount]
  have k : ∑ a, u a = 3/2 := by
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide]
    norm_num [u]
  simp_rw [eq]
  rw [expect_comp_surjective _ surj add (fun w => ∏ t, u (w t)), Fintype.expect_eq_sum_div_card,
    ← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod 2) => u a)]
  simp only [k, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat, ← div_pow]
  norm_num

def choices (p : P) := univ.filter fun z : Label n × Label n => L.read p z.1 ≠ L.read p z.2

/-- Charge distinct outputs whose bit sequences are too close. -/
def debt (p : P) : ℝ :=
  ∑ z ∈ choices L p, 2 ^ bits n * (1/2)^diffCount y (L.read p z.1) (L.read p z.2)

theorem debt_nonneg (p : P) : 0 ≤ debt L y p := sum_nonneg fun _ _ => by positivity

theorem debt_expect (p : P) : (𝔼 y, debt L y p) ≤ 1/16 := by
  have b : 1 ≤ bits n := (Nat.one_le_pow 16 10 (by decide)).trans (L.large.trans L.bits_ge)
  unfold debt; rw [expect_sum_comm]
  apply le_trans (b := ∑ _z ∈ choices L p, (2 : ℝ)^bits n * (3/4)^(64*bits n))
  · refine sum_le_sum fun z hz => ?_
    rw [← mul_expect, expect_power_diff (mem_filter.mp hz).2]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (bits_le n)) (by positivity)
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)).trans
  rw [Fintype.card_prod, card_label, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_mul, pow_mul, ← mul_pow, ← mul_pow (2 : ℝ) ((3/4)^64), ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (by norm_num : (2:ℝ)^8 * 2^8 * (2 * (3/4)^64) ≤ 1/16)
    _).trans (by simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) b)

theorem debt_local (p : P) (i j)
    : (if L.π i p = L.π j p then 0 else (bits n : ℝ))
      ≤ diffCount y (L.π i p) (L.π j p) + bits n * debt L y p := by
  have dp := debt_nonneg L y p
  split
  · positivity
  · rename_i ne
    rcases le_total (bits n) (diffCount y (L.π i p) (L.π j p)) with ge | lt
    · exact le_add_of_le_of_nonneg (by exact_mod_cast ge) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      apply le_mul_of_one_le_right (by positivity)
      have m : (L.label i p,L.label j p) ∈ choices L p := by simp [choices, L.spec, ne]
      unfold debt
      refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) m)
      rw [L.spec, L.spec, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        one_mul]
      gcongr
      norm_num

def probes (z : P × Fin n) (i : Fin D) : ZMod 2 := y (L.π i z.1, z.2)

theorem separates (good : ∑ p, debt L y p ≤ R / 8)
    : Discrete.Separates (probes L y) univ (1 / 1024 * Fintype.card (P × Fin n)) := by
  intro i j ne
  have ct
      : (univ.filter fun z => probes L y z i ≠ probes L y z j).card
        = ∑ p, diffCount y (L.π i p) (L.π j p) := by
    simp_rw [diffCount, card_filter, Fintype.sum_prod_type, probes]
  rw [ct, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have loc (p)
      : (if L.π i p ≠ L.π j p then (bits n : ℝ) else 0)
        ≤ diffCount y (L.π i p) (L.π j p) + bits n * debt L y p := by
    simpa using debt_local L y p i j
  have hs := sum_le_sum (s := univ) fun p _ => loc p
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  have f := (Nat.cast_le (α := ℝ)).mpr (L.far ne)
  have b := (Nat.cast_le (α := ℝ)).mpr L.bits_lower
  push_cast at f b
  have nz : (0 : ℝ) ≤ bits n := by positivity
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ R by positivity),
    mul_le_mul_of_nonneg_left good nz, mul_le_mul_of_nonneg_right f nz]

variable [NeZero n] [NeZero g] [NeZero h]
variable {W : (Fin D → ℝ) → ℝ}

theorem slot_scale
    : (√F * √n) • ∑ p, slot L x y p = ∑ z, signVal (x z) • signVec (probes L y z) := by
  have fp : 0 < count g h := NeZero.pos _
  have np : 0 < n := NeZero.pos _
  rw [smul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  ext i
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, slot]
  rw [mul_div_cancel₀ _ (by positivity)]
  rfl

theorem width_slot_single
    (hw : Discrete.Width W) (a : Fin D → ZMod 2) (good : ∑ p, debt L y p ≤ R / 8)
    : 2 * (W (signVec a) / 10 ^ 10) ≤ 𝔼 x, W (∑ p, slot L x y p) := by
  have fp : 0 < count g h := NeZero.pos _
  have np : 0 < n := NeZero.pos _
  have q := hw.compare (by norm_num) (by norm_num) (separates L y good) a
  apply le_of_mul_le_mul_left _ (show 0 < √F * √n by positivity)
  rw [mul_expect]
  have scale (x)
      : √F * √n * W (∑ p, slot L x y p) = W (∑ z, signVal (x z) • signVec (probes L y z)) := by
    rw [← slot_scale, hw.smul, abs_of_pos (by positivity)]
  simp_rw [scale]
  refine le_trans ?_ q
  have e : √F * √n ≤ 2 * √(Fintype.card (P × Fin n)) := by
    rw [Fintype.card_prod, Fintype.card_fin, count, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [← sqrt_mul (by positivity), mul_assoc, sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    gcongr
    exact sqrt_le_iff.mpr (by norm_num)
  have wa := hw.nonneg (signVec a)
  linarith [mul_le_mul_of_nonneg_right e wa,
    mul_nonneg wa (sqrt_nonneg (Fintype.card (P × Fin n) : ℝ))]

theorem width_slot (hw : Discrete.Width W) (a : Fin D → ZMod 2)
    : W (signVec a) / 10 ^ 10 ≤ 𝔼 y, 𝔼 x, W (∑ p, slot L x y p) := by
  let c := W (signVec a) / 10 ^ 10
  have cp : 0 ≤ c := div_nonneg (hw.nonneg _) (by positivity)
  have rp : 0 < R := by exact_mod_cast Fintype.card_pos
  have h (y) : R * (2 * c) ≤ R * (𝔼 x, W (∑ p, slot L x y p)) + (∑ p, debt L y p) * (16 * c) := by
    by_cases good : ∑ p, debt L y p ≤ R / 8
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (width_slot_single L y hw a good) rp.le)
        (mul_nonneg (sum_nonneg fun _ _ => debt_nonneg ..) (by positivity))
    · apply le_add_of_nonneg_of_le (mul_nonneg rp.le (expect_nonneg fun _ _ => hw.nonneg _))
      linarith [mul_le_mul_of_nonneg_right (not_le.mp good).le cp]
  have q := expect_le_expect (s := univ) fun y _ => h y
  rw [expect_const univ_nonempty, expect_add_distrib, ← mul_expect, ← expect_mul, expect_sum_comm]
    at q
  have d := sum_le_sum (s := univ) fun p _ => debt_expect L p
  rw [sum_const, card_univ, nsmul_eq_mul] at d
  apply le_of_mul_le_mul_left _ rp
  change R * c ≤ _
  linarith [mul_le_mul_of_nonneg_right d cp]

omit [NeZero n] [NeZero g] [NeZero h]

def fullCharge (s : Select g h) (z : Fin n → Signs I) (i : Fin D) : ℝ :=
  pooled (L.finalPerm s i) z / √n

def restrict (z : Fin n → Signs I) : Board n g h × Board n g h :=
  (fun p => (z p.2).1 (sides (.inl p.1)), fun p => (z p.2).2 (sides (.inr p.1)))

theorem expect_restrict (r : Board n g h → Board n g h → ℝ)
    : (𝔼 z, r (restrict z).1 (restrict z).2) = 𝔼 y, 𝔼 x, r x y := by
  conv_rhs => rw [expect_comm, ← expect_product', univ_product_univ]
  refine expect_comp_surjective restrict ?_ (fun _ _ => rfl) (fun d => r d.1 d.2)
  intro d
  let v : Fin n → Signs I := fun t => (
    fun i => Sum.elim (fun p => d.1 (p, t)) 0 (sides.symm i),
    fun i => Sum.elim 0 (fun p => d.2 (p, t)) (sides.symm i)
  )
  exact ⟨v, by ext <;> simp [restrict,v]⟩

def toggle (s : Select g h) : Fin n → Signs I := fun _ =>
  (fun k => Sum.elim (fun p => if p ∈ selected s then 0 else 1) (fun _ => 1) (sides.symm k), 0)

theorem charge_toggle (s) (z : Fin n → Signs I)
    : fullCharge L s z + fullCharge L s (z + toggle s)
      = (2 : ℝ) • ∑ p ∈ selected s, slot L (restrict z).1 (restrict z).2 p := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_apply, fullCharge, pooled,
    single, slope, slot, rawSlot, Positions, Fintype.card_fin, div_eq_mul_inv, ← sum_mul]
  rw [← add_mul, ← add_mul, mul_assoc, ← mul_inv, ← mul_assoc 2, ← sum_add_distrib]
  congr 1
  conv_rhs => rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_add_distrib, ← Equiv.sum_comp sides, Fintype.sum_sum_type]
  simp only [toggle, Pi.add_apply, Prod.fst_add, Prod.snd_add, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, signVal_add, signVal_one, mul_neg_one,
    neg_mul, add_neg_cancel, sum_const_zero]
  rw [mul_sum]
  conv_rhs =>
    rw [show selected s = univ.filter (· ∈ selected s) by ext; simp, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ selected s <;>
    simp [hp, restrict, L.finalPerm_sides, flipSelected, two_mul]

/--
Width on selected slots is retained by final permutations, by flipping
the x signs outside those slots.
-/
theorem width_full (hw : Discrete.Width W) (s)
    : (𝔼 y, 𝔼 x, W (∑ p ∈ selected s, slot L x y p)) ≤ 𝔼 z, W (fullCharge L s z) := by
  rw [← expect_restrict (fun x y => W (∑ p ∈ selected s, slot L x y p))]
  conv_rhs => rw [expect_pair (Equiv.addRight (toggle s))]
  apply expect_le_expect
  intro z _
  have h := hw.add (fullCharge L s z) (fullCharge L s (z + toggle s))
  rw [charge_toggle, hw.smul, abs_of_pos (by norm_num)] at h
  exact (le_div_iff₀' (by norm_num)).mpr h

end OAI.NumberTheory.BSD.RADCOM.Permutations
