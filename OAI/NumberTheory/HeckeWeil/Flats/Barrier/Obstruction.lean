/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Adeled

/-!
# Two-place obstruction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Arith OAI.NumberTheory.HeckeWeil.T
open scoped Classical

variable {k : ℕ} {H : ExactPrice (Point k) ℚ}
variable {t : ℝ} {ht : 0 < t}
local notation "C" v:max => placeTariff v ht
variable {A : Type} [Finite A] {n : ℕ}
variable (hn : Nat.card A = 2 ^ n)
local notation "X" => Tip k → A

local notation "L" => deck k A
local notation "W" => returnRail (k := k) (A := A)

lemma join {v : Place ℚ} (small : t ≤ 1) {a : ℝ} {T U : (X) → ℚ}
    (hT : H.val L T + (C v).mass T ≤ bit a)
    (hU : H.val L U + (C v).mass U ≤ bit a) :
    Anchor.Bid H v ht L (T + U) ((a + (4 * k + 2)) * Real.log 2 - H.real L (T + U)) := by
  let D (i : Bool) := if i then T else U
  refine ⟨arena k, arena_ne, supp, Bool, inferInstance, D, by simp [D], fun i => ?_⟩
  have hw : OAI.NumberTheory.HeckeWeil.T.width (arena k) +
      (if v.IsInf then t else 0) ≤ 4 * k + 2 := by
    split <;> linarith [arena_width (k := k), Nat.cast_nonneg (α := ℝ) k]
  have hi : H.val L (D i) + (C v).mass (D i) ≤ bit a := by
    cases i
    · exact hU
    · exact hT
  refine hi.trans ?_
  rw [bit, WithBot.coe_le_coe, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right hw logTwo.le]

include hn

lemma cold_upper (T : (X) → ℚ) : H.val L T ≤ bit (2 * k * n) := by
  refine (upper hn H.toPrice _).trans (add_le_of_nonpos_left ?_)
  let := Fintype.ofFinite (X)
  rw [Tariff.mass_eq, Tariff.c_nonarch _ not_false, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  exact Finset.sup_le fun _ _ => Tariff.cold_scalar_nonpos _

/--
A cheap trip, even modulo small and divisible errors, is impossible.
Use the height obstruction first at infinity, then at infinity and at 2.
-/
theorem obstruction (D : Anchor H) (ht : 0 < t)
    {z m : ℕ} {a : ℝ}
    (f : (X) → ℚ)
    (hnear : ∀ x, Near z (W x) (f x)) (hf : ∀ x, |f x| ≤ 2 ^ m) (ha : Paid (railView k A) f a)
    (small : t ≤ 1) (nk : t * n ≤ 1) (save : a + t * (m + k * n) ≤ 2 * k * n - 3 * (4 * k + 2))
    (acc : 3 * (4 * k + 2) ≤ t * (z - k * n))
    : False := by
  choose d h using hnear
  let g (x : X) := (2 : ℚ) ^ z * d x
  let u := W - g
  have low (x) : |(u - f) x| ≤ 2 ^ (-(z : ℤ)) := by
    simpa only [Pi.sub_apply, u, g, sub_right_comm (W x)] using h x
  have hi (x) : ∃ n : ℤ, u x = n := by
    have : ∃ n : ℤ, W x = n := by
      unfold returnRail
      split
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    obtain ⟨n, e⟩ := this
    exact ⟨n - 2 ^ z * d x, by simp [u, g, e]⟩
  let b : ℝ := 2 * k * n - 3 * (4 * k + 2)
  have card : Nat.card (X) = 2 ^ (2 * (k * n)) := by rw [grid_card hn, mul_assoc]
  have hx : H.val L u ≤ bit (b + (4 * k + 2)) := by
    apply integral_inf (ht := ht) D
    · intro x
      obtain ⟨j, e⟩ := hi x
      rw [e]
      exact isIntegral_intCast _
    rw [show u = f + (u - f) by abel]
    apply join small
    · rw [← view] at ha
      refine (add_le_add (bound ha)
        (mass_inf (Place.isInf_inf default) card (z := (m : ℤ)) (by simpa))).trans ?_
      rw [← bit_add, bit_le_bit, Int.cast_natCast, Nat.cast_mul]
      exact save
    · refine (add_le_add (cold_upper hn _) (mass_inf (Place.isInf_inf default) card low)).trans ?_
      rw [← bit_add, bit_le_bit, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
      unfold b
      linarith
  let w : PPlace ℚ 2 := Classical.ofNonempty
  let v := w.place
  have hv : ¬v.IsInf := w.not_isInf
  have hv' : v.abv 2 = 2⁻¹ := by simpa [v] using w.abv_p
  have high (x) : v.abv (g x) ≤ 2 ^ (-(z : ℤ)) := by
    rw [show g x = (2 : ℚ) ^ z * d x by rfl, map_mul, map_pow, hv', zpow_neg, zpow_natCast,
      ← inv_pow]
    exact mul_le_of_le_one_right (by positivity)
      (IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv) (map_neg_eq_map v.abv)
        (v.isNonarchimedean hv))
  have cheap : H.val L W ≤ bit (((b + (4 * k + 2)) + (4 * k + 2)) + k) := by
    have hint (x : X) : IsIntegral ℤ (W x) := by
      unfold returnRail
      split
      · exact isIntegral_one
      · exact isIntegral_zero
    apply two_places (ht := ht) D hint hv
    · have unit (x : X) : |W x| ≤ 2 ^ (0 : ℤ) := by
        unfold returnRail
        split <;> simp
      refine (mass_inf (Place.isInf_inf default) card unit).trans (bit_le_bit.mpr ?_)
      rw [Int.cast_zero, zero_add, Nat.cast_mul, mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) nk
    · rw [show W = u + g from (sub_add_cancel W g).symm]
      apply join small
      · have hm x : v.abv (u x) ≤ 2 ^ (0 : ℤ) := by
          obtain ⟨j, e⟩ := hi x
          rw [e, zpow_zero]
          exact IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv)
            (map_neg_eq_map v.abv) (v.isNonarchimedean hv)
        refine (add_le_add hx (mass_fin hv hm)).trans ?_
        simp [bit_zero]
      · refine (add_le_add (cold_upper hn _) (mass_fin hv high)).trans ?_
        rw [← bit_add, bit_le_bit, Int.cast_neg, Int.cast_natCast]
        unfold b
        linarith [show (0 : ℝ) ≤ t * (k * n) by positivity, Nat.cast_nonneg (α := ℝ) k]
  have eq : H.val L W = bit (2 * k * n) := rail hn H.toPrice (by simp) (RingHom.id ℚ)
  rw [eq, bit_le_bit] at cheap
  unfold b at cheap
  linarith [Nat.cast_nonneg (α := ℝ) k]

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
