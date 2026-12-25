/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Word
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Gain
import OAI.NumberTheory.HammingConcentration

/-! Concentration for smoothed box prices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Box

open Finset

variable {n b : ℕ}

/-- Distances bounded by scaled sqrt normalized Hamming. -/
def Smooth (A : ℝ) (p : Price ℚ (Word n b)) : Prop := ∀ x y, hop p x y ≤ A ^ 2 / n * H x y

lemma diameter {A} {p : Price ℚ (Word n b)} (pos : 0 < A) (h : Smooth A p)
    (np : 0 < n) (x y) : p.d x y ≤ A := by
  refine le_of_sq_le_sq ((h x y).trans ?_) pos.le
  have t : (H x y : ℝ) ≤ n := by exact_mod_cast max_h x y
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans (by field_simp; exact le_rfl)

open Filter

/-- Translating preserves Hamming distance, so the two endpoints contribute equally
to the square-root modulus. Squaring the wire distance costs at most twice the diameter. -/
lemma calm [Laws] {A e : ℝ} (pos : 0 < A) (ep : 0 < e) :
    ∀ᶠ n in atTop, ∀ b, ∀ p : Price ℚ (Word n b), Smooth A p → Concentrated p e := by
  let C := 4 * A ^ 2
  have large := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0, large.eventually_ge_atTop (4 * C / e)]
    with n np hn b p h a
  let t := Real.sqrt (Real.sqrt n)
  have tp : 0 < t := by unfold t; positivity
  have ht : (n : ℝ) = t ^ 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  let f x := hop p x (x + a)
  have bound x y : p.d x y ≤ A * (Real.sqrt (H x y) / t ^ 2) := by
    apply le_of_sq_le_sq ((h x y).trans_eq ?_) (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ht]
    ring
  have mod x y : f x - f y ≤ C * (Real.sqrt (H x y) / t ^ 2) := by
    have d := bound (x + a) (y + a)
    rw [H_offset] at d
    have diff := d_rect p x y (y + a) (x + a)
    rw [d_comm p (y + a) (x + a)] at diff
    unfold f hop C
    rw [sq_sub_sq, mul_comm]
    have delta : p.d x (x + a) - p.d y (y + a) ≤ 2 * (A * (Real.sqrt (H x y) / t ^ 2)) :=
      by linarith [bound x y]
    apply (mul_le_mul delta (show _ ≤ 2 * A by
      linarith [diameter pos h np x (x + a), diameter pos h np y (y + a)])
      (add_nonneg (d_nn ..) (d_nn ..)) (by positivity)).trans_eq
    ring
  obtain ⟨c, hc⟩ := HammingConcentration.center tp ht (C := C) (by unfold C; positivity) f
    (fun x y => abs_sub_le_iff.mpr ⟨mod x y, (hammingDist_comm x y) ▸ mod y x⟩)
  have mean := abs_expect_le univ (fun x => f x - c)
  rw [expect_sub_distrib, Fintype.expect_const, abs_sub_comm] at mean
  refine (expect_le_expect (fun x _ => abs_sub_le (f x) c _)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  have small : 4 * C / t ≤ e := (div_le_iff₀ tp).mpr ((div_le_iff₀' ep).mp hn)
  rw [mul_div_assoc] at small
  exact (add_le_add hc (mean.trans hc)).trans (by linarith only [small])

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
