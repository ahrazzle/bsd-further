/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Transference on a finite cyclic group

A power of the Dirichlet kernel concentrates at zero. Its squared norm
has the same sum on two translates of a subgroup if the translation
annihilates all short characters trivial on that subgroup.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open ZMod AddChar Finset
open scoped Real ComplexConjugate Classical

variable {N B P R : ℕ} [NeZero N] {X I : Type} [Fintype X] [Fintype I]
private lemma unit_norm (y : ZMod N) : ‖stdAddChar y‖ = 1 :=
  Circle.norm_coe _

private def kernel (B : ℕ) (y : ZMod N) := ∑ a : Fin B, stdAddChar y ^ a.val

private lemma kernel_le (B : ℕ) (y : ZMod N) : ‖kernel B y‖ ≤ B :=
  (norm_sum_le _ _).trans (by simp [norm_pow])

private lemma kernel_small (h : N ≤ B * R) {y : ZMod N}
    (hy : R < y.valMinAbs.natAbs) : 2 * ‖kernel B y‖ < B := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hb : (0 : ℝ) < B := by
    exact_mod_cast Nat.pos_of_mul_pos_right (lt_of_lt_of_le (NeZero.pos N) h)
  let t := (y.valMinAbs : ℝ)
  have ht : 2 * |t| ≤ N := by
    have hh := natAbs_valMinAbs_le y
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_comm] at hh
    simpa [t] using (show (2 : ℝ) * y.valMinAbs.natAbs ≤ N by exact_mod_cast hh)
  have lower : 4 * |t| / N ≤ ‖stdAddChar y - 1‖ := by
    have eq : stdAddChar y = Complex.exp (Complex.I * ((2 * π * t / N : ℝ) : ℂ)) := by
      conv_lhs => rw [← coe_valMinAbs y, stdAddChar_coe]
      dsimp [t]; push_cast; ring_nf
    rw [eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
      (by norm_num : (0 : ℝ) < 2)]
    have hx : |2 * π * t / N / 2| ≤ π / 2 := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
        abs_of_pos hn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp
      linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hx)
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos hn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp
    ring
  have upper : ‖kernel B y‖ * ‖stdAddChar y - 1‖ ≤ 2 := by
    rw [← norm_mul, kernel, Fin.sum_univ_eq_sum_range (fun a => stdAddChar y ^ a),
      geom_sum_mul]
    exact (norm_sub_le ..).trans (by simp [norm_pow]; norm_num)
  have hl : 4 / B < 4 * |t| / N := by
    have lt : (R : ℝ) < |t| := by
      simpa [t] using (show (R : ℝ) < y.valMinAbs.natAbs by exact_mod_cast hy)
    rw [div_lt_div_iff₀ hb hn]
    nlinarith [(show (N : ℝ) ≤ B * R by exact_mod_cast h)]
  by_contra! bad
  have := mul_lt_mul_of_pos_left (hl.trans_le lower) (show 0 < ‖kernel B y‖ by linarith)
  rw [← mul_div_assoc, div_lt_iff₀ hb] at this
  nlinarith

private lemma chars {J : Type} (s : Finset J) (f : J → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]

private def freq (a : X → Fin P → Fin B) (x : X) : ℤ := ∑ i, ((a x i).val : ℤ)

private def poly (B P : ℕ) (z : X → ZMod N) := ∏ x, (kernel B (z x)) ^ P

private lemma expansion (B P : ℕ) (z : X → ZMod N) :
    poly B P z = ∑ a : X → Fin P → Fin B,
      stdAddChar ((fun x => (freq a x : ZMod N)) ⬝ᵥ z) := by
  have inner (y : ZMod N) : kernel B y ^ P =
      ∑ a : Fin P → Fin B, stdAddChar ((∑ i, ((a i).val : ZMod N)) * y) := by
    rw [show kernel B y ^ P = ∏ _ : Fin P, kernel B y by simp]
    simp only [kernel, Fintype.prod_sum, Finset.sum_mul, chars, ← nsmul_eq_mul, map_nsmul_eq_pow]
  simp only [poly, inner, Fintype.prod_sum, dotProduct, freq, Int.cast_sum, Int.cast_natCast, chars]

private lemma energy (B P : ℕ) (z : X → ZMod N) :
    ((‖poly B P z‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : X → Fin P → Fin B, ∑ b : X → Fin P → Fin B,
        stdAddChar ((fun x => ((freq a x - freq b x : ℤ) : ZMod N)) ⬝ᵥ z) := by
  have star (y : ZMod N) : conj (stdAddChar y) = stdAddChar (-y) := by
    rw [map_neg_eq_inv, Complex.inv_eq_conj (unit_norm y)]
  rw [Complex.sq_norm, ← Complex.mul_conj, expansion]
  simp only [map_sum, star, Finset.sum_mul_sum, ← map_add_eq_mul, ← sub_eq_add_neg]
  simp only [dotProduct, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private def lin (w : I → X → ZMod N) (u : I → ZMod N) : X → ZMod N := ∑ i, u i • w i

private lemma average (w : I → X → ZMod N) (t f : X → ZMod N)
    (ht : (∀ i, f ⬝ᵥ w i = 0) → f ⬝ᵥ t = 0) :
    (∑ u, stdAddChar (f ⬝ᵥ (t + lin w u))) = ∑ u, stdAddChar (f ⬝ᵥ lin w u) := by
  simp_rw [dotProduct_add, map_add_eq_mul, ← Finset.mul_sum]
  by_cases hw : ∀ i, f ⬝ᵥ w i = 0
  · rw [ht hw, map_zero_eq_one, one_mul]
  obtain ⟨i, hi⟩ := not_forall.mp hw
  have vanish : ∑ u, stdAddChar (f ⬝ᵥ lin w u) = 0 := by
    have h : (∑ j, stdAddChar ((f ⬝ᵥ w i) * j)) = 0 :=
      sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N hi)
    have e := Finset.prod_eq_zero (f := fun i => ∑ j, stdAddChar ((f ⬝ᵥ w i) * j))
      (Finset.mem_univ i) h
    rw [Fintype.prod_sum] at e
    simpa only [lin, dotProduct_sum, dotProduct_smul, smul_eq_mul, chars, mul_comm] using e
  rw [vanish, mul_zero]

private lemma concentrated (w : I → X → ZMod N) (t : X → ZMod N)
    (ht : ∀ f : X → ℤ, (∀ x, |f x| ≤ (P : ℤ) * (B - 1 : ℕ)) →
      (∀ i, (fun x => (f x : ZMod N)) ⬝ᵥ w i = 0) →
      (fun x => (f x : ZMod N)) ⬝ᵥ t = 0) :
    (∑ u, ‖poly B P (t + lin w u)‖ ^ 2) = ∑ u, ‖poly B P (lin w u)‖ ^ 2 := by
  have bounds (a : X → Fin P → Fin B) (x) : 0 ≤ freq a x ∧
      freq a x ≤ (P : ℤ) * (B - 1 : ℕ) := by
    refine ⟨Finset.sum_nonneg fun i _ => Int.natCast_nonneg _, ?_⟩
    refine le_trans (Finset.sum_le_sum (fun i _ => show ((a x i).val : ℤ) ≤ (B - 1 : ℕ)
      from by exact_mod_cast Nat.le_pred_of_lt (a x i).isLt)) ?_
    simp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, energy]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (I → ZMod N)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (I → ZMod N)))]
  refine Finset.sum_congr rfl fun b _ => average w t _ (ht (fun x => freq a x - freq b x) ?_)
  intro x
  rw [abs_le]
  obtain ⟨_, _⟩ := bounds a x
  obtain ⟨_, _⟩ := bounds b x
  constructor <;> linarith

private lemma small (h : N ≤ B * R) (hp : 0 < P) {z : X → ZMod N}
    (hz : ∃ x, R < (z x).valMinAbs.natAbs) :
    2 ^ P * ‖poly B P z‖ < ‖poly B P (0 : X → ZMod N)‖ := by
  obtain ⟨x, hx⟩ := hz
  have hb : 0 < B := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (NeZero.pos N) h)
  have zero : ‖kernel B (0 : ZMod N)‖ = B := by simp [kernel]
  simp only [poly, norm_prod, norm_pow, Pi.zero_apply, zero]
  rw [← mul_prod_erase _ _ (mem_univ x), ← mul_assoc, ← mul_pow,
    ← mul_prod_erase _ (fun _ : X => (B : ℝ) ^ P) (mem_univ x)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (by positivity) (kernel_le B (z i)) P)) (by positivity)) ?_
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (kernel_small h hx) (by positivity) hp.ne')
    (prod_pos fun _ _ => by positivity)

/-- Proximity to a linear combination with coefficients modulo N. -/
public theorem approximate (w : I → X → ZMod N) (t : X → ZMod N)
    (h : N ≤ B * R) (hp : 0 < P) (size : N ^ Fintype.card I ≤ 2 ^ P)
    (ht : ∀ f : X → ℤ, (∀ x, |f x| ≤ (P : ℤ) * (B - 1 : ℕ)) →
      (∀ i, (fun x => (f x : ZMod N)) ⬝ᵥ w i = 0) →
      (fun x => (f x : ZMod N)) ⬝ᵥ t = 0) :
    ∃ u : I → ZMod N, ∀ x, (t x + ∑ i, u i * w i x).valMinAbs.natAbs ≤ R := by
  classical
  by_contra! bad
  have bound (u) : 2 ^ P * ‖poly B P (t + lin w u)‖ ^ 2 <
      ‖poly B P (0 : X → ZMod N)‖ ^ 2 := by
    have miss : ∃ x, R < ((t + lin w u) x).valMinAbs.natAbs := by
      simpa only [lin, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using bad u
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ (small h hp miss) (by positivity)
      (by decide : (2 : ℕ) ≠ 0))
    rw [mul_pow]
    gcongr
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  have strict := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun u _ => bound u)
  rw [← Finset.mul_sum, concentrated w t ht, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at strict
  apply strict.not_ge
  refine mul_le_mul_of_nonneg ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast (show Fintype.card (I → ZMod N) ≤ 2 ^ P by
      simpa [Fintype.card_fun, ZMod.card] using size)
  · simpa [lin] using Finset.single_le_sum
      (f := fun u => ‖poly B P (lin w u)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)

end OAI.NumberTheory.Transcendence.Arith
