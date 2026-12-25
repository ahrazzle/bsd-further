/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.BasicMoment
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! Archimedean term and harmonic-number moments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real Filter

def arch_piece (k n : ℕ) (x : ℝ) :=
  (1-x^(k*(n+1)+1))/((n+1)*(k*(n+1)+1 : ℝ))

def arch_series (k : ℕ) (x : ℝ) := ∑' n, arch_piece k n x

def arch (k : ℕ) (x : ℝ) :=
  k * (1-x+x*log x) - arch_series k x

private lemma diffs (m : ℕ) :
    HasSum (fun n : ℕ ↦ (n+1 : ℝ)⁻¹ - (n+m+1 : ℝ)⁻¹) (harmonic m : ℝ) := by
  let f (n : ℕ) := (n + 1 : ℝ)⁻¹
  have oneStep : HasSum (fun n ↦ f n - f (n + 1)) (f 0) := by
    have nonneg (n : ℕ) : 0 ≤ f n - f (n + 1) := by
      exact sub_nonneg.mpr (inv_anti₀ (by positivity)
        (add_le_add_left (Nat.cast_le.mpr (Nat.le_succ n)) _))
    rw [hasSum_iff_tendsto_nat_of_nonneg nonneg]
    simp_rw [Finset.sum_range_sub']
    have ht : Tendsto f atTop (nhds 0) := by
      simpa [f, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using ht.const_sub (f 0)
  -- The tail starting at j sums to f j. Adding m such tails telescopes in j.
  have step (j : ℕ) : HasSum (fun n ↦ f (n + j) - f (n + j + 1)) (f j) := by
    simpa only [Finset.sum_range_sub', sub_sub_cancel] using (hasSum_nat_add_iff' j).mpr oneStep
  have h := hasSum_sum (s := Finset.range m) (fun j _ ↦ step j)
  have hm : (harmonic m : ℝ) = ∑ j ∈ Finset.range m, f j := by simp [harmonic, f]
  rw [hm]
  refine h.congr_fun fun n ↦ ?_
  simp_rw [add_assoc n _ 1, Finset.sum_range_sub' (fun j ↦ f (n + j))]
  simp [f]

open Moments

-- The shift by one also gives a summable majorant of total mass one.
private lemma majorant_sum :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) * (n + 1 + 1))) 1 := by
  have h := diffs 1
  norm_num at h
  refine h.congr_fun fun n ↦ ?_
  field_simp
  ring

lemma arch_piece_bound {k : ℕ} (hk : 0 < k) (n : ℕ) {x : ℝ} (hx : x ∈ I) :
    ‖arch_piece k n x‖ ≤ 1 / ((n + 1 : ℝ) * (n + 1 + 1)) := by
  have hpow : x^(k*(n+1)+1) ≤ 1 := pow_le_one₀ hx.1 hx.2
  rw [arch_piece, Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr hpow) (by positivity))]
  exact div_le_div₀ (by norm_num) (by cash [hx.1]) (by positivity) (by cash)

lemma arch_hasSum {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ I) :
    HasSum (fun n ↦ arch_piece k n x) (arch_series k x) :=
  (majorant_sum.summable.of_norm_bounded (fun n ↦ arch_piece_bound hk n hx)).hasSum

private lemma series_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Moment n (arch_series k) (harmonic m : ℝ) := by
  rw [← (diffs m).tsum_eq]
  refine (Moment.tsum_both (F := arch_piece k) (fun i ↦ ?_) majorant_sum.summable ?_).1
  · refine (((unit n).sub (pow n _)).div _).reval ?_
    push_cast
    field_simp
    rw [show (n:ℝ) = k*m-2 by cash]
    cash
  · intro i x hx
    simp only [RCLike.ofReal_real_eq_id, id_eq, norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
      (arch_piece_bound hk i hx)

lemma arch_moment (k n m : ℕ) (hk : 0 < k) (hs : n+2 = k*m) :
    Moment n (fun x ↦ (arch k x : ℂ))
      (-(Complex.digamma ((n+2)/(k:ℂ)) + (eulerMascheroniConstant : ℂ))) := by
  cases m with
  | zero => cash
  | succ m =>
    have hm : Moment n (arch k) (-(harmonic m : ℝ)) := by
      refine ((((line n).add (entropy n)).smul (k:ℝ)).sub (series_moment k n _ hk hs)).reval ?_
      rw [harmonic_succ]
      push_cast
      field_simp
      cash
    refine hm.cast.reval ?_
    have he : (n+2 : ℂ) = k*((m:ℂ)+1) := by exact_mod_cast hs
    rw [he, mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne'), Complex.digamma_nat_add_one]
    push_cast
    ring

lemma arch_one {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    arch 1 x = x*log x + (1-x)*log (1-x) := by
  -- Partial fractions leave the logarithm series and its tail after the first term.
  have hx' : |x| < 1 := (abs_of_nonneg hx.1).trans_lt hx.2
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx'
  have tail := (hasSum_nat_add_iff' 1).mpr h
  have hs := (majorant_sum.sub (h.mul_left x)).add tail
  have he : arch_series 1 x = 1 - x * -log (1 - x) + (-log (1 - x) - x) := by
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hs
    refine (hs.congr_fun (g := fun n ↦ arch_piece 1 n x) ?_).tsum_eq
    intro n
    simp only [arch_piece, Nat.cast_add, Nat.cast_one, one_mul, pow_succ x (n + 1)]
    field_simp
    ring
  rw [arch, he, Nat.cast_one]
  ring

lemma arch_small {k : ℕ} (hk : 0 < k) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ I,
      |arch k x - arch k 0| ≤ A*x*(1+|log x|) := by
  refine ⟨k + 1, by positivity, ?_⟩
  rintro x ⟨h0,h1⟩
  have hd := (arch_hasSum hk (by simp [I] : (0:ℝ) ∈ I)).sub (arch_hasSum hk ⟨h0,h1⟩)
  have bound : |arch_series k 0 - arch_series k x| ≤ x := by
    rw [← Real.norm_eq_abs]
    apply le_trans _ (mul_one x).le
    refine hd.norm_le_of_bounded (majorant_sum.mul_left x) (fun n ↦ ?_)
    rw [arch_piece, arch_piece, ← sub_div, zero_pow (Nat.succ_ne_zero _),
      sub_zero, sub_sub_cancel, pow_succ, ← mul_div_assoc, mul_one]
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div₀ h0 (mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)) (by positivity)
      (by cash)
  cash unfold [arch]

end OAI.NumberTheory.RankCircuits.Zeta
