/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Continue

/-!
# From ramps to first differences

The second difference with step `width` turns each ramp into a triangular
window. It sends the quadratic term of the elliptic ramp to a constant.
The remaining error has bounded first differences, so we can average its
second differences over a finite grid by telescoping.
-/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW

open Window Real Set DirSeries
open OAI.NumberTheory.BSD.RADCOM (logPrime)
open OAI.NumberTheory.BSD.RADCOM.C09.Energy
  (Coarse ramps polar pairTrace cut transform transform_cut transform_summable
   Agrees summable_correction)

variable (S : Set Nat.Primes)

public lemma match_powers {a : Nat.Primes → ℤ} {θ : Nat.Primes → ℝ} (i : PPIdx)
    (h : 2 * Real.sqrt i.1.val * Real.cos (θ i.1) = (a i.1 : ℝ)) :
    pairTrace a i.1 (ppow i) = 2 * Real.cos (ppAngle θ i) := by
  have pos : 0 < (i.1.val:ℝ) := by exact_mod_cast i.1.prop.pos
  have ht : (a i.1 : ℝ) / Real.sqrt i.1.val = 2 * Real.cos (θ i.1) := by
    rw [div_eq_iff (by positivity), ← h]
    ring
  unfold pairTrace ppAngle
  rw [ht]
  by_cases hi : i.2 <;> simp [ppow,hi,Real.cos_two_mul]
  ring

private def gain (h : ℝ) := 4 * (exp (h / 2) + exp (-h / 2) - 2)

private lemma moment_gain : tentMoment = gain width := by
  rw [tentMoment, ← intervalIntegral.integral_of_le width_pos.le,
    ← intervalIntegral.integral_of_le width_pos.le,
    intervalIntegral.integral_comp_div exp (by norm_num : (2 : ℝ) ≠ 0),
    intervalIntegral.integral_comp_neg (fun x => exp (x / 2)),
    intervalIntegral.integral_comp_div exp (by norm_num : (2 : ℝ) ≠ 0),
    integral_exp, integral_exp]
  have h : exp (width / 2) * exp (-width / 2) = 1 := by
    rw [← exp_add, show width / 2 + -width / 2 = 0 by ring, exp_zero]
  simp only [gain, neg_zero, zero_div, exp_zero, smul_eq_mul]
  linear_combination -4 * h

/-- The triangular kernel is the second difference of the integrated
prime powers, before or after restricting to the first two powers. -/
private lemma second_sum (A : PP → ℝ) (x : ℝ) :
    HasSum (fun q => A q * tent (x - q.y)) (second (transform A) x) := by
  have r (y : ℝ) := (transform_summable A y).hasSum
  refine (((r (x + width)).add (r (x - width))).sub ((r x).mul_left 2)).congr_fun fun q => ?_
  -- The second difference of the positive part is a triangular window.
  have ht : tent (x-q.y) =
      max (x + width - q.y) 0 + max (x - width - q.y) 0 - 2 * max (x - q.y) 0 := by
    have hw := width_pos
    simp only [tent, abs_eq_max_neg, max_def]
    grind
  rw [ht]
  ring

private lemma kernel_second (b : Nat.Primes → ℕ → ℝ) {f : PPIdx → ℝ}
    (hf : ∀ i : PPIdx, i.1 ∈ S → b i.1 (ppow i) = f i) (x : ℝ) :
    kernel S f x = second (transform (cut S b)) x := by
  classical
  let s := (patch S x).image inc
  have he : kernel S f x = ∑ q ∈ s, cut S b q * tent (x - q.y) := by
    rw [Finset.sum_image inc_inj.injOn]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hp := ((mem_patch S).mp hi).1
    rw [cut, indicator_of_mem (show inc i ∈ {q : PP | q.p ∈ S ∧ q.k ≤ 2}
      from ⟨hp, inc_small i⟩)]
    change weight i * tent (x - shift i) * f i = weight i * b i.1 (ppow i) * tent (x - shift i)
    rw [hf i hp, mul_right_comm]
  rw [he]
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero (fun q h => ?_)) (second_sum _ x)
  by_cases hp : q.p ∈ S ∧ q.k ≤ 2
  · obtain ⟨i, rfl⟩ := inc_exists q hp.2
    rw [show (inc i).y = shift i from rfl, tent_eq_zero (not_lt.mp (fun e => h
      (Finset.mem_image_of_mem _ (patch_mem_of_small S (q := i) hp.1 e)))), mul_zero]
  · rw [cut, indicator_of_notMem (show q ∉ {q : PP | q.p ∈ S ∧ q.k ≤ 2} from hp), zero_mul]

/-- Reflection makes no difference at the origin, since the first prime
power enters beyond one window width. -/
private lemma kernel_ramps (b : Nat.Primes → ℕ → ℝ) {f : PPIdx → ℝ}
    (hf : ∀ i : PPIdx, i.1 ∈ S → b i.1 (ppow i) = f i) (x : ℝ) (hx : 0 ≤ x) :
    kernel S f x = second (ramps S b) x := by
  rw [kernel_second S b hf, second, second, ← transform_cut, ← transform_cut,
    ← transform_cut, abs_of_nonneg hx, abs_of_nonneg (add_nonneg hx width_pos.le)]
  rcases le_total 0 (x - width) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, transform_zero _ (x - width) (by linarith [width_pos]),
    transform_zero _ (-(x - width)) (by linarith)]

/-- The same summable correction used for the ramp law controls the
omitted powers here. Each triangular weight is bounded by the width. -/
public lemma bounded_second {T : Table} {b : Nat.Primes → ℕ → ℝ} {f : PPIdx → ℝ}
    (hS : Sᶜ.Finite) (h : Agrees T b)
    (hf : ∀ i : PPIdx, i.1 ∈ S → b i.1 (ppow i) = f i)
    (hb : boundedKernel (kernel S f)) : boundedKernel (second (transform T.ampl)) := by
  obtain ⟨C, hC, bound⟩ := hb
  have ha := (summable_correction h hS).abs
  let R := ∑' q, |(cut S b - T.ampl) q|
  have hr : 0 ≤ R := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨C + R * width, add_pos_of_pos_of_nonneg hC (mul_nonneg hr width_pos.le), ?_⟩
  intro x hx
  have hd := (second_sum (cut S b) x).sub (second_sum T.ampl x)
  have he := hd.norm_le_of_bounded (ha.hasSum.mul_right width) (fun q => by
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nonneg _)]
    exact mul_le_mul_of_nonneg_left (tent_le _) (abs_nonneg _))
  rw [Real.norm_eq_abs, ← kernel_second S b hf] at he
  have htri := abs_sub_le (second (transform T.ampl) x) (kernel S f x) 0
  rw [sub_zero, sub_zero, abs_sub_comm, add_comm] at htri
  exact htri.trans (add_le_add (bound x hx) he)

private lemma control_of_coarse {f e : ℝ → ℝ} {c : ℝ} (h : Coarse e)
    (h₂ : ∀ x, 0 ≤ x → f x + c = e (x+width) + e (x-width) - 2 * e x) :
    Difference f c := by
  obtain ⟨C,hC,h⟩ := h
  have w := width_pos
  refine ⟨fun x => e x - e (x-width), C*(1+width), by positivity, fun x _ => ?_, fun x hx => ?_⟩
  · simpa only [sub_sub_cancel, abs_of_pos w] using h x (x-width)
  · simp only [h₂ x hx, add_sub_cancel_right]
    ring

/-- The scalar kernel has no constant term. -/
public theorem kernelFacts {S : Set Nat.Primes}
    (h : Coarse (fun x => ramps S (fun _ _ => 1) x - polar x)) : Difference (Z S) 0 := by
  refine control_of_coarse h ?_
  intro x hx
  have p : gain width * (exp (x/2) + exp (-x/2)) =
      polar (x+width) + polar (x-width) - 2*polar x := by
    simp only [gain,polar,sub_eq_add_neg,neg_add,neg_neg,add_div,exp_add]
    ring
  have e := kernel_ramps S (fun _ _ => 1) (f := fun _ => 1) (fun _ _ => rfl) x hx
  rw [Z, e, second, moment_gain, p]
  unfold polar
  ring

/-- The quadratic term leaves a constant of size a times the squared width. -/
public theorem elliptic_difference {θ : Nat.Primes → ℝ} {tr : Nat.Primes → ℤ} {a : ℕ}
    (ht : ∀ p ∈ S, 2 * Real.sqrt p.val * Real.cos (θ p) = (tr p : ℝ))
    (h : Coarse (fun x => ramps S (pairTrace tr) x + a * x^2 / 2)) :
    Difference (K S θ) (a * width^2) := by
  refine control_of_coarse h ?_
  intro x hx
  unfold K
  rw [kernel_ramps S (pairTrace tr) (fun i hi => match_powers i (ht _ hi)) x hx, second]
  ring

end OAI.NumberTheory.RankCircuits.HW
