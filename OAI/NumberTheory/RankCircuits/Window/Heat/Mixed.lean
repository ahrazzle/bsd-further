/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import OAI.NumberTheory.RankCircuits.Window.Heat.Cov

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

variable (S : Set Nat.Primes)

def mass (d : ℝ) : ℝ := ∑ q ∈ patch S d, weight q

lemma kernel_sub (f g : PPIdx → ℝ) (d : ℝ) :
    kernel S f d - kernel S g d = kernel S (fun q => f q - g q) d := by
  simp [kernel, mul_sub, Finset.sum_sub_distrib]

lemma kernel_mul (f : PPIdx → ℝ) (a d : ℝ) :
    kernel S f d * a = kernel S (fun q => f q * a) d := by
  simp [kernel, Finset.sum_mul, mul_assoc]

lemma kernel_bound {f : PPIdx → ℝ} {d B : ℝ} (h : ∀ q ∈ patch S d, |f q| ≤ B) :
    |kernel S f d| ≤ mass S d * B := by
  rw [mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (weight_pos _).le (tent_nonneg _))]
  exact mul_le_mul (mul_le_of_le_one_right (weight_pos _).le
    ((tent_le _).trans (by linarith [width_lt_half]))) (h q hq) (abs_nonneg _) (weight_pos _).le

lemma int_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PPIdx → ℝ} (h : ∀ q, Integrable (fun x => f x q) μ) (d : ℝ) :
    ∫ x, kernel S (f x) d ∂μ = kernel S (fun q => ∫ x, f x q ∂μ) d := by
  unfold kernel
  rw [integral_finsetSum _ (fun q _ => (h q).const_mul _)]
  simp_rw [integral_const_mul]

variable (θ : Nat.Primes → ℝ)

def mixed (d a b : ℝ) : ℝ := kernel S (fun q => clipCov (ppAngle θ q) a b) d

/-- At a fixed distance only finitely many prime powers contribute. -/
lemma mixed_tendsto (d : ℝ) :
    Tendsto (fun t : ℝ × ℝ => mixed S θ d t.1 t.2) atTop (𝓝 (K S θ d)) := by
  unfold mixed K kernel
  exact tendsto_finsetSum _ fun q _ => (clipCov_tendsto _).const_mul _

lemma mixed_bound (d a b : ℝ) : |mixed S θ d a b| ≤ mass S d * 2 :=
  kernel_bound S (fun _ _ => clipCov_le ..)

@[fun_prop] lemma measurable_mixed (d : ℝ) :
    Measurable fun p : ℝ × ℝ => mixed S θ d p.1 p.2 := by
  unfold mixed kernel
  fun_prop

/-- A bound uniform in the two clipping levels. -/
def MixedBound (d B : ℝ) : Prop :=
  ∀ a b, |mixed S θ d a b| ≤ B

/-- On a bounded interval, the same finite set of prime powers bounds the
mass of every patch and gives a single clipping threshold for all of them. -/
lemma mixed_local (D : ℝ) :
    (∃ C : ℝ, ∀ d ≤ D, MixedBound S θ d C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∀ d ≤ D, ∀ a ≥ r, ∀ b ≥ r,
      |mixed S θ d a b - K S θ d| ≤ ε := by
  let u := (finite_shift_le (D+1)).toFinset
  let C := ∑ q ∈ u, weight q
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => (weight_pos _).le
  have hs (d : ℝ) (hd : d ≤ D) : patch S d ⊆ u := by
    intro q hq
    rw [Set.Finite.mem_toFinset]
    change shift q ≤ D + 1
    linarith [(abs_le.mp ((mem_patch S).mp hq).2).1]
  have hm (d : ℝ) (hd : d ≤ D) : mass S d ≤ C :=
    Finset.sum_le_sum_of_subset_of_nonneg (hs d hd) fun _ _ _ => (weight_pos _).le
  constructor
  · refine ⟨C * 2, fun d hd => ?_⟩
    have h := mul_le_mul_of_nonneg_right (hm d hd) zero_le_two
    exact fun a b => (mixed_bound ..).trans h
  intro ε he
  have h : ∀ᶠ t : ℝ × ℝ in atTop, ∀ q ∈ u,
      |clipCov (ppAngle θ q) t.1 t.2 - 2 * cos (ppAngle θ q)| ≤ ε / (C+1) := by
    rw [eventually_all_finset]
    intro q _
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (clipCov_tendsto (ppAngle θ q)) _ (show 0 < ε / (C+1) by
        positivity)).mono (fun _ h => h.le)
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  refine ⟨max t.1 t.2,fun d hd a ha b hb => ?_⟩
  rw [mixed, K, kernel_sub]
  refine (kernel_bound S (B := ε / (C+1)) (fun q hq =>
    ht (a,b) ⟨(max_le_iff.mp ha).1,(max_le_iff.mp hb).2⟩ q (hs d hd hq))).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [hm d hd]

end OAI.NumberTheory.RankCircuits.Window
