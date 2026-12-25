/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncAve
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Almost everywhere convergence of block averages

Let `f` be a bounded sequence of vector-valued functions on a finite measure space.
Suppose that `∫ ⟪f i, f j⟫` is the same number `c` for all distinct late indices `i, j`
(`ArrayLaw`). Consecutive blocks are disjoint, so with `A n` the average of `f` over block `n`,

* `∫ ⟪A n, A (n + 1)⟫ = c`,
* `∫ ‖A n‖ ^ 2 ≤ c + O(4⁻ⁿ)`, where the error comes from the diagonal terms alone.

Hence `∫ ‖A n - A (n + 1)‖ ^ 2 = O(4⁻ⁿ)`, and the averages converge almost everywhere
(`ArrayLaw.ae_exists_limit`). If `c = 0` the limit is zero (`ArrayLaw.ae_zero`).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter Finset MeasureTheory
open scoped Topology RealInnerProductSpace

/-! ### Algebra of block averages -/

section Algebra
variable {E : Type*} [NormedAddCommGroup E]

section
variable [NormedSpace ℝ E]

theorem blockAvg_add (f g : ℕ → E) (n : ℕ) :
    blockAvg (fun i => f i + g i) n = blockAvg f n + blockAvg g n := by
  simp [blockAvg, sum_add_distrib]

theorem blockAvg_mul (a : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    blockAvg (fun i => a * f i) n = a * blockAvg f n := by
  simp [blockAvg, ← mul_sum, mul_left_comm]

/-- The block averages of a convergent sequence have the same limit. -/
theorem tendsto_blockAvg {f : ℕ → E} {x : E} (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (blockAvg f) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds] at *
  intro ε hε
  filter_upwards [eventually_block (h _ (half_pos hε))] with n hn
  rw [dist_eq_norm, ← blockAvg_const x n, ← blockAvg_sub]
  exact (norm_blockAvg_le fun i hi => by simpa [dist_eq_norm] using (hn i hi).le).trans_lt
    (half_lt_self hε)

end

variable [InnerProductSpace ℝ E]

theorem blockAvg_inner (f : ℕ → E) (y : E) (n : ℕ) :
    ⟪blockAvg f n, y⟫ = blockAvg (fun i => ⟪f i, y⟫) n := by
  simp [blockAvg, real_inner_smul_left, sum_inner]

theorem inner_blockAvg (x : E) (f : ℕ → E) (n : ℕ) :
    ⟪x, blockAvg f n⟫ = blockAvg (fun i => ⟪x, f i⟫) n := by
  simp [blockAvg, real_inner_smul_right, inner_sum]

end Algebra

/-! ### Integrals of block averages -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]

theorem aestronglyMeasurable_blockAvg [NormedSpace ℝ E] {f : ℕ → Ω → E}
    (h : ∀ i, AEStronglyMeasurable (f i) μ) (n : ℕ) :
    AEStronglyMeasurable (fun ω => blockAvg (f · ω) n) μ :=
  (Finset.aestronglyMeasurable_fun_sum _ fun i _ => h i).const_smul _

theorem integrable_blockAvg [NormedSpace ℝ E] {f : ℕ → Ω → E}
    (h : ∀ i, Integrable (f i) μ) (n : ℕ) : Integrable (fun ω => blockAvg (f · ω) n) μ :=
  (integrable_finsetSum _ fun i _ => h i).smul _

theorem integral_blockAvg [NormedSpace ℝ E] {f : ℕ → Ω → E}
    (h : ∀ i, Integrable (f i) μ) (n : ℕ) :
    ∫ ω, blockAvg (f · ω) n ∂μ = blockAvg (fun i => ∫ ω, f i ω ∂μ) n := by
  unfold blockAvg
  rw [integral_smul, integral_finsetSum _ fun i _ => h i]

/-- Functions whose second moments decay geometrically are absolutely summable a.e. -/
private theorem ae_summable_norm {f : ℕ → Ω → E} (hf : ∀ n, MemLp (f n) 2 μ) {C : ℝ}
    (h : ∀ᶠ n in atTop, ∫ ω, ‖f n ω‖ ^ 2 ∂μ ≤ C * ((4 : ℝ) ^ n)⁻¹) :
    ∀ᵐ ω ∂μ, Summable (fun n => ‖f n ω‖) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  suffices ∀ᵐ ω ∂μ, Summable (fun n => ‖f (n + N) ω‖) from
    this.mono fun ω hω => (summable_nat_add_iff (f := fun n => ‖f n ω‖) N).mp hω
  have hs : Summable fun n : ℕ => √C * (1 / 2 : ℝ) ^ (n + N) :=
    (summable_nat_add_iff (f := fun n : ℕ => √C * (1 / 2 : ℝ) ^ n) N).mpr
      (summable_geometric_two.mul_left _)
  refine summable_norm_of_tsum_eLpNorm_ne_top one_le_two
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_))
  rw [(hf (n + N)).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← one_div, ← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_sqrt (hN _ (Nat.le_add_left ..))).trans_eq ?_
  rw [Real.sqrt_mul' _ (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm,
    ← inv_pow, Real.sqrt_sq (by positivity), one_div, inv_pow]

variable [InnerProductSpace ℝ E]

/-- A bounded sequence for which `∫ ⟪f i, f j⟫ = c` at all distinct late indices. -/
structure ArrayLaw (μ : Measure Ω) (f : ℕ → Ω → E) (c : ℝ) : Prop where
  meas (i) : AEStronglyMeasurable (f i) μ
  bounded : ∃ C : ℝ, ∀ i ω, ‖f i ω‖ ≤ C
  cross : ∃ N, ∀ i ≥ N, ∀ j ≥ N, i ≠ j → ∫ ω, ⟪f i ω, f j ω⟫ ∂μ = c

variable [IsFiniteMeasure μ] {f : ℕ → Ω → E} {c : ℝ}

namespace ArrayLaw
variable (h : ArrayLaw μ f c)
include h

private theorem memLp (n : ℕ) : MemLp (fun ω => blockAvg (f · ω) n) 2 μ := by
  obtain ⟨C, b⟩ := h.bounded
  exact .of_bound (aestronglyMeasurable_blockAvg h.meas n) C
    (.of_forall fun ω => norm_blockAvg_le fun i _ => b i ω)

private theorem integrable_inner (i j : ℕ) : Integrable (fun ω => ⟪f i ω, f j ω⟫) μ := by
  obtain ⟨C, b⟩ := h.bounded
  exact .of_bound ((h.meas i).inner (h.meas j)) (C * C) (.of_forall fun ω =>
    (norm_inner_le_norm ..).trans
      (mul_le_mul (b i ω) (b j ω) (norm_nonneg _) ((norm_nonneg _).trans (b i ω))))

private theorem integrable_avg_inner (m n : ℕ) :
    Integrable (fun ω => ⟪blockAvg (f · ω) m, blockAvg (f · ω) n⟫) μ := by
  simp_rw [blockAvg_inner, inner_blockAvg]
  exact integrable_blockAvg (fun i => integrable_blockAvg (h.integrable_inner i) n) m

private theorem integral_avg_inner (m n : ℕ) :
    ∫ ω, ⟪blockAvg (f · ω) m, blockAvg (f · ω) n⟫ ∂μ =
      blockAvg (fun i => blockAvg (fun j => ∫ ω, ⟪f i ω, f j ω⟫ ∂μ) n) m := by
  simp_rw [blockAvg_inner, inner_blockAvg]
  rw [integral_blockAvg fun i => integrable_blockAvg (h.integrable_inner i) n]
  exact blockAvg_congr fun i _ => integral_blockAvg (h.integrable_inner i) n

/-- Two consecutive blocks are disjoint, so only the constant `c` is averaged. -/
private theorem consecutive :
    ∀ᶠ n in atTop, ∫ ω, ⟪blockAvg (f · ω) n, blockAvg (f · ω) (n + 1)⟫ ∂μ = c := by
  obtain ⟨N, cross⟩ := h.cross
  have late := eventually_block (eventually_ge_atTop N)
  filter_upwards [late, (tendsto_add_atTop_nat 1).eventually late] with n hn hn'
  rw [h.integral_avg_inner]
  refine Eq.trans (blockAvg_congr fun i hi => ?_) (blockAvg_const c n)
  refine Eq.trans (blockAvg_congr fun j hj => ?_) (blockAvg_const c (n + 1))
  refine cross i (hn i hi) j (hn' j hj) ?_
  rw [block, mem_Ico] at hi hj
  rw [pow_succ] at hj
  omega

/-- Only the diagonal terms, a fraction `4⁻ⁿ` of the total, differ from `c`. -/
private theorem second :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∫ ω, ‖blockAvg (f · ω) n‖ ^ 2 ∂μ ≤ c + K * ((4 : ℝ) ^ n)⁻¹ := by
  obtain ⟨C, b⟩ := h.bounded
  obtain ⟨N, cross⟩ := h.cross
  let K := μ.real Set.univ * C ^ 2 - c
  refine ⟨K, ?_⟩
  filter_upwards [eventually_block (eventually_ge_atTop N)] with n hn
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [h.integral_avg_inner]
  refine (blockAvg_le fun i hi => ?_).trans_eq (blockAvg_const _ n)
  calc
    _ ≤ blockAvg (fun j => c + if i = j then K else 0) n := by
      refine blockAvg_le fun j hj => ?_
      split
      · subst j
        calc
          _ ≤ ∫ _ : Ω, C ^ 2 ∂μ := by
            refine integral_mono (h.integrable_inner i i) (integrable_const _) fun ω => ?_
            rw [real_inner_self_eq_norm_sq]
            exact pow_le_pow_left₀ (by positivity) (b i ω) _
          _ = c + K := by rw [integral_const, smul_eq_mul]; unfold K; ring
      · rename_i ne
        rw [cross i (hn i hi) j (hn j hj) ne, add_zero]
    _ = _ := by rw [blockAvg_add, blockAvg_const]; simp [blockAvg, hi, mul_comm]

private theorem differences : ∀ᵐ ω ∂μ,
    Summable (fun n => dist (blockAvg (f · ω) n) (blockAvg (f · ω) (n + 1))) := by
  obtain ⟨K, b⟩ := h.second
  simp_rw [dist_eq_norm]
  refine ae_summable_norm (f := fun n ω => blockAvg (f · ω) n - blockAvg (f · ω) (n + 1))
    (C := K * (1 + 1 / 4)) (fun n => (h.memLp n).sub (h.memLp (n + 1))) ?_
  filter_upwards [b, (tendsto_add_atTop_nat 1).eventually b, h.consecutive] with n bn bn' cn
  have sq (m) : Integrable (fun ω => ‖blockAvg (f · ω) m‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using h.integrable_avg_inner m m
  have cr := (h.integrable_avg_inner n (n + 1)).const_mul 2
  have sc : Integrable (fun ω => ‖blockAvg (f · ω) n‖ ^ 2 -
      2 * ⟪blockAvg (f · ω) n, blockAvg (f · ω) (n + 1)⟫) μ := (sq n).sub cr
  simp_rw [norm_sub_sq_real]
  rw [integral_add sc (sq (n + 1)), integral_sub (sq n) cr,
    integral_const_mul, cn]
  rw [pow_succ, mul_inv] at bn'
  linarith only [bn, bn']

/-- The block averages converge almost everywhere. -/
theorem ae_exists_limit [CompleteSpace E] :
    ∀ᵐ ω ∂μ, ∃ x, Tendsto (blockAvg (f · ω)) atTop (𝓝 x) :=
  h.differences.mono fun _ d => cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist d)

omit h in
/-- If distinct terms are orthogonal, then the block averages tend to zero. -/
theorem ae_zero (h : ArrayLaw μ f 0) :
    ∀ᵐ ω ∂μ, Tendsto (blockAvg (f · ω)) atTop (𝓝 0) := by
  obtain ⟨_, b⟩ := h.second
  simp only [zero_add] at b
  filter_upwards [ae_summable_norm h.memLp b] with ω x
  exact tendsto_zero_iff_norm_tendsto_zero.mpr x.tendsto_atTop_zero

end ArrayLaw

omit [IsFiniteMeasure μ] in
/-- Testing the limit of the block averages against `w` gives the common value of the
integrals `∫ ⟪f i, w⟫` at late indices. -/
theorem integral_inner_limit {g w : Ω → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hw : Integrable w μ)
    (b : ∃ C : ℝ, ∀ i ω, ‖f i ω‖ ≤ C)
    (l : ∀ᵐ ω ∂μ, Tendsto (blockAvg (f · ω)) atTop (𝓝 (g ω)))
    (p : ∀ᶠ i in atTop, ∫ ω, ⟪f i ω, w ω⟫ ∂μ = c) :
    ∫ ω, ⟪g ω, w ω⟫ ∂μ = c := by
  obtain ⟨C, b⟩ := b
  have h : Tendsto (fun n => ∫ ω, ⟪blockAvg (f · ω) n, w ω⟫ ∂μ) atTop
      (𝓝 (∫ ω, ⟪g ω, w ω⟫ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => C * ‖w ω‖)
      (fun n => (aestronglyMeasurable_blockAvg hf n).inner hw.aestronglyMeasurable)
      (hw.norm.const_mul C) ?_ (l.mono fun _ k => k.inner tendsto_const_nhds)
    exact fun n => .of_forall fun ω => (norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (norm_blockAvg_le fun i _ => b i ω) (norm_nonneg _))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_block p] with n hn
  simp_rw [blockAvg_inner]
  have int i : Integrable (fun ω => ⟪f i ω, w ω⟫) μ :=
    (hw.norm.const_mul C).mono' ((hf i).inner hw.aestronglyMeasurable) (.of_forall fun ω =>
      (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (b i ω) (norm_nonneg _)))
  rw [integral_blockAvg int, blockAvg_congr hn, blockAvg_const]

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
