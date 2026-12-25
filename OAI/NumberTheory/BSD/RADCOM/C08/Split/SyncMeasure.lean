/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.BlockLimit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter Finset MeasureTheory
open scoped Topology RealInnerProductSpace

variable
  {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

/-- Symmetry, with the swaps implemented. -/
def Swaps (μ : Measure Ω) (s : Finset ℕ) {E : Type*} (f : ℕ → Ω → E) : Prop :=
  ∀ i ∉ s, ∀ j ∉ s, ∃ τ : Ω → Ω, MeasurePreserving τ μ μ ∧ ∀ k ω, f k (τ ω) = f (Equiv.swap i j k) ω

structure SymSeq (μ : Measure Ω) (s : Finset ℕ) (c : ℝ) (f : ℕ → Ω → E) : Prop where
  bound : ∀ i ω, ‖f i ω‖ ≤ c
  meas : ∀ i, AEMeasurable (f i) μ
  swaps : Swaps μ s f

namespace SymSeq

variable {s : Finset ℕ} {c : ℝ}

theorem integral_reindex
    {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ)
    {f : Ω → ℝ} (hf : AEMeasurable f μ)
    {g : Ω → ℝ} (hg : ∀ ω, f (τ ω) = g ω)
    : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ := by
  simpa only [hτ.map_eq, hg] using
    (integral_map hτ.measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map τ μ) by
        rw [hτ.map_eq]; exact hf.aestronglyMeasurable))

theorem eventually_notMem (s : Finset ℕ) : ∀ᶠ i in atTop, i ∉ s := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  simp only [not_not]
  exact s.finite_toSet

section Scalar
variable {f : ℕ → Ω → ℝ} (hf : SymSeq μ s c f)
include hf

theorem integral_eq {i j : ℕ} (hi : i ∉ s) (hj : j ∉ s) : ∫ ω, f i ω ∂μ = ∫ ω, f j ω ∂μ := by
  obtain ⟨τ, hτ, he⟩ := hf.swaps i hi j hj
  exact integral_reindex hτ (hf.meas i) (fun ω => by simp [he])

/-- Swapping indices outside `s` does not change the integral of a product, so an exchangeable
sequence has constant integrals of products at distinct late indices. -/
theorem arrayLaw : ∃ a, ArrayLaw μ f a := by
  obtain ⟨N, late⟩ := eventually_atTop.mp (eventually_notMem s)
  let a i j := ∫ ω, ⟪f i ω, f j ω⟫ ∂μ
  have comm (i j) : a i j = a j i := by simp only [a, real_inner_comm]
  have move (i) {j k} (hj : j ≥ N) (hk : k ≥ N) (ij : i ≠ j) (ik : i ≠ k) : a i j = a i k := by
    obtain ⟨τ, hτ, he⟩ := hf.swaps j (late j hj) k (late k hk)
    exact integral_reindex hτ ((hf.meas i).aestronglyMeasurable.inner
        (hf.meas j).aestronglyMeasurable).aemeasurable fun ω => by
      rw [he, he, Equiv.swap_apply_of_ne_of_ne ij ik, Equiv.swap_apply_left]
  refine ⟨a N (N + 1), fun i => (hf.meas i).aestronglyMeasurable, ⟨c, hf.bound⟩, N,
    fun i hi j hj ij => ?_⟩
  -- Pass from `(i, j)` to `(N, N + 1)` through an unused index `m`.
  let m := i + j + N + 2
  calc
    a i j = a i m := move i hj (by omega) ij (by omega)
    _ = a m i := comm i m
    _ = a m N := move m hi le_rfl (by omega) (by omega)
    _ = a N m := comm m N
    _ = a N (N + 1) := move N (by omega) (by omega) (by omega) (by omega)

variable [IsProbabilityMeasure μ]

theorem int (i : ℕ) : Integrable (f i) μ :=
  .of_bound (hf.meas i).aestronglyMeasurable c (.of_forall (hf.bound i))

theorem ae_tendsto : ∀ᵐ ω ∂μ, Tendsto (blockAvg (f · ω)) atTop (𝓝 (avg (f · ω))) := by
  obtain ⟨_, h⟩ := hf.arrayLaw
  filter_upwards [h.ae_exists_limit] with ω ⟨x, hx⟩
  rwa [avg_eq hx]

theorem meas_avg_real : AEMeasurable (fun ω => avg (f · ω)) μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (aestronglyMeasurable_blockAvg (fun i => (hf.meas i).aestronglyMeasurable)
      n).aemeasurable)
    hf.ae_tendsto

/-- Expectation of the mean of an exchangeable bounded scalar sequence. -/
theorem integral_avg (i : ℕ) (hi : i ∉ s) : ∫ ω, avg (f · ω) ∂μ = ∫ ω, f i ω ∂μ := by
  have h := integral_inner_limit (w := fun _ => (1 : ℝ)) (c := ∫ ω, f i ω ∂μ)
    (fun j => (hf.meas j).aestronglyMeasurable) (integrable_const 1) ⟨c, hf.bound⟩ hf.ae_tendsto
    ((eventually_notMem s).mono fun j hj => by simpa using hf.integral_eq hj hi)
  simpa using h

end Scalar

variable
  [IsProbabilityMeasure μ] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] {f : ℕ → Ω → E}

/-- The pointwise mean of an exchangeable bounded sequence is AE measurable. -/
theorem meas_avg (hf : SymSeq μ s c f) : AEMeasurable (fun ω => avg (f · ω)) μ := by
  have coord (L : E →L[ℝ] ℝ) : AEMeasurable (fun ω => L (avg (f · ω))) μ := by
    have h : SymSeq μ s (‖L‖ * c) (fun i ω => L (f i ω)) := by
      refine ⟨
        fun i ω => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.bound i ω) (norm_nonneg _)),
        fun i => L.continuous.measurable.comp_aemeasurable (hf.meas i),
        ?_
      ⟩
      intro i hi j hj
      obtain ⟨τ, hτ, he⟩ := hf.swaps i hi j hj
      exact ⟨τ, hτ, fun k ω => congrArg L (he k ω)⟩
    exact h.meas_avg_real.congr (.of_forall fun ω => (avg_map (fun i => hf.bound i ω) L).symm)
  let := FiniteDimensional.proper ℝ E
  let b := Module.finBasis ℝ E
  exact (univ.aemeasurable_fun_sum (fun i _ =>
      (coord ((b.coord i).toContinuousLinearMap)).smul_const (b i))).congr
    (.of_forall fun _ => b.sum_repr _)

end SymSeq

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
