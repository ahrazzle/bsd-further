/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/-
Modified and combined from openai/math, Apache-2.0 (see LICENSE).
Sources 231fff3d84657fd4e36282e32c099d048bbe6b68,
OAI/LinearAlgebra/SpectralBooks, basenames
TriangleDensity IntervalMoments SphereProjections HemisphereMoments
TriangleMeasure RieszSplit TriangleSpan.
Module port; using the simpler triangle family at the end.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.ContinuousMap.Ordered

noncomputable section

/-!
# Density of triangle support functions

On the unit sphere of a finite-dimensional real inner product space, the support functions of
triangles with one vertex at the origin span a dense subspace of the continuous real
functions. The triangle integrals determine the measure on each open hemisphere by
projecting onto an affine hyperplane.
-/

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere
    {ρ : Measure Sph} [IsFiniteMeasure ρ] {f : Sph → ℝ} (hf : Continuous f)
    : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E)
    : Tendsto
      (fun a : ℝ =>
        ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
          max 0 (a * ⟪(x:E), v⟫) ∂ρ)
      atTop (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, max_comm (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫]
    simpa only [max_eq_right (le_max_left 0 (a * ⟪(x:E), v⟫)), sub_zero] using
      (abs_max_sub_max_le_abs ⟪(x:E), w⟫ 0 (max 0 (a * ⟪(x:E), v⟫)))
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [indicator_of_mem (show x ∈ H from hx),
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [indicator_of_notMem (show x ∉ H from hx), max_eq_left (hle.trans (le_max_right 0 _))]

private theorem hinge_eq
    {μ ν : Measure Sph} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E,
      (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ)
        = ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E)
    : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂μ)
      = ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ν := by
  refine tendsto_nhds_unique (hemisphere_hinge_limit μ v w)
    ((hemisphere_hinge_limit ν v w).congr fun a => ?_)
  rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
    integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
  have h0 := h (a • v) 0
  simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
  simpa only [real_inner_smul_right, h0] using
    congrArg (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) w).symm

/--
Weight by the positive part of the projection onto w. On its open hemisphere
the chart x ↦ x / ⟪x,w⟫ turns affine half-spaces into hemispheres. Their weighted
masses determine every one-dimensional marginal of the image measure.
-/
private theorem hemisphere_eq
    {μ ν : Measure Sph} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : E)
    (h : ∀ v : E,
      (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂μ)
        = ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ν)
    : μ.restrict {x : Sph | 0 < ⟪(x:E), w⟫} = ν.restrict {x : Sph | 0 < ⟪(x:E), w⟫} := by
  let d (x : Sph) := ENNReal.ofReal (max 0 ⟪(x:E), w⟫)
  let chart (x : Sph) := ⟪(x:E), w⟫⁻¹ • (x : E)
  have hd : Measurable d := by unfold d; fun_prop
  have hc : Measurable chart := by unfold chart; fun_prop
  have pos (x : Sph) : d x ≠ 0 ↔ 0 < ⟪(x:E), w⟫ := by simp [d, ENNReal.ofReal_eq_zero]
  have fin (ρ : Measure Sph) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.withDensity d) := by
    have : IsLocallyFiniteMeasure (ρ.withDensity d) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (f := fun x : Sph => max 0 ⟪(x:E), w⟫) (by fun_prop)
    infer_instance
  have law (ρ : Measure Sph) [IsFiniteMeasure ρ] (z : E) (a : ℝ)
      : ((ρ.withDensity d).map fun x => ⟪chart x, z⟫) (Iic a)
        = ENNReal.ofReal (∫ x in {x : Sph | ⟪(x:E), z - a • w⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ) := by
    have hs
        : {x | ⟪chart x, z⟫ ≤ a} =ᵐ[ρ.withDensity d]
          {x : Sph | ⟪(x:E), z - a • w⟫ ≤ 0} := by
      apply (ae_withDensity_iff hd).2
      refine ae_of_all _ fun x hx => propext ?_
      change ⟪⟪(x:E), w⟫⁻¹ • (x:E), z⟫ ≤ a ↔ ⟪(x:E), z - a • w⟫ ≤ 0
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, sub_nonpos,
        inv_mul_le_iff₀' ((pos x).mp hx)]
    rw [Measure.map_apply (hc.inner_const (𝕜 := ℝ) (c := z)) measurableSet_Iic]
    change ρ.withDensity d {x | ⟪chart x, z⟫ ≤ a} = _
    rw [measure_congr hs, withDensity_apply _ (measurableSet_le (by fun_prop) measurable_const)]
    exact (ofReal_integral_eq_lintegral_ofReal
      (f := fun x : Sph => max 0 ⟪(x:E), w⟫)
      (integrable_sphere (by fun_prop)) (ae_of_all _ fun _ => le_max_left _ _)).symm
  let := fin μ
  let := fin ν
  have push : (μ.withDensity d).map chart = (ν.withDensity d).map chart := by
    apply Measure.ext_of_charFun
    funext z
    rw [charFun_map_eq_charFun_map_inner_one hc.aemeasurable,
      charFun_map_eq_charFun_map_inner_one hc.aemeasurable]
    apply congrArg (fun ρ : Measure ℝ => charFun ρ (1 : ℝ))
    apply Measure.ext_of_Iic
    intro a
    rw [law, law, h]
  -- Radial normalization inverts the chart wherever the weight is positive.
  let unit (y : E) := ‖y‖⁻¹ • y
  have recover (ρ : Measure Sph)
      : ((ρ.withDensity d).map chart).map unit = (ρ.withDensity d).map Subtype.val := by
    rw [Measure.map_map (by unfold unit; fun_prop) hc]
    apply Measure.map_congr
    apply (ae_withDensity_iff hd).2
    refine ae_of_all _ fun x hx => ?_
    have hp := (pos x).mp hx
    change ‖chart x‖⁻¹ • chart x = (x : E)
    have ht : ‖chart x‖ = ⟪(x:E), w⟫⁻¹ := by simp [chart, norm_smul, abs_of_pos hp]
    rw [ht, inv_inv]
    exact smul_inv_smul₀ hp.ne' _
  have eq : μ.withDensity d = ν.withDensity d := by
    apply (MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere (x := (0 : E))
      (ε := 1)).measurableSet).map_injective
    rw [← recover μ, push, recover]
  have undo (ρ : Measure Sph)
      : ((ρ.withDensity d).restrict {x : Sph | 0 < ⟪(x:E), w⟫}).withDensity (fun x => (d x)⁻¹)
        = ρ.restrict {x : Sph | 0 < ⟪(x:E), w⟫} := by
    have hs : MeasurableSet {x : Sph | 0 < ⟪(x:E), w⟫} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [restrict_withDensity hs]
    exact withDensity_inv_same hd ((ae_restrict_mem hs).mono fun x hx => (pos x).mpr hx)
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  rw [← undo μ, eq, undo]

open TopologicalSpace in
theorem eq_of_triangle_integrals
    (μ ν : Measure Sph) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E,
      (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ)
        = ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    : μ = ν := by
  have cover : ⋃ n : ℕ, {x : Sph | 0 < ⟪(x:E), denseSeq E n⟫} = univ := by
    refine iUnion_eq_univ_iff.mpr fun x => ?_
    have hx : {w : E | 0 < ⟪(x:E), w⟫} ∈ 𝓝 (x : E) :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds (by simp)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (denseRange_denseSeq E).inter_nhds_nonempty hx
    exact ⟨n, hn⟩
  exact Measure.ext_of_iUnion_eq_univ cover fun n => hemisphere_eq _ (fun v => hinge_eq h v _)

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open Set MeasureTheory
open scoped CompactlySupported

section

variable
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ)
    : ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun f ↦ P f.toContinuousMap
    map_add' := fun f g ↦ P.map_add _ _
    map_smul' := fun c f ↦ P.map_smul _ _
    monotone' := fun _ _ h ↦ P.monotone h
  }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

/--
A family which determines finite Borel measures on a compact Hausdorff
space spans a uniformly dense subspace of the real continuous functions.
-/
theorem dense_span_of_separates_measures
    (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν)
    : Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  let M := Submodule.span ℝ S
  -- Take the upward closure of the anti-diagonal of M. Its dual consists of
  -- pairs of positive functionals that agree on M.
  let K : PointedCone ℝ (C(X, ℝ) × C(X, ℝ)) := {
    carrier := {p | ∃ g ∈ M, g ≤ p.1 ∧ -g ≤ p.2}
    zero_mem' := ⟨0, M.zero_mem, le_rfl, by simp⟩
    add_mem' := by
      rintro _ _ ⟨g, hg, a, b⟩ ⟨h, hh, c, d⟩
      exact ⟨_, M.add_mem hg hh, add_le_add a c, by rw [neg_add]; exact add_le_add b d⟩
    smul_mem' := by
      rintro ⟨c, hc⟩ _ ⟨g, hg, a, b⟩
      refine ⟨_, M.smul_mem c hg, fun x ↦ mul_le_mul_of_nonneg_left (a x) hc, ?_⟩
      rw [← smul_neg]
      exact fun x ↦ mul_le_mul_of_nonneg_left (b x) hc
  }
  intro f
  suffices hf : (f, -f) ∈ closure (K : Set _) by
    -- A nearby pair (u, v) squeezes a member of M between -v and u.
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨⟨u, v⟩, ⟨g, hg, hu, hv⟩, hd⟩ := Metric.mem_closure_iff.mp hf ε hε
    refine ⟨g, hg, (ContinuousMap.dist_lt_iff hε).mpr fun x ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have a := (ContinuousMap.dist_lt_iff hε).mp hd.1 x
    have b := (ContinuousMap.dist_lt_iff hε).mp hd.2 x
    simp only [Real.dist_eq, abs_lt, ContinuousMap.neg_apply] at a b ⊢
    refine ⟨a.1.trans_le (sub_le_sub_left (hu x) _), ?_⟩
    rw [← neg_lt_neg_iff, neg_sub, ← neg_sub_neg]
    exact b.1.trans_le (sub_le_sub_left (hv x) _)
  by_contra hn
  let K' : ProperCone ℝ (C(X, ℝ) × C(X, ℝ)) := ⟨K.closure, isClosed_closure⟩
  obtain ⟨G, hG, hf⟩ := ProperCone.hyperplane_separation_point K' (x₀ := (f, -f)) hn
  have pos (p : C(X, ℝ) × C(X, ℝ)) (hp : p ∈ K) : 0 ≤ G p :=
    hG p (show p ∈ closure (K : Set _) from subset_closure hp)
  let P : C(X, ℝ) →ₚ[ℝ] ℝ :=
    .mk₀ (G.toLinearMap.comp (LinearMap.inl ℝ _ _))
      (fun g hg ↦ pos (g, 0) ⟨0, M.zero_mem, hg, by simp⟩)
  let N : C(X, ℝ) →ₚ[ℝ] ℝ :=
    .mk₀ (G.toLinearMap.comp (LinearMap.inr ℝ _ _))
      (fun g hg ↦ pos (0, g) ⟨0, M.zero_mem, le_rfl, by simpa using hg⟩)
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have diff (g : C(X, ℝ)) : G (g, -g) = P g - N g := by
    change _ = G (g, 0) - G (0, g)
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
  -- Both signs of (g, -g) lie in K for g ∈ M, so G vanishes there.
  have heq :=
    hsep μ ν fun g hg ↦ by
      rw [hP, hN, ← sub_eq_zero, ← diff]
      have gm : g ∈ M := Submodule.subset_span hg
      have h0 := pos (-(g, -g)) ⟨-g, M.neg_mem gm, le_rfl, le_rfl⟩
      rw [map_neg, neg_nonneg] at h0
      exact le_antisymm h0 (pos _ ⟨g, gm, le_rfl, le_rfl⟩)
  rw [diff, ← hP, ← hN, heq, sub_self] at hf
  exact lt_irrefl _ hf

end

section
open scoped RealInnerProductSpace

/--
On a Euclidean sphere, triangular support functions (max of two linear forms and zero)
span densely for the uniform norm.
-/
public theorem dense_triangles
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    : Dense
      (Submodule.span ℝ
          {f | ∃ v w : E, ∀ x : Metric.sphere (0:E) 1,
            (f : C(_, ℝ)) x = max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫}
        : Set C(Metric.sphere (0:E) 1, ℝ)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  refine dense_span_of_separates_measures _ fun μ ν _ _ h =>
    eq_of_triangle_integrals μ ν fun v w => ?_
  exact h ⟨fun x => max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫, by fun_prop⟩ ⟨v, w, fun _ => rfl⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments
