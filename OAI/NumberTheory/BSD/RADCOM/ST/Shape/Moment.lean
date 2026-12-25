/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.RealParts
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Minimal second moment gives fullness
-/

noncomputable section

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QGroup

open scoped RealInnerProductSpace

variable (G : QGroup)

/-- Second moment of the real part. -/
@[expose]
public def moment : ℝ := ∫ g : G, (g : ℍ).re ^ 2 ∂G.haar

private lemma Mint (x : ℍ) :
    Integrable (fun g : G => ⟪(g : ℍ), x⟫ • (g : ℍ)) G.haar :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

private def M : ℍ →ₗ[ℝ] ℍ where
  toFun x := ∫ g : G, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂G.haar
  map_add' x y := by simp only [inner_add_right, add_smul, integral_add (Mint G x) (Mint G y)]
  map_smul' c x := by simp only [real_inner_smul_right, mul_smul, integral_smul, RingHom.id_apply]

private lemma inner_M (y x : ℍ) :
    ⟪y, M G x⟫ = ∫ g : G, ⟪x, (g : ℍ)⟫ * ⟪y, (g : ℍ)⟫ ∂G.haar := by
  refine ((innerSL ℝ y).integral_comp_comm (Mint G x)).symm.trans ?_
  congr 1 with g
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm x]

private lemma diag_M (x : G) :
    ⟪M G x, (x : ℍ)⟫ = moment G := by
  rw [real_inner_comm, inner_M, moment]
  symm
  rw [← integral_mul_left_eq_self _ x⁻¹]
  congr 1 with g

  rw [real_inner_quat_def', ← inv_coe_eq_star, pow_two]
  rfl

private lemma hs_M (T : ℍ →ₗ[ℝ] ℍ) :
    ∑ i, ⟪T (qb i), M G (qb i)⟫ = ∫ g : G, ⟪T g, (g : ℍ)⟫ ∂G.haar := by
  simp only [inner_M]
  rw [← integral_finsetSum]
  · congr 1 with g
    have h : ∑ i, ⟪qb i, (g : ℍ)⟫ • T (qb i) = T g := by
      simpa using congrArg T (qb.sum_repr' (g : ℍ))
    rw [← h, sum_inner]
    simp only [real_inner_smul_left]
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

private lemma hs_trace :
    ∑ i, ⟪qb i, M G (qb i)⟫ = 1 := by
  simpa [real_inner_self_eq_norm_sq] using hs_M G LinearMap.id

private lemma hs_norm :
    ∑ i, ‖M G (qb i)‖ ^ 2 = moment G := by
  simpa [real_inner_self_eq_norm_sq, diag_M] using hs_M G (M G)

private lemma frob_diff :
    ∑ i, ‖(4⁻¹ : ℝ) • qb i - M G (qb i)‖ ^ 2 = moment G - 1/4 := by
  simp only [norm_sub_sq_real, norm_smul, qb.orthonormal.1, mul_one, real_inner_smul_left,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_norm, hs_trace]
  norm_num
  ring

public lemma le_moment : 1/4 ≤ moment G := by
  rw [← sub_nonneg, ← frob_diff]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma covariance (h : moment G ≤ 1/4) (x : ℍ) :
    M G x = (4⁻¹ : ℝ) • x := by
  have e : M G = (4⁻¹ : ℝ) • LinearMap.id := by
    apply qb.toBasis.ext
    intro i
    change M G (qb i) = (4⁻¹ : ℝ) • qb i
    have hz := frob_diff G
    rw [le_antisymm h (le_moment G), sub_self] at hz
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i
      (Finset.mem_univ _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm
  rw [e]
  rfl

/-- Sums of elements of `G`. They form a ring, which contains the real numbers. -/
private def sums : Subsemiring ℍ := (Submonoid.ofClass G).subsemiringClosure

private lemma mem_sums (g : G) : (g : ℍ) ∈ sums G := AddSubmonoid.subset_closure g.2

variable [Infinite G]

private lemma real_mem_sums (a : ℝ) : (a : ℍ) ∈ sums G := by
  have nonneg {a : ℝ} (ha : 0 ≤ a) : (a : ℍ) ∈ sums G := by
    obtain ⟨n, hn⟩ := exists_nat_ge a
    obtain ⟨g, hg⟩ := exists_re (G := G) (a := a / (2 * (n + 1))) (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
    have h : (a : ℍ) = (n + 1 : ℕ) * ((g : ℍ) + (g⁻¹ : G)) := by
      rw [coe_inv, inv_coe_eq_star]
      ext <;> simp [hg]
      field_simp
      norm_num
    exact h ▸ mul_mem (natCast_mem _ _) (add_mem (mem_sums G g) (mem_sums G g⁻¹))
  rcases le_total 0 a with ha | ha
  · exact nonneg ha
  · simpa using mul_mem (mem_sums G ⟨_, G.neg_one_mem_of_infinite⟩) (nonneg (neg_nonneg.mpr ha))

public lemma full_of_moment (h : moment G ≤ 1/4) : G.Full where
  neg_one_mem := G.neg_one_mem_of_infinite
  integral_coe := by
    have e := integral_mul_left_eq_self (μ := G.haar) (fun g : G => (g : ℍ))
      ⟨_, G.neg_one_mem_of_infinite⟩
    simp [integral_neg] at e
    exact neg_eq_self.mp e
  cov := covariance G h
  sum y := by
    let V := Subalgebra.toSubmodule { sums G with algebraMap_mem' := real_mem_sums G }
    suffices hV : V = ⊤ by
      have hy : y - 1 ∈ V := hV ▸ trivial
      obtain ⟨l, hl, hs⟩ := AddSubmonoid.exists_list_of_mem_closure hy
      refine ⟨l.length + 1, by omega, Fin.cons 1 fun i => ⟨l.get i, hl _ (l.get_mem i)⟩, ?_⟩
      simp [Fin.sum_univ_succ, hs]
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro x hx
    have p (g : G) : ⟪(g : ℍ), x⟫ = 0 := hx _ (mem_sums G g)
    have e : M G x = 0 := by simp [M, p]
    rw [covariance G h, smul_eq_zero] at e
    exact e.resolve_left (by norm_num)

end OAI.NumberTheory.BSD.RADCOM.QGroup
