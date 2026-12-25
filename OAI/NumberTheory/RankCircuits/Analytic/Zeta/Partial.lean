/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Peel

/-! Hadamard log derivative identity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Complex Metric Filter Set
open scoped Topology

open OAI.NumberTheory.HeckeWeil.E1

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

def Spectrum.fraction (w : Spectrum K) (s : ℂ) := (1 / (s - w.z) - 1 / (1 - s - w.z)) / 2

variable (K)

lemma pitch_symm (s : ℂ) : logDeriv (xi K) (1-s) = -logDeriv (xi K) s := by
  have h := (xi_entire K (1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
  simp only [Function.comp_def, xi_symm] at h
  rw [logDeriv_apply, logDeriv_apply, h.deriv, xi_symm]
  ring

lemma xi_smallGrowth (a : ℂ) (ha : ‖a‖ ≤ 1) : SmallGrowth (fun z ↦ xi K (z+a)) := by
  obtain ⟨C,hC,h⟩ := growth K
  intro ε he
  have ht : Tendsto (fun j : ℕ => C * ((j+1 : ℝ)/2^j)) atTop (𝓝 0) := by
    have hp := fun k => tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
    simpa [add_div] using ((hp 1).add (hp 0)).const_mul C

  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds he))
  refine ⟨ε * ((2:ℝ)^n)^2, fun z => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ max ((2:ℝ)^n) ‖z‖ from (one_le_pow₀ (by norm_num)).trans (le_max_left ..))
    (by norm_num : (1:ℝ) < 2)
  have hjn : n ≤ j := Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (by norm_num)).mp
    ((le_max_left ..).trans_lt hj'))
  have hz : ‖z+a‖ ≤ 4*(2:ℝ)^j := by
    rw [pow_succ] at hj'
    refine (norm_add_le ..).trans ?_
    linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2),
      le_max_right ((2:ℝ)^n) ‖z‖]
  refine (h j _ hz).trans (Real.exp_le_exp.mpr ?_)
  have hjc : C * ((j+1 : ℝ)/2^j) ≤ ε := hn j hjn
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hjc
  calc
    _ ≤ ε * (2^j)^2 := by
      rw [bill, ← mul_assoc, sq, ← mul_assoc ε]
      gcongr
    _ ≤ _ := by
      rw [← mul_add]
      gcongr
      rcases le_max_iff.mp hj with hj|hj
      · exact le_add_of_le_of_nonneg (by gcongr) (sq_nonneg _)
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (by gcongr)

private lemma xi_approx {s : ℂ} (hs : xi K s ≠ 0) :
    Tendsto (fun j ↦ ∑ w ∈ packet K j, ((0 - w.z)⁻¹ - (s - w.z)⁻¹))
      atTop (𝓝 (logDeriv (xi K) 0 - logDeriv (xi K) s)) := by
  have hg : SmallGrowth (xi K) := by simpa only [add_zero] using xi_smallGrowth K 0 (by simp)
  have h := (xi_whole K).approx hg (xi_zero_ne K) hs
  have t : Tendsto (fun j : ℕ ↦ (2:ℝ)^j / 4) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_div_const (by norm_num)
  simpa only [Function.comp_def, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
    packet, Spectrum.z] using h.comp t

lemma partial_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun j ↦ ∑ w ∈ packet K j, w.fraction s) atTop (𝓝 (formGrad K s)) := by
  have jet := xi_jet K hs
  have h := ((xi_approx K ((xi_symm K s).trans_ne jet.nz)).sub (xi_approx K jet.nz)).div_const 2
  rw [sub_sub_sub_cancel_left, pitch_symm, jet.logDeriv_eq, sub_neg_eq_add, add_self_div_two] at h
  refine h.congr fun j ↦ ?_
  simp only [Spectrum.fraction, ← Finset.sum_div, Finset.sum_sub_distrib,
    sub_sub_sub_cancel_left, one_div]

end OAI.NumberTheory.RankCircuits.Zeta
