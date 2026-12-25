/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.NSA

namespace FProb
open Finset Real MeasureTheory ProbabilityTheory

variable {I J : Type*}

/-- Empirical approximation: Hoeffding's inequality for each signed function, and a union bound. -/
theorem empirical [Finite I] (P : FProb J) (f : I → J → ℝ)
    {b : ℝ} (hb : 10 ≤ b) (u : ∀ i j, j ∈ P.supp → |f i j| ≤ b)
    (hc : log (Nat.card I) ≤ b) {n : ℕ} (hn : b^8 ≤ n) :
    ∃ x : Fin n → J, (∀ k, x k ∈ P.supp) ∧
      ∀ i, |(∑ k, f i (x k)) / n - P.eval (f i)| ≤ 1/b := by
  let := Fintype.ofFinite I
  let : MeasurableSpace P.supp := ⊤
  have bp : 0 < b := by linarith
  have np : 0 < (n:ℝ) := (pow_pos bp _).trans_le hn
  have total : ∑ j : P.supp, P.weight j = 1 := by
    rw [sum_coe_sort P.supp P.weight]
    simpa using (P.eval_eq fun _ => 1).symm
  let μ := (PMF.ofFintype (fun j : P.supp => ENNReal.ofReal (P.weight j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun j : P.supp => P.weight j)
      fun j _ => P.weight_nonneg j, total, ENNReal.ofReal_one])).toMeasure
  have mean (g : J → ℝ) : ∫ j, g j ∂μ = P.eval g := by
    rw [PMF.integral_eq_sum, P.eval_eq, ← sum_coe_sort P.supp fun j => P.weight j * g j]
    simp [ENNReal.toReal_ofReal (P.weight_nonneg _)]
  let F (p : I × Bool) (j : J) := if p.2 then f p.1 j else -f p.1 j
  let bad p := {x : Fin n → P.supp | n / b ≤ ∑ k, (F p (x k) - P.eval (F p))}
  have tail p : (Measure.pi fun _ : Fin n => μ).real (bad p) ≤ exp (-(b + 1)) := by
    have sub := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun j => F p j) (a := -b) (b := b)
      measurable_from_top.aemeasurable (.of_forall fun j => abs_le.mp (by
        unfold F; split <;> simpa using u p.1 j j.2))
    rw [mean] at sub
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (iIndepFun_pi fun _ => sub.aemeasurable) (fun k _ =>
        .of_map (measurable_pi_apply k).aemeasurable (by
          rwa [(measurePreserving_eval (fun _ => μ) k).map_eq]))
      (by positivity)).trans ?_
    have : b + 1 ≤ b ^ 4 / 2 := by nlinarith [pow_le_pow_left₀ (by norm_num) hb 3]
    rw [exp_le_exp, neg_div, neg_le_neg_iff]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_natCast, coe_nnnorm, NNReal.coe_ofNat, sub_neg_eq_add,
      norm_of_nonneg (add_pos bp bp).le]
    refine this.trans ?_
    field_simp
    linarith
  obtain ⟨x, hx⟩ : ∃ x, ∀ p, x ∉ bad p := by
    by_contra! h
    have le := (measureReal_iUnion_fintype_le (μ := .pi fun _ : Fin n => μ) bad).trans
      (sum_le_sum fun p _ => tail p)
    rw [Set.iUnion_eq_univ_iff.mpr h, probReal_univ, sum_const, card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, Nat.card_prod, show Nat.card Bool = 2 by simp, Nat.cast_mul,
      Nat.cast_ofNat] at le
    have ci := (le_exp_log (Nat.card I : ℝ)).trans (exp_le_exp.mpr hc)
    have := mul_le_mul_of_nonneg_right ci (exp_pos (-(b + 1))).le
    rw [← exp_add, show b + -(b + 1) = -1 by ring] at this
    linarith [exp_neg_one_lt_d9]
  refine ⟨fun k => x k, fun k => (x k).2, fun i => abs_le.mpr ?_⟩
  have h₁ := hx (i, true)
  have h₂ := hx (i, false)
  simp [bad, F, FMeasure.eval_neg] at h₁ h₂
  field_simp at h₁ h₂ ⊢
  constructor <;> linarith

end FProb

namespace Scale
open Growth HMeasure
variable {D G : Scale} {I J : Obj} [Testable I] [Testable J]

/-- Empirical compression through d-moderate precision. -/
theorem empirical (h : D ≤ G) (hI : D.Mod (hlog (hcard I)))
    (P : HDist J) (f : I → J → G.R) (lf : Legal f)
    (hf : ∀ i j, D.Mod (f i j).val)
    (δ : G.R) (p : 0 < δ) (m : D.Mod δ.val⁻¹) :
    ∃ (K : Obj.{0}) (_ : D.Small K) (_ : G.Small K) (_ : HFinite K) (_ : Nonempty K)
      (x : K ⟶ᵢ J), ∀ i, |ravg (fun k => f i (x k)) - rexpect P (f i)| ≤ δ := by
  obtain ⟨a,u⟩ := (show Legal (fun z : I ×ᵢ J => f (ifst z) (isnd z)) by legal).approxRes
  have hg := le_def.mp h
  have am z : D.Mod (a z) := by trop only [hg,u z,hf (ifst z) (isnd z)]
  obtain ⟨c,cm,_,ac⟩ := Legal.exists_mod_bound (by legal) am
  let b := max (max 10 c) (max (hlog (hcard I)) δ.val⁻¹)
  have bm : D.Mod b := by unfold b; trop
  have b10 : 10 ≤ b := le_trans (le_max_left ..) (le_max_left ..)
  have bl : hlog (hcard I) ≤ b := le_trans (le_max_left ..) (le_max_right ..)
  have d : 1 / b ≤ δ.val := by
    rw [one_div]
    exact (inv_le_of_inv_le₀ (by rtrop) (le_trans (le_max_right ..) (le_max_right ..)))
  have ab z : |a z| ≤ b := (ac z).trans ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨n,l,r⟩ : ∃ n : ℕˢ, b^8 ≤ (n:ℝˢ) ∧ (n:ℝˢ) ≤ b^8 + 1 := by
    generalize b = x at b10 ⊢
    standardize with b10
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ x^8)).le⟩
  have np : (0:ℝˢ) < n := by trop
  have ne : Nonempty (HFin n) := by standardize with np; exact ⟨⟨0,by exact_mod_cast np⟩⟩
  have ks : D.Small (HFin n) := ⟨inferInstance,by rw [hcard_hFin]; trop⟩
  have ks' : G.Small (HFin n) := ⟨inferInstance, (D.small_mod _).mono h⟩
  obtain ⟨x,k⟩ : ∃ x : HFin n ⟶ᵢ J, ∀ i,
      |hexpect (HDist.unif (HFin n)) (fun k => a (ipair i (x k)))
        - hexpect P (fun j => a (ipair i j))| ≤ 1 / b := by
    have fi : HFinite I := Testable.finite
    generalize b = q at ab b10 bl l ⊢
    standardize with fi ab b10 bl l
    obtain ⟨x,_,g⟩ := P.empirical (fun i j => a (i,j)) b10 (fun i j _ => ab _) bl l
    refine ⟨x,fun i => ?_⟩
    rw [FProb.eval_uniform]
    rw [show Fintype.ofFinite (Fin n) = (inferInstance : Fintype (Fin n)) from Subsingleton.elim ..]
    simpa using g i
  refine ⟨_,ks,ks',inferInstance,ne,x,fun i => ?_⟩
  have e j : a (ipair i j) =ₐ[G.v] (f i j).val := by simpa using u (ipair i j)
  have ap : hexpect P (fun j => a (ipair i j)) =ₐ[G.v] (rexpect P (f i)).val :=
    reval_approx _ (by legal) e
  have ax : hexpect (HDist.unif (HFin n)) (fun k => a (ipair i (x k)))
      =ₐ[G.v] (ravg fun k => f i (x k)).val :=
    reval_approx _ (by legal) (fun _ => e _)
  rtrop only [ax,ap,(k i).trans d]

end Scale
