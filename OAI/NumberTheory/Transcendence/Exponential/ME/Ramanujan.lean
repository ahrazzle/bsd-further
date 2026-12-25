/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import OAI.NumberTheory.Transcendence.Exponential.ME.Columns
import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-! # Eisenstein series and Ramanujan's differential equations

Connect our ME disk functions to Mathlib modular forms and re-export Mathlib's
Ramanujan differential equations for `E2`, `E₄`, and `E₆`.
Also some preliminaries on analytic functions on the upper half-plane expressed via q.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

/-- The period-one Fourier parameter. -/
def qmap : ℂ → ℂ := Function.Periodic.qParam 1

lemma qmap_apply (z : ℂ) : qmap z = exp (ω * z) := by
  simp [qmap, Function.Periodic.qParam]

lemma norm_qmap_lt (z : ℍ) : ‖qmap z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos

lemma exists_qmap {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : ∃ z : ℍ, qmap z = q :=
  ⟨⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩,
    Function.Periodic.qParam_right_inv one_ne_zero hq0⟩

lemma hasDerivAt_qmap (z : ℂ) : HasDerivAt qmap (ω * qmap z) z := by
  rw [funext qmap_apply]
  simpa [mul_comm (ω)] using ((hasDerivAt_id' z).const_mul (ω)).cexp

lemma tendsto_qmap : Tendsto (fun z : ℍ => qmap z) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty one_pos

/-- A function expressed via an analytic disk function. -/
structure InQ (f : ℍ → ℂ) (g : ℂ → ℂ) : Prop where
  an {q : ℂ} : ‖q‖ < 1 → AnalyticAt ℂ g q
  eq (z : ℍ) : f z = g (qmap z)

namespace InQ

variable {f : ℍ → ℂ} {g : ℂ → ℂ}

lemma tendsto (h : InQ f g) : Tendsto f atImInfty (𝓝 (g 0)) := by
  rw [funext h.eq]
  exact (h.an (by simp)).continuousAt.tendsto.comp tendsto_qmap

lemma diff (h : InQ f g) : InQ (D f) (fun q => q * deriv g q) := by
  refine ⟨fun hq => analyticAt_id.mul (h.an hq).deriv, fun z => ?_⟩
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq,
    ((h.an (norm_qmap_lt z)).differentiableAt.hasDerivAt.comp _ (hasDerivAt_qmap z)).deriv]
  rw [← div_eq_inv_mul, div_eq_iff two_pi_I_ne_zero]
  ring

end InQ

lemma inQ_ofHasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)) :
    InQ f (fun q => ∑' n, a n * q ^ n) := by
  refine ⟨?_, fun z => (h z).tsum_eq.symm⟩
  intro q hq
  simp only [← smul_eq_mul, ← FormalMultilinearSeries.ofScalars_sum_eq]
  apply FormalMultilinearSeries.analyticOnNhd
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  obtain ⟨z,hz⟩ := exists_qmap (q := (r : ℂ)) (by simpa [abs_of_pos hr0]) (by exact_mod_cast hr0.ne')
  have hed : edist q 0 < (r.toNNReal : ENNReal) := by
    change edist q 0 < ENNReal.ofReal r
    rwa [edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr0]
  refine lt_of_lt_of_le hed (FormalMultilinearSeries.le_radius_of_summable _ ?_)
  simpa [hz, norm_mul, abs_of_pos hr0, hr0.le, FormalMultilinearSeries.ofScalars_norm]
    using (h z).summable.norm

lemma sum_E2 (z : ℍ) :
    HasSum (fun n => (eisCoeff 1 (-24) n : ℂ) * qmap z ^ n) (E2 z) := by
  simpa [qmap_apply, eisCoeff] using hasSum_qExpansion_E2 z

lemma sum_modular {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n => (qExpansion 1 f).coeff n * qmap z ^ n) (f z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z

lemma qexp_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = (eisCoeff 3 240 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [eisCoeff, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma qexp_E6 (n : ℕ) :
    (qExpansion 1 E₆).coeff n = (eisCoeff 5 (-504) n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩]
  norm_num [eisCoeff, show bernoulli 6 = 1 / 42 by decide +kernel]

lemma sum_E4 (z : ℍ) :
    HasSum (fun n => (eisCoeff 3 240 n : ℂ) * qmap z ^ n) (E₄ z) := by
  simpa only [qexp_E4] using sum_modular E₄ z

lemma sum_E6 (z : ℍ) :
    HasSum (fun n => (eisCoeff 5 (-504) n : ℂ) * qmap z ^ n) (E₆ z) := by
  simpa only [qexp_E6] using sum_modular E₆ z

lemma inQ_E2 : InQ E2 eq2 := inQ_ofHasSum sum_E2

lemma modular_slash {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2,ℤ)) :
    ⇑f ∣[k] γ = ⇑f :=
  SlashInvariantForm.slash_action_eqn f _ ⟨γ,rfl⟩

theorem diff_E4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  simpa [div_eq_inv_mul] using congrFun normalizedDerivOfComplex_E₄ z

theorem diff_E6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  simpa [div_eq_inv_mul] using congrFun normalizedDerivOfComplex_E₆ z

lemma denom_SL (γ : SL(2,ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]

lemma E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    (E2 ∣[(2 : ℤ)] γ) z = E2 z + 12 * (ω)⁻¹ * ((γ 1 0 : ℂ) / denom γ z) := by
  rw [E2_slash_action, riemannZeta_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [denom_ne_zero, hπ, I_ne_zero]
  ring_nf
  rw [I_sq]
  ring

theorem diff_E2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  simpa [div_eq_inv_mul] using congrFun normalizedDerivOfComplex_E₂ z

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
