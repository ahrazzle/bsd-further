/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.RingTheory.Discriminant
public import OAI.NumberTheory.RankCircuits.Place.Inertia
public import OAI.NumberTheory.RankCircuits.Place.Product

/-! # Arbitrarily large completely split primes by the product formula -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real Topology IntermediateField

lemma exists_integral_primitive (K : Type*) [Field K] [NumberField K] :
    ∃ t : 𝓞 K, (t : K) ≠ 0 ∧ ℚ⟮(t : K)⟯ = ⊤ := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
  by_cases h : a = 0
  · exact ⟨1, by simp, top_unique (ha ▸ adjoin_simple_le_iff.mpr (h ▸ zero_mem _))⟩
  obtain ⟨n,hn,hi⟩ := integral_multiple a
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  refine ⟨⟨_,hi⟩, mul_ne_zero hn' h, ?_⟩
  change ℚ⟮(n : K) * a⟯ = ⊤
  apply top_unique
  rw [← ha, adjoin_simple_le_iff]
  simpa only [mul_div_cancel_left₀ a hn'] using div_mem (mem_adjoin_simple_self ℚ ((n:K)*a)) (intCast_mem _ n)

lemma center_of_large (x : 𝓞 K) (h : ∀ σ : Arch K, 1 < ‖σ x‖) :
    ∃ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ < 1 := by
  by_contra! hn
  have hz := psum_log (x : K)
  rw [psum_finite ∅] at hz
  · rw [Finset.sum_empty, add_zero] at hz
    exact (div_pos (Finset.sum_pos (fun σ _ => log_pos (h σ)) Finset.univ_nonempty) (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K)))).ne' hz
  · intro p _ v
    simp only [Place.fin_abs, (finEmb_norm_le_one v x).antisymm (hn p v), log_one]

lemma center_outside (t : 𝓞 K) (ht : (t : K) ≠ 0) (s : Finset Nat.Primes) :
    ∃ (p : Nat.Primes), p ∉ s ∧ ∃ (v : FinEmb K p) (m : ℤ), cpResEmb v ((m:𝓞 K) * t) = 1 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ σ : Arch K, 2 < n * ‖σ (finRad s * t)‖ := by
    rw [eventually_all]
    intro σ
    have hp : 0 < ‖σ (finRad s * t)‖ :=
      norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast finRad_ne s) ht))
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop _)
  obtain ⟨n,hn⟩ := h.exists
  let m := (n : ℤ) * finRad s
  obtain ⟨p,v,hv⟩ := center_of_large ((m:𝓞 K) * t - 1) (by
    intro σ
    change 1 < ‖σ ((m : K) * t - 1)‖
    rw [map_sub, map_one]
    apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
    simp only [m, Int.cast_mul, Int.cast_natCast, mul_assoc, norm_one]
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    linarith [hn σ])
  have hz : cpResEmb v ((m:𝓞 K) * t - 1) = 0 := (mem_padCenter ..).mpr hv
  rw [map_sub, map_one, sub_eq_zero] at hz
  refine ⟨p, fun hp => ?_, v,m,hz⟩
  have h : (p.val : ℤ) ∣ m := dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _
  have : (m : cpRes p) = 0 := CharP.intCast_eq_zero_iff _ p.val m |>.mpr h
  simp [this] at hz

lemma cofinite_prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h : ∀ᶠ m in cofinite, n < m := by simp [eventually_cofinite]; exact Set.finite_Iic _
  exact Subtype.val_injective.tendsto_cofinite.eventually h

/-- Take `t` integral with `K = ℚ(t)`, and a large prime `p` at which the residue of `t` is
rational. Up to the discriminant `D` of the powers of `t`, every integer is a polynomial in
`t`; so for `p` prime to `D` the whole residue map is rational. -/
lemma pad_exists_split (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  obtain ⟨t, ht, top⟩ := exists_integral_primitive K
  let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (t : K)) top
  have hb : b.gen = t := PowerBasis.ofAdjoinSimpleEqTop_gen ..
  have hi : IsIntegral ℤ b.gen := hb ▸ t.prop
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.discr_isIntegral ℚ fun i => b.basis_eq_pow i ▸ hi.pow _)
  have D0 : D ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b.basis (hD.symm.trans (map_zero _))
  obtain ⟨s, hs⟩ := out_finset (cofinite_prime_gt (n + D.natAbs))
  obtain ⟨p, hp, v, m, hm⟩ := center_outside t ht s
  have big := hs p hp
  let c : ZMod p.val →+* cpRes p := ZMod.castHom dvd_rfl _
  have hDp : (D : cpRes p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr D0)
      (Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff _ p.val D).mp h))
    omega
  let S : Subring K := (c.fieldRange.toSubring.comap (cpResEmb v)).map (algebraMap (𝓞 K) K)
  have hS : (t : K) ∈ S := by
    refine ⟨t, ?_, rfl⟩
    rw [map_mul, map_intCast] at hm
    change cpResEmb v t ∈ c.fieldRange
    rw [eq_inv_of_mul_eq_one_right hm]
    exact inv_mem (intCast_mem _ m)
  have red (x : 𝓞 K) : cpResEmb v x ∈ c.fieldRange := by
    have hx := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hi (z := (x : K)) x.prop
    rw [← hD, hb] at hx
    obtain ⟨y, hy, e⟩ := Algebra.adjoin_le (S := subalgebraOfSubring S) (by simpa using hS) hx
    have e : y = D * x := RingOfIntegers.ext (e.trans (by simp [Algebra.smul_def]))
    subst e
    change cpResEmb v (D * x) ∈ c.fieldRange at hy
    rw [map_mul, map_intCast] at hy
    simpa [hDp] using mul_mem (inv_mem (intCast_mem c.fieldRange D)) hy
  let ρ := c.rangeRestrictFieldEquiv.symm.toRingHom.comp ((cpResEmb v).codRestrict _ red)
  refine ⟨p, by omega, v, ρ, fun x => ?_⟩
  have h : c (ρ x) = cpResEmb v x := c.rangeRestrictFieldEquiv_apply_symm_apply _
  rw [← ZMod.natCast_zmod_val (ρ x), map_natCast] at h
  simpa [-ZMod.natCast_val] using (cpResEmb_eq v x (ρ x).val).mp (by rw [← h, map_natCast])

end OAI.NumberTheory.RankCircuits
